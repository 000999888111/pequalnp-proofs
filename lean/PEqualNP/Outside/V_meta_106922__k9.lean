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
namespace PEqualNP.Outside.V_meta_106922__k9
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffefffefffe) 64) 0xfffefffefffe0000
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
def rowsT : List ℕ := [1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 32, 32, 32, 32, 48, 48, 48, 48, 48, 64, 64, 64, 64, 80, 80, 80, 80, 80, 96, 96, 96, 96, 96, 17, 33, 65, 18, 34, 66, 19, 35, 67, 20, 36, 68, 21, 37, 69, 22, 38, 70, 23, 39, 71, 24, 40, 72, 25, 41, 73, 26, 42, 74, 27, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 17, 18, 20, 24, 33, 34, 36, 40, 49, 50, 52, 56, 112, 65, 66, 68, 72, 81, 82, 84, 88, 112, 97, 98, 100, 104, 112]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x844, 0x223c71c71c71c700, 0x1c71c71c71c7], fw [0x1088, 0x445f81f81f81f800, 0x1f81f81f81f8], fw [0x2110, 0x889ffe001ffe0000, 0x1ffe001ffe00], fw [0x4221, 0x111fffffe0000000, 0x1fffffe00000], fw [0x87c3, 0xe1e4924924924907, 0xc3e1e00000000000], fw [0xfc03, 0xfe092492492492f8, 0x3fe000000000000], fw [0xfffe, 0x124924924924ff, 0xfc00000000000000]]
def NN : ℕ → ℕ
  | 3 => 103
  | 4 => 840
  | 5 => 1423
  | 6 => 659
  | 7 => 82
  | 8 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xaba17d08aa4f5818, 0xa977f5b1a82b7b66, 0xa654760aa626cc11, 0x9dea0cd89dbca462, 0x9c9413779108856e, 0x8f289e4a8b7de21d, 0x8462630d816e415e, 0x8127f6347ea64b25, 0x7c63653e7bb01e7e, 0x7ae6bef77a9cf670, 0x7539953872e49b02, 0x70cb16c96d75076b, 0x6b681d7568f4b0a2, 0x651808a663b322d1, 0x5fbb5db05f982e05, 0x5f3cf0f25ef329c5, 0x5a01d78f57fb8419, 0x52bcaa9a4996cb63, 0x490cc7c3481fd71d, 0x45be6a0842455105, 0x4105f5233c0eb1d7, 0x39ab5adc35e89c89, 0x354d7aa034f03730, 0x30fdece52cbb1904, 0x2c06fc2f2582006a, 0x2046a9c920213f61, 0x1ce710761b963ffa, 0x18db7db917ca58db, 0x152774aa140efdc5, 0xf7c8e21057e3acb, 0x32e4a0d032a09c9, 0xf01bcb009e43f1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd30c594, 0xfceb1269fc8e5b4a, 0xf902dbc6f616d246, 0xf5230c46f3dbcbb3, 0xf210f6c3efd075aa, 0xea54719ee9712782, 0xe7b4149fe2cf9dfe, 0xe0042474df3f75e9, 0xde8cef04d82c890b, 0xd208b35bd204b190, 0xd0e300efce0a0504, 0xcdfc06dcc9307b2c, 0xc91cfc83c486e414, 0xc3b68777c2849026, 0xc0ba54c1baab8f2f, 0xb92af749b8c19f30, 0xb662e2f6b4c59d9e, 0xb0ad37feb00d4435, 0xaffd840aae09377f, 0xad8ca43aac39babc]]
def HTl4 : List ℕ := [fw [0x14e6141814bd24bf, 0x149ecb3613abadda, 0x12c2376612a6f265, 0x1272e6e5120f5bb4, 0x118493ca10ec09cc, 0x10eb320a10d1b1e2, 0x109ced08103d21fc, 0x103145e5102029f4, 0xfd519800f52c8a2, 0xeffcf990e783a59, 0xe6aea0c0e6a3c31, 0xe4007f60d131d22, 0xcfe36510cd105e9, 0xc24ae3b0be724f3, 0xbc8e5730b8a8404, 0xb45deb009dcb3e0, 0x9be7f40098b31d8, 0x96768250915aad3, 0x8e287b508b8bb7a, 0x880c8d808536062, 0x83df128082e5dcc, 0x7ef755907e92169, 0x7a08aa4072acf77, 0x5c1e04e05b87bf6, 0x57e3acb051fc962, 0x49dd90e04833b2f, 0x39e51a103006639, 0x2e815bf0233244e, 0x1807bc40150003c, 0x1288a1601103385, 0x97f15b008230ee, 0x5ac233003f720f], fw [0x259ee43825550684, 0x251c8e0124dcc33b, 0x2434eaa4240fa314, 0x2389b851235eac7a, 0x23585b30233f678e, 0x230e8330228abe5c, 0x2202470c21f3d773, 0x21e08b4d21d174d2, 0x21c1c612217f9cf8, 0x217a4ea1211f118e, 0x2099917e2036ada4, 0x1fda14741fadab3e, 0x1fa089761f5c599e, 0x1ee2a82e1e121ea0, 0x1dcc6b751db7cf27, 0x1da780e61caa6cb3, 0x1becaeb91be3f82b, 0x1bbe06891bb79c64, 0x1b86a5981b285358, 0x1a94400a1a850c7a, 0x19ff356719dd8e99, 0x1976c00b196c6048, 0x192f15af19187009, 0x190343d218fbf2a0, 0x189abe60188e368c, 0x183c3e391823603a, 0x17ee253117c032fd, 0x17abce731711d359, 0x16f82b5216ebdbed, 0x16741b8e16627246, 0x1638390815698a65, 0x154d56d714edd326], fw [0x3cac34443c7f170c, 0x3c7799013c121cf7, 0x3ac5171638abb1e2, 0x38a1a20a3892c2dc, 0x388e099e382bdd7b, 0x371bb5d437035f28, 0x36d3437836bc6dfc, 0x35bf488d3591419b, 0x34f056cc34e75ad5, 0x344a010833c7372c, 0x33b3b88333885385, 0x3344c0593317a5bb, 0x32f7068832ad3765, 0x312a880c31155ee5, 0x30b9ab51305de728, 0x2fb523822f572807, 0x2f1da0142ecf5ade, 0x2ebe2fba2ea1a52a, 0x2e741dcb2e6b0984, 0x2d4a3e112d33ca54, 0x2ca18cf82c235d6c, 0x2c1302962b5110c1, 0x2aef49972a7b6536, 0x2a52915829e4251e, 0x29ceb38029caa42f, 0x29bb391429ab8b7b, 0x2973142e293e0fe1, 0x2922738f29100d77, 0x282249f427b295f8, 0x27b0e66d2757bf69, 0x265f98a0265f93d2, 0x260c2dad25d3e5e0], fw [0x518ba049510abee6, 0x50b04e4350842607, 0x505f230d500639bc, 0x4feac3714ec8e931, 0x4df293fb4db7dd27, 0x4d9c720b4d7ef8fc, 0x4d6002b94d485652, 0x4d380da24cc7a808, 0x4b9a92174af32e7e, 0x4ae74b574ad1df72, 0x4a97a95249e17a67, 0x49d423494923ab04, 0x48f134bd48b7d221, 0x47ff694247e387d2, 0x47c9cba747c357a8, 0x478c47fd471bc877, 0x464483a945ec701b, 0x4470c21143f6dd91, 0x43ed956143d1f68e, 0x43aec6e3439c7f5d, 0x43994e464360a59d, 0x435389d0435061fa, 0x4314432f4309c2a3, 0x42e37c2942b41437, 0x42ade052421bc7db, 0x415e511b410c7941, 0x40aa707540886bc1, 0x400243a23ff9bf1c, 0x3ea354de3e73a55c, 0x3e4585da3d923f1a, 0x3d5947be3d538200, 0x3cfc909f3cc8df93], fw [0x6437289e62d9b3ac, 0x62c34b9e627bb479, 0x625f751d6165c2ca, 0x614fab75614a1db9, 0x60b4df1960ad8e46, 0x608430566079fe1c, 0x606eca83601bb77c, 0x601701336007f4a7, 0x5fe95f1a5fcc2d74, 0x5fc6b75c5fb9c846, 0x5fb6c1925f9ec4fe, 0x5f3910fe5f32bd6f, 0x5eb38f4e5e8cd107, 0x5e7e35f55e763413, 0x5e5fcb235da2083e, 0x5d85be235d84d41a, 0x5cbb24be5ca7b2c3, 0x5c04754a5bfbe3ea, 0x5bbe56fd5bbb850e, 0x5adfebd75ab50ef6, 0x5aa84e3b5aa3a085, 0x5a8cb3e35a5cbd4f, 0x59502e16592bc64e, 0x58e8b61158525a18, 0x58388e2b5821f3e2, 0x56c9f5905694e446, 0x557f412355157174, 0x54e1afa754c80e61, 0x547d33155451b894, 0x54439e005437ecc7, 0x52f3457352ae199f, 0x51df45ec51d07cf8], fw [0x755e6c80755df8ea, 0x747b0a167419be1d, 0x739e03a1737cbc39, 0x733f372872dc1cee, 0x726aec1f72363408, 0x71b0b3877182186d, 0x716c2235716a124c, 0x70b6cb8c701d4b22, 0x7014f6c670018278, 0x6fed6c056fa3a37e, 0x6f947afb6f6ec4d6, 0x6f6e608c6f2ae58c, 0x6e1bdb586dcbd3e6, 0x6dc506086d294e54, 0x6d2139b16cf3d13b, 0x6cbcecec6c865b2c, 0x6c79234b6c75317f, 0x6c6f0bc76bfe0b7f, 0x6be5cd956bcb4050, 0x6b86d7c66b5a164d, 0x6b287e7d6adee76f, 0x6a7d88966a5f16e2, 0x6a4042466a0d9c02, 0x69a6476f68e98c76, 0x683696a66808ecad, 0x67c7819467bff6c1, 0x67a33cf26781ce69, 0x6725174a66f9f417, 0x66f47d2766c2eaaa, 0x66942afa65d1c3d7, 0x65ae73c26578f2bf, 0x651bc9c5650c5e31], fw [0x897afd13895bf1fb, 0x87f8cc0987a5f849, 0x8789b4b586c77472, 0x862cfbf585b4ad6e, 0x8466b0c2844a14de, 0x842f4b5883fcca77, 0x838617a18384b2b8, 0x836c6fa18352a6ac, 0x831990a283059704, 0x8302175c82d5bf69, 0x829c755d826114d6, 0x82555eaa8251585f, 0x8200a5b681d33d40, 0x81aac47481650f04, 0x8143e7e48136dbe2, 0x8135343c80aaac55, 0x80848f2b801e49f9, 0x7ff846b27fce849f, 0x7fbe30a57f34b0e3, 0x7f31f7597f0b0710, 0x7ea5b9c07e165ccf, 0x7df645ce7c7ce727, 0x7c3916327c0b23b9, 0x7b850de87b7caf21, 0x7ade2a3a7a97001e, 0x7a36a3ec7a134a1c, 0x79a4530178db01af, 0x78ca2828789780fe, 0x773c8e5d76a7be3a, 0x767e19ed767b11e4, 0x7656d1d9762ea342, 0x762cc804758ba2e3], fw [0x9af1643e9a4d22d0, 0x9a1ecd7999c6ac47, 0x994134e899017926, 0x98df5b8098dc367c, 0x9869b9699854295c, 0x97d589079751d4ff, 0x9736b5ad96a7adda, 0x9698715c966a7502, 0x9634ed33962953b6, 0x961aee3f9527822c, 0x94f3fec993ead3f7, 0x93e6d22c936ab7e2, 0x9364e746932adfea, 0x93112dfd92fe986c, 0x92f0b9e692c35170, 0x926ed63691e8a58c, 0x91bbbcff91ac6fd0, 0x919ac08591951116, 0x91822a529142a2bf, 0x90ee7adc909b059b, 0x901a42cc9018bc65, 0x8ff1819a8fde2778, 0x8fb815e68f843b8f, 0x8f752bb68e949af3, 0x8e6944528e566072, 0x8e46d5248de0eba2, 0x8d2464b68ce1bec6, 0x8b5a49938b18a082, 0x8b14bbb68aff1d1f, 0x8a6b0ee88a5d9d26, 0x8a3d64ef8a075dcf, 0x89e2567389d609a9], fw [0xaf2a15a2ae76a2c2, 0xae208c39ade33cbb, 0xad339561ad0412ad, 0xacd85bbaac5f3b24, 0xabd7568babb74817, 0xab53481eaa7d0663, 0xaa34c34ba9cc4aac, 0xa7f8150da763b5e4, 0xa6a913d9a69b2904, 0xa646bbc2a63b518d, 0xa5fdb6afa5bdad7e, 0xa55c08b5a54efadc, 0xa543bc14a508c789, 0xa4d0ed9fa4cdce82, 0xa4b38629a44216d7, 0xa43878baa410771e, 0xa3ea0ef1a3e087b0, 0xa392f1aba36f89bd, 0xa35d9a23a2935148, 0xa2598c16a17344bc, 0xa13fe034a0b333e2, 0xa07f5884a0715e8c, 0xa051b600a0299300, 0x9fc346c09fafb62b, 0x9fab26429f6811e8, 0x9f615f159e71ba3b, 0x9db3a1799d4885fc, 0x9d44be459d4131dd, 0x9d3333b59d322874, 0x9cab79779c917785, 0x9bcb0fe79b7e4f77, 0x9b5b23189b4efac8], fw [0xc4aa407bc45d6367, 0xc3db8571c37c5a08, 0xc310b212c302b3ea, 0xc2d23c62c2cf4c70, 0xc2924014c2806488, 0xc20f7138c1fb276d, 0xc1962b84c15c4de6, 0xc09091f8bfaaa337, 0xbf07a283becd3305, 0xbecb65dfbe9dfd69, 0xbe76a81dbe23a991, 0xbdf74eeebd756c7e, 0xbd536695bcd19a8e, 0xbccb55ddbccaeef7, 0xbc1e53cebbcf5f46, 0xbb2b2368bb0b2bc0, 0xbae96cc5ba8caf45, 0xba5f75d0b9f34b4c, 0xb9f2c237b9aa490c, 0xb9848679b8921c67, 0xb7a927b1b61f4c39, 0xb5e94998b5c101cf, 0xb5bdec4fb5a7ca88, 0xb5752c87b4742048, 0xb43b479cb3f3175f, 0xb3144c4fb2e862b0, 0xb2129fbab206cad7, 0xb1b29646b186899e, 0xb1394c19b0fe429f, 0xb06a9613b0552603, 0xb04b9c9ab009f751, 0xafa669c4af3b514d], fw [0xd7908c50d74765b6, 0xd6d29f3ad635110e, 0xd60864d8d5fed970, 0xd5f46bbed5f11e5c, 0xd5a6f6a5d4b5679f, 0xd44622f7d3e70e88, 0xd38b6c9dd389c7a5, 0xd37af863d356a3b8, 0xd35119ead26576e1, 0xd261369dd1eab063, 0xd1adcf0cd172c007, 0xd15eaeb8d101ebea, 0xd0dedd11d054cc1c, 0xd0454131d027489f, 0xcf96d39aceb98549, 0xcea17d50cdf195f8, 0xcd4a1573cd333619, 0xcd2f36b0cd1b13c3, 0xcc67f26dcc223f42, 0xcc145214cbec176d, 0xcb5c2a82ca80a749, 0xca5219abc9d3aced, 0xc9ae9ca7c989e5c0, 0xc8d30c08c83a089f, 0xc7aa8788c7605b62, 0xc7417b7fc735cf11, 0xc7322840c6f24189, 0xc5c516e8c5a0bd98, 0xc58a7d3cc56225ba, 0xc55758b4c54e11df, 0xc54dff1fc5494f3d, 0xc5106aa4c4d0985d], fw [0xe994d3a4e8d97bae, 0xe80d4d96e7613a0b, 0xe7540ec2e744e2e6, 0xe717a3d1e70185af, 0xe6fa2139e6f27677, 0xe6c2ab5ae666d857, 0xe646da79e593a07c, 0xe592b6c1e57d7af2, 0xe56a0780e5635e46, 0xe533b26be506b4a4, 0xe4a61a9de480191c, 0xe47c6a2fe4725fcf, 0xe44bf444e442b054, 0xe40394f1e3462a99, 0xe21e209fe19badc8, 0xe15ba726e1213800, 0xe101ab47e0de70fa, 0xe0a4f428e09fc3a7, 0xe07890ecdffdf8b3, 0xdfd05133dfc99ef4, 0xdf84f2f5df4b670d, 0xdf14d5d1deb3baf5, 0xdea715bede584228, 0xde2ad9b2de18db20, 0xddda064add8a3b43, 0xdd786091dd0248c7, 0xdb61d2c4db60c30b, 0xdb44ee56da8069a7, 0xda478c62d9ac7972, 0xd9a2f837d939a524, 0xd8853236d8845006, 0xd88225aad80bc366], fw [0xfc3c8e93fbf84fc3, 0xfbf245d8fbe0f1b4, 0xfb08acbcfa84e7d4, 0xfa485c3bfa341b79, 0xfa07d471f9edd4f6, 0xf9bf5a45f9743b18, 0xf95c6f73f911d271, 0xf897d54ff891957f, 0xf86f27c6f83df94c, 0xf834f716f825969e, 0xf812b8d5f7cabd20, 0xf79180caf72f9b37, 0xf724345df6e2306c, 0xf6d11846f65d5aa7, 0xf624f288f6149e18, 0xf60c04d1f5f6c8d4, 0xf59265e1f533d2ee, 0xf48142daf43f4c36, 0xf39326faf38b75ae, 0xf2e60a97f2e00d7c, 0xf1f78cb7f1f1bf77, 0xf15cb277f140d3d2, 0xf07b7985ef7dd69d, 0xef586c35ef3e6436, 0xeef9211eeedd5fe3, 0xeeda7e43eeb64b18, 0xee9d399bee50beb7, 0xee4f9f89ed033ec6, 0xecfbba25eca7f00c, 0xec0fb258eb5d7ad6, 0xeafa8382eacd6cce, 0xea6c38a7e9fe558a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffbe9aaaffacd8d3, 0xff00bb0afe26dfb4, 0xfcf9e279fc8a815f, 0xfc7181c6fc630532]]
def HTl5 : List ℕ := [fw [0xb0041b30afafc69, 0xaeedc9e0ae87200, 0xa2469c60a1cd1fc, 0x9fecde809f48034, 0x96e6899095e0aac, 0x95d0c1c095a8c98, 0x94035770915d30f, 0x908763b08f35c19, 0x8dd715308cb785c, 0x8a7d7790861e001, 0x84a5d79082e5dcc, 0x7a0512f075704c1, 0x71608c206ff74c0, 0x6fb36090618dfea, 0x60f8095060ef2ed, 0x5e5b6c805d8fe2d, 0x5bb29510588203e, 0x57e3acb057b6ee2, 0x5798bc505736d02, 0x548be770542c639, 0x52d4d500526229b, 0x506791d04fd1b4c, 0x4ebacdb04e4edfd, 0x495c7c5041e87ae, 0x39c1d0703988e3f, 0x36a5b1d02ff79ab, 0x27bed3202603406, 0x1bfca06019e024a, 0x143e2dc010e155f, 0xeb0d0c00cf9281, 0xc00fb600913112, 0x5ac233000344ea], fw [0x16769a2d161f236e, 0x16134ca615b738bc, 0x15afe3901572c84b, 0x1568cf1f15629be6, 0x14c62fbe14a1b73a, 0x145ee5f9140a2d05, 0x13fc10dc13ea0f65, 0x13dcc48f13cac5fd, 0x13bc5d45134d6f33, 0x132e0a6a12d07b1f, 0x12b433a41297d276, 0x126388f81258e5b8, 0x11dced70114a6332, 0x11401915111ad9be, 0x1112ade810f5c5a2, 0x10f0938d10c30171, 0x10be497210b37686, 0x1039f64a10299b74, 0xfcd1b3a0f9cedf1, 0xf648a820f611998, 0xf32e6760f3217c3, 0xf2a76ee0f1a2e3e, 0xef30ab70ea9c8a4, 0xe7d6d190e7743b0, 0xe692a360e5e7f9b, 0xde497d20ddd1331, 0xdb84ac80d89ad0c, 0xd7be5540d4db232, 0xd0b57f40cf4d23f, 0xcf048160cd54f1a, 0xc6634b90bf76a16, 0xb99691a0b691f54], fw [0x21e08b4d21c19d35, 0x219b91232182b25d, 0x214ca64f212a0a7a, 0x2120cb16211b319a, 0x20effb4e20e4fa92, 0x2004186a1fd3af39, 0x1f8212441f593e66, 0x1e79c13c1e6a8a01, 0x1e5c8bd91e36d107, 0x1e32c9e61dd4d19b, 0x1dab084f1d1de79f, 0x1d05512c1cf4680b, 0x1ce3c5e91cb625d5, 0x1cb2f8751c7f832b, 0x1c7997161c749637, 0x1c6f3a7b1bfed4e1, 0x1bea69e71b4ee626, 0x1b20b3041b157485, 0x1b0de6ea1acf2e02, 0x1ac0905f1a588e79, 0x1a2a5b571a090c4b, 0x19eb6e9919e37049, 0x19cccca9197d8180, 0x1918a74018fdf3b3, 0x18db1b351890655f, 0x1872d9d6184fe554, 0x17c3897817694607, 0x175b5937173bdd91, 0x172f76d21708f41a, 0x17064b9416f1a7f8, 0x16c374d616b7181d, 0x16aa2efd1688e098], fw [0x2dc7ee312db47bf7, 0x2d7f62342d71741b, 0x2d6b52e02d69ef7a, 0x2d641c7c2d09ad27, 0x2caa3e7a2c6bdd0b, 0x2c516a512bb05631, 0x2ba2e0db2b7ee838, 0x2ae5bdcb2ade24fc, 0x2ad63aec2a88908b, 0x29ee07e329e1fa51, 0x297cbd392973142e, 0x293dc608291f4a2f, 0x288d0e0828890e9f, 0x284b6d67280d766f, 0x2800ed3827afe724, 0x27773e7b27716b7d, 0x2764a8c52760abcc, 0x275b135b27042301, 0x26a6372926666b36, 0x265f93d22631351a, 0x262ee58d2619493a, 0x260c2dad25826af2, 0x24f631d024df0c74, 0x24ba299924b0e5a9, 0x24a1d436248a074c, 0x247faaa8244e6d9d, 0x244195b9240c1ff7, 0x23ec5f572397e77f, 0x233f678e2331cc11, 0x22df8d542299420d, 0x228c55f4226650f2, 0x224f7170223a7762], fw [0x3834aecd37ffb61f, 0x37e0d1733798d9b3, 0x375065c13701eb14, 0x36da74ee369327dd, 0x365d2ab236464a0e, 0x361816ec36158fc9, 0x3604fbcf35d54f77, 0x35cf2c2d35a16451, 0x3554085c35176349, 0x34fc785b34f4aadc, 0x34ef782f34e5a09b, 0x34be3d8a34b01f98, 0x3452f69e344558a7, 0x342c1818331957b0, 0x32f7068832f0b4bb, 0x32c932a2327ae5db, 0x3265ecd1324729a9, 0x3240d85f31e3a314, 0x31d2daf53196a1f6, 0x319591da315eef30, 0x314ea68031284865, 0x310f80c8310d0628, 0x30de40e630c9087c, 0x30ba979930b28496, 0x303779983021393c, 0x2fee14b42fbb5d2f, 0x2f9ffae62f5cdd8a, 0x2f5aeb8a2f49e45d, 0x2f48b3982f09c75c, 0x2ee810a72ebef40c, 0x2e9221342e858e0b, 0x2e44d6cd2e2d6ad1], fw [0x43472fa04338c95c, 0x4318fc7e4318e1aa, 0x42e3a01342d431af, 0x42a73cc9429c35b2, 0x4285a60a42817a36, 0x4268cf65424f0360, 0x423ebab0421349c7, 0x41eeb11441ce5516, 0x417ec20341339cf1, 0x40ada75f409f20d8, 0x3ff9db8c3ff9bf1c, 0x3fc5826f3f3d1cb0, 0x3f38af513ebae00c, 0x3e9515093e722044, 0x3e6212653e2e8631, 0x3de0ddda3d672e84, 0x3d5386b33d432224, 0x3cf8b6b43cbf1e01, 0x3caac3e83c98f56b, 0x3c92f50b3c816c63, 0x3c1931993c0a9687, 0x3bb6287d3b2e68d0, 0x3aeb881c3adbfd31, 0x3ab691903aa250ce, 0x3a5c0a4b3a398df0, 0x3a3413553a2f0132, 0x3a019c5c39fd853d, 0x39f46db139ad88bc, 0x391eaef938fd8a9f, 0x38b3215e38af2645, 0x389ffb543868a559, 0x386752ab385b915d], fw [0x4e32735c4e15235b, 0x4e0d5e614dd184a1, 0x4da157584d7ef8fc, 0x4d7324364d4b9766, 0x4d2d72a74d04b673, 0x4cfac11e4cdd2c5e, 0x4cc3be314cb6c411, 0x4cb4dc9f4c371ac3, 0x4c2606664c18f434, 0x4bf8b9544bcf301f, 0x4b8b974a4b7d5845, 0x4b752cfa4b51669a, 0x4b33ea5f4b31808a, 0x4b0f4cec4abc3ac1, 0x4a8ce4824a6a9e20, 0x4a546d354a3c6afe, 0x4a03cc9649e2230d, 0x499e44c3498f8b9d, 0x495e158849133858, 0x48ac267848a31f07, 0x485b806448391870, 0x4822e215481b99ad, 0x47ca26c2478c47fd, 0x477b400b475c09b6, 0x46f385cd46ed7fb1, 0x46764c2046760dfb, 0x46131c3d45ec701b, 0x45be1c4245b23ebd, 0x450e2efb449ac934, 0x446b1158444f4b3c, 0x441c2709440c86f1, 0x43b236ef4360a59d], fw [0x59ae13a859ada82a, 0x598fdd1e59713a43, 0x593dd5ac58e77ab7, 0x5891a2f45868988f, 0x585c5a81580b7452, 0x579faaae579e710d, 0x5799fac657927625, 0x5766222b574c1f03, 0x56f2b5cc56c0e18e, 0x55e50cc055debfc3, 0x55c8b3dc55c86798, 0x55913f82558add64, 0x555c087655532cdf, 0x5549c8875500e55a, 0x54e2794654a45087, 0x543fbe0c54261960, 0x54181b5653cac628, 0x538ecf05537731b2, 0x53596bbe5352f545, 0x5348fe9053417e6a, 0x5324c35b52d72730, 0x52d09b78527d9104, 0x5279625051fa4f9b, 0x51f2c91a516ff161, 0x5150a0c350e1f14d, 0x509c3bdd5076bb8f, 0x506e08bb505d53ed, 0x505d4f1f502f1bfd, 0x5028f5c04ff28d3e, 0x4fec0ec44fe2dd6d, 0x4f8df14a4ed96c54, 0x4e9a50f14e588374], fw [0x66d34a9366afef1e, 0x6675544e6631b268, 0x660a9aea65c2a84c, 0x65a1a1db657ba7e2, 0x657190cb6560808f, 0x65602b07654d74c0, 0x654af88b65082f86, 0x64d83698648490f6, 0x647aa74d646f82bd, 0x6441fea46441e213, 0x6431929a643017c7, 0x63f7eda163b95c87, 0x62a96d2f6295547e, 0x6284ff4a62707c5c, 0x626f38216233d69c, 0x62283cca6185ea4c, 0x614a328460ec7aa3, 0x60e527d460cc3def, 0x60bbae8860b8fa27, 0x6079cf9860621ffb, 0x6053dad7602f8ca1, 0x6025a7b55ff02027, 0x5fed75685fdd1319, 0x5fb6c1925f9ba6c6, 0x5f95c2155f6d23ec, 0x5f411dba5eee1219, 0x5e34db075e0186b3, 0x5d7e01fd5d5af079, 0x5d59e1255c321a52, 0x5c25d1b45b462508, 0x5a7f9fcd5a5ba275, 0x5a4fcd5b59e4f55b], fw [0x70da1e5c70b05e1f, 0x70ad349d70a72ec1, 0x708bbaf67014f6c6, 0x6ffb36c86fea60bb, 0x6f960b756f88e2d9, 0x6f70e2716f6e608c, 0x6f2f39606f0585c4, 0x6e9f3ec16e605203, 0x6e350d9c6e29af59, 0x6e1b3a9e6e1966a9, 0x6e0cebde6da9010f, 0x6da8e7146da1ffa4, 0x6d754e366d6f538c, 0x6d66b3246ceace52, 0x6cc9e0496c9192bc, 0x6c8a856d6c88cfc7, 0x6c86d2fa6c8137e6, 0x6bf6c4f26bd48785, 0x6bbafcbd6ba45a3c, 0x6b81bef26b432c73, 0x6b4025bf6b2ef16a, 0x6b0397006afdc402, 0x6ade2fd86ad62e0a, 0x6ac2d36e6ac0c6a8, 0x6abc219c6a163534, 0x6a079a2269e1497e, 0x6990cb6a6990a8df, 0x6981b724694a072b, 0x692b6c6b68e28e63, 0x68c692b1688b3475, 0x686da104682addd3, 0x67d133406718b03a], fw [0x7d1b9dfc7cd2cac7, 0x7ccb8d617cad8337, 0x7cabd4ec7ca617af, 0x7c9061c37c41966c, 0x7bf5db627bdd0139, 0x7bd56be87b9e5af3, 0x7b90858e7af7c4b9, 0x7a6f54f57a3fec94, 0x7a3c80187a16d4e5, 0x79a45301796bf024, 0x794e6a35793f9f7c, 0x791290757901919f, 0x78cf5c7278c6a47e, 0x779a2d5877103bf3, 0x76ec43bf76affec3, 0x766bbc12766a4b98, 0x765fa16e763d88f0, 0x762d7ddd76213fff, 0x761d683875e040b2, 0x75aba9f475ab67d9, 0x75a9676875a72ddb, 0x755c3d9175593b9d, 0x75559025750513ba, 0x74f4da5774de3591, 0x7424d1ee7404fb5b, 0x73b2f5a9738bc494, 0x73692c647317b489, 0x730b329672d4ad23, 0x72ae7b77725d6e02, 0x724c4ed7717a3496, 0x7173d25f716ad31b, 0x713c6d61710b9b32], fw [0x86ad0265869bbe24, 0x868fccc986706995, 0x867024f4865a4bc6, 0x864e585f86494fcd, 0x86492181863f8403, 0x85f527ea85ef399a, 0x859cae498594fcfd, 0x851fbc7d84c9ccc0, 0x84684ede846512e1, 0x845a789c84153205, 0x8407839683cedaed, 0x839b4801838617a1, 0x837eaac683727475, 0x836f0be1836504ec, 0x8340ce2482cc5c5c, 0x82885319824b7928, 0x823e83f6821faf2f, 0x820ec62e81ca3a57, 0x81c1497a818e893c, 0x8165895d81650f04, 0x8136dbe280fbea4f, 0x80f92e4180eef8f1, 0x80e9fab580c7b0dd, 0x805cdadf801f4d90, 0x7f848f217f6593a6, 0x7f5308667f52ce67, 0x7efd73f57ee87498, 0x7ed291757ead7679, 0x7e56ddbb7e4f7c4b, 0x7e0d22927e0bb916, 0x7ded9b3d7dc304b9, 0x7dc1b7507d9756f9], fw [0x92ba4e87923f2ce3, 0x9236ecb8922761cd, 0x91ee7b6491bfc45d, 0x91be3c9891b66022, 0x9195111691499205, 0x90ee7adc90e2db7f, 0x900c3e938f8d062e, 0x8f737f368f2c360f, 0x8f0369c88efd56b8, 0x8ebed4068eb56fae, 0x8e5f23968e20744c, 0x8df6f6a58ded2e4c, 0x8dea79038de18695, 0x8dd6d26b8db68ba2, 0x8da642f28d8e36ef, 0x8d35dd588d238bab, 0x8c9903078c71987e, 0x8c6f36cf8c10639d, 0x8c0e45358c02dc3f, 0x8bf977e78bb585de, 0x8ba3b37c8b90bd43, 0x8b6163ce8b312bfb, 0x8b3000c48b18a082, 0x8ac75c4c8abfacb7, 0x8a6250418a2f1ded, 0x8a1fc8268996a2a9, 0x895bf1fb8957b5eb, 0x8943a8a9892a7825, 0x89239c1b88fbc74b, 0x88e4676087fa7d4d, 0x87f7208e8782de34, 0x8730327b86ef529a], fw [0xa01572989f8bf8f5, 0x9f7e16d09f7c6e0a, 0x9f6811e89f3b7059, 0x9f263bc79ed79ed5, 0x9e9b774e9e760eae, 0x9e71ba3b9e09e42a, 0x9ddb96e69ddb7c54, 0x9dc75f869d9bbeee, 0x9d71e1999cf14f4a, 0x9cdfe0d99cabdeef, 0x9c81424c9c6666ef, 0x9c4dfecf9b83af80, 0x9b7fd3ba9b4b7eed, 0x9adfc7279ac45a8c, 0x9a19c13b99e7ac88, 0x99d47b90994e41a3, 0x98e734be98e5c980, 0x98df5b809851e07a, 0x97ea857497e81572, 0x97d5890797ca864f, 0x97529dca96fc0891, 0x96e1b46196ba1967, 0x96a9be919678a858, 0x95fb2a09955c631d, 0x9558630e953643b1, 0x9515792495122131, 0x94e94d5394d7ea71, 0x94c1aa15948e858d, 0x94853eb8946ebef6, 0x9445341794424776, 0x9409d02993ccd0ff, 0x9394904093786749], fw [0xae974027ae92088b, 0xae8d998cae300a41, 0xae0780a4adf76198, 0xadc53585adaaff2a, 0xad3ad5a4ac3004c5, 0xac08bcb1abf9f989, 0xaba69364ab8d307b, 0xab743f1dab73311e, 0xab58145dab4cd19f, 0xaaebbde6aadffdac, 0xaa713868aa1c0546, 0xaa111d21a9b75676, 0xa9b555bda995ea81, 0xa964aabda9435aa7, 0xa92fb2a6a92ea711, 0xa873fc45a7e3a6a9, 0xa7c7d8afa7b96500, 0xa7b77fc3a7600d7f, 0xa699fd82a63a522e, 0xa62e14e0a5e7280f, 0xa580ee8ba559e867, 0xa53f91b1a4ff8bf2, 0xa48fac7da468bfad, 0xa40fff5ba400413b, 0xa35d078aa31d2f92, 0xa2db392ca2cdaa6d, 0xa2c09196a246680b, 0xa221d589a21834e9, 0xa1f301e6a18f14e0, 0xa176926ca121dd3c, 0xa0f265a6a0d44ca6, 0xa09c0b77a0498f40], fw [0xb8c45108b8916c3f, 0xb8541bbfb815b4f7, 0xb8071324b7df124d, 0xb7cec99db7c7e337, 0xb7bb2372b79a393e, 0xb76f1ebdb75e6403, 0xb740ac44b70aacbd, 0xb6e94734b6a083e8, 0xb69866e4b6636376, 0xb6014941b5f61f73, 0xb59823f8b589ea79, 0xb5414a84b4ff2bab, 0xb4e93f66b4e633de, 0xb4a72c73b4783662, 0xb46b64fab45bda0f, 0xb3d9ad53b38b3a02, 0xb33ac1cab32a9406, 0xb2d76718b2766a1d, 0xb25806ecb23b0399, 0xb223fbc6b22303f8, 0xb1cfd3e3b160ae51, 0xb1554d78b0986bb4, 0xb06fb7c8b06a9613, 0xb0626b53b032df53, 0xb031d076b0159dd3, 0xaf9d75eaaf991adc, 0xaf7f0bd2af67d5b3, 0xaf6622deaf5d7a05, 0xaf563dd9af30118f, 0xaf0d79e5aef9f85a, 0xaef8edeaaee55f62, 0xaedddac1aeab4c1b], fw [0xc4f509d8c4c1e0b7, 0xc48681cbc41544e5, 0xc40cd448c3d33b0b, 0xc3c28249c3731c36, 0xc3704cacc35ceb4b, 0xc344e914c33ef035, 0xc339baa1c309db84, 0xc2c012fdc266939e, 0xc250c281c2327b2f, 0xc22192a6c1d34454, 0xc1a51132c15c4de6, 0xc1330f07c12b9bc1, 0xc0496aefc032a880, 0xc018a98cbff604ca, 0xbf531342bf4779d6, 0xbf1a7afebf0ddcd3, 0xbeffad1dbeb549b5, 0xbe94fa80be1eaf2f, 0xbdd58c63bd87eb90, 0xbd5cb1c5bd293eab, 0xbd0f98d1bc3a6b9f, 0xbc32e6febc163c15, 0xbbf3fa40bbf34338, 0xbbe09355bbcff592, 0xbbaa2b1dbb7fe59f, 0xbb758f66bb70d91d, 0xbb565bb4bad40abd, 0xbad3c152baa76aa6, 0xba9fc546ba5f75d0, 0xba1efdb6ba03a2ed, 0xb981f6dcb973a166, 0xb9380279b8ee3356], fw [0xd0390cdad00faeba, 0xcfe36106cfd0b851, 0xcf777be8cf769ee3, 0xcf5fd130cf417761, 0xcecde499ce1ba441, 0xcded390ccdab060a, 0xcd8773dfcd6ca49b, 0xccf63118ccc737cb, 0xccc3ea36cc3be3c4, 0xcc10a376cc109567, 0xcbea85f8cbc87ee3, 0xcbaad40acb86d5d2, 0xcb77d2e9cb73bb6c, 0xcb340764cb2f7c9c, 0xcb1aec51cb0f11e6, 0xcafd7b68ca2011bf, 0xc9f48944c9cfccf9, 0xc97f8914c965cd35, 0xc9379a13c925abd0, 0xc92501cfc91ca2ba, 0xc8eedc43c8dccac2, 0xc8c5f546c8594932, 0xc7f7ea05c7605b62, 0xc7427992c7322840, 0xc6f15d71c6c8ada3, 0xc68f32d2c6865532, 0xc665dc40c6390acb, 0xc634b97dc5ea2090, 0xc5af2789c5a8aff5, 0xc59a1a30c5807238, 0xc57c0ac4c55c1f61, 0xc55b792ac54bee3f], fw [0xdb4e7a2adb40ced7, 0xdb001247dad4a453, 0xdac1b0d8da983e73, 0xda9069b0da78e8b8, 0xda3b8b66da07b29e, 0xd9c1a187d995cf47, 0xd98119bfd8ef390d, 0xd8ed3e8cd8d11ced, 0xd8bc2a1cd84492dd, 0xd820a293d7751dfc, 0xd74bbad7d724cdad, 0xd6ef87b3d6cff3bd, 0xd6c521f8d6978906, 0xd67c8990d65cf671, 0xd5e51e08d5db7dd8, 0xd5cd0986d59f1967, 0xd55d111ad5295031, 0xd51349edd4b5679f, 0xd3f7fd53d3f5a556, 0xd3f17c4bd3a31e48, 0xd3a0feaad36ea9b0, 0xd366b461d354fd14, 0xd3195eb3d2fc880e, 0xd2fa70d4d2f11721, 0xd2d57e75d2b8dd04, 0xd2675795d22dc1ee, 0xd2034666d1eab063, 0xd1b0d80fd1887b2c, 0xd168084bd15cb02c, 0xd14e7b15d119d7a4, 0xd1125303d0b7a898, 0xd07d2ca6d0452fbd], fw [0xe6f44095e6eb36f1, 0xe6bee3d2e682169f, 0xe674b90ee672786c, 0xe66bd643e638b1bb, 0xe62be2cee61bc9e3, 0xe60d2965e5dfc0ef, 0xe5d1a20fe5cd1a93, 0xe5b77510e57581f6, 0xe56bd8e8e5635e46, 0xe53c03d2e4f8d7a2, 0xe4b73004e4584441, 0xe4560ae8e44ebd00, 0xe424fffae3eca3bd, 0xe3e467a3e3dcdf8f, 0xe3952793e37c2088, 0xe3576bc5e2d615ef, 0xe2c7c166e273e9cc, 0xe23cdfdbe2399719, 0xe209ebd4e2026733, 0xe1bc350be1468888, 0xe120e7c8e0e019b1, 0xe0bfeb50e07fc76d, 0xe0532771dfd64738, 0xdf892342df6f7409, 0xdf11c611dee7b9cb, 0xdedfef8bdede8aa2, 0xde21d6c9de07503b, 0xde046dd4ddacaee4, 0xdd99bcfbdc54250d, 0xdbde6715dbccf8a4, 0xdbbd3018dba819a8, 0xdb9d95cbdb521e9c], fw [0xf0b9d1eaf08f415f, 0xf05ccc8df04e97f3, 0xf02f7ecaeff0485b, 0xefdf7e4cefa11cdd, 0xef911eb2ef8f456d, 0xef4f0949ef405301, 0xef15eaebeef48204, 0xeeb8ce62ee779297, 0xee4a91d0ee2b6e7a, 0xee1d295aee0b2ac8, 0xee057e03ede962a7, 0xed98d357ed9863e6, 0xed91deeced2b887a, 0xecfbba25ecf4986f, 0xeca5f5a7ec982dd8, 0xec5d85cdec548a01, 0xec34b1efebfbcaff, 0xebcd97ddeb741ab6, 0xeb59b560eb5534c5, 0xeb5312b3eb4d5a22, 0xeb2b9f96eb049426, 0xeaeec938eaeb3bb3, 0xeaa2f89bea8ff5ae, 0xea6ed7b7ea4a4ff3, 0xea3079ebe994d3a4, 0xe985b4d5e8c9212c, 0xe8adecdfe89bb8b6, 0xe88d01c9e889ba24, 0xe7e98394e7b4ea7a, 0xe77327cbe768d019, 0xe737271be7255205, 0xe7072475e6f75fd1], fw [0xfc2bcd11fbd95eba, 0xfb9958b8fb8536d7, 0xfb5a8a40facdab20, 0xfa84e7d4fa61809c, 0xfa0be7b1f9c0d91d, 0xf9a098aff98da1c6, 0xf989be2cf9632b41, 0xf92e44e0f92b56ee, 0xf9046bfff8e2b84f, 0xf8aa4102f8a4feaa, 0xf86b5444f86126e3, 0xf841e0a2f7c1f8dd, 0xf739d157f718cf10, 0xf6e9bddff6c97b6c, 0xf6b4fb02f6a4d096, 0xf68eec3df68728cd, 0xf651d899f62fe057, 0xf625f48df5f1058e, 0xf5e29e68f5afc0c7, 0xf5af5c7df58b273a, 0xf5461f18f52f57a8, 0xf526e0f0f508c643, 0xf4dafa21f462dfdb, 0xf41c2f9af413f00f, 0xf394443ef38e97cc, 0xf2cc096af2c0e525, 0xf2befa09f2838566, 0xf1f03c84f1d03ea6, 0xf15b4d4bf1433ba1, 0xf13973e0f1362523, 0xf1338a5ef1269a38, 0xf104914df0bd1698], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffce353d, 0xffa4b1f2ff6cebda, 0xff637c20ff35a297, 0xfd449e31fd398b2d, 0xfd347bd8fd1db01b, 0xfce8ba2bfca60740, 0xfc7f6187fc6dc3f5, 0xfc6af728fc69a84b]]
def HTl6 : List ℕ := [fw [0x18b689b41879ac43, 0x1877e8ae18685dc3, 0x182929cc17f0f36a, 0x1732daa8172943cc, 0x16f1a7f816c374d6, 0x1671d62d16014295, 0x15ad78f915883215, 0x156e8c3b156d3205, 0x1511bece1491da68, 0x148db10014480b45, 0x13d3c1a61258e5b8, 0x11fa5bd711d1b939, 0x11b2df3c116f1af5, 0x10f1fbe7107fd1f1, 0x1059039a0fa88ce5, 0xf6119980f5f3b87, 0xe9f29690dc3da2a, 0xdaffbc50c4973e3, 0xb8ba8650b614228, 0xb144a450ad8e3c1, 0xac1dbee0abffacd, 0xa53d04909fecde8, 0x96e68990908763b, 0x904edfc07b53143, 0x7aa6a3607985fba, 0x762c2ec0753d178, 0x5954be3057d76e7, 0x53e8a2904d25fa5, 0x497d9b103988e3f, 0x2b9e56e02829262, 0x21667de017a69c0, 0x138c0af00574528], fw [0x33fc893533deaeff, 0x3375b4393372847b, 0x32a592c6327ea59c, 0x321ef9e731b53b13, 0x319591da313ef5f7, 0x30f8f156307f95fd, 0x30136b792f2b089d, 0x2efad6992ee96828, 0x2e6ae9ae2e5d3e5b, 0x2d69ef7a2d2b0991, 0x2cfd34f82cc05074, 0x2c93857e2bbd8553, 0x2a413d3129018d8c, 0x26ea761a268b1934, 0x2668e9d526614053, 0x265f93d22448b432, 0x23aeaced2382c8e1, 0x224b356021bfb42f, 0x20e7793120b55119, 0x20a5c62e204f93eb, 0x1fe3a74f1fe059ba, 0x1f8f3d991f2d12fa, 0x1e4d07b11e2b816a, 0x1e19eaec1e17cc84, 0x1daa9a701d8c531e, 0x1d5fc0df1d3c52a0, 0x1cfdf1311cc9c4bc, 0x1cb625d51b33e075, 0x1b24558a1aedeeaf, 0x1a0f21a41a0dccf5, 0x1a00a7dd19d0ef2f, 0x19b15e5518e74b17], fw [0x49d4054b49d16a86, 0x49c47a60496e481d, 0x48628e9c480ad090, 0x47f205c7471ba2ec, 0x46c94ea246b0b3c2, 0x468577854674ec49, 0x4665615e465ac802, 0x45ec701b4543d5cf, 0x45132fd244cce94f, 0x44b82d86445fab25, 0x436a35a0432dd5d6, 0x430cb7df4285a60a, 0x427095234210f188, 0x41c144c541670154, 0x413998de41279a4c, 0x410406e140b4d36a, 0x40a0c776401107f3, 0x3fcebcd43fb49d5c, 0x3f6057333f1ff6c7, 0x3f09b66b3ed691e3, 0x3eb143b43ea73781, 0x3e6f82373e480f1a, 0x3db01ab33d96ca99, 0x3d96b7ca3d63c3c3, 0x3d5c3f223c7abfb7, 0x3bc5fe853bc0ddc5, 0x3b39e780392fd310, 0x37e2531f37dace7e, 0x370913413673db49, 0x3650306835265b58, 0x351ed6b734fd257e, 0x34f4aadc347132da], fw [0x5ec433075ebbc37f, 0x5eab7acf5e858ed3, 0x5e3b15355e176be8, 0x5d82ce205d10efb3, 0x5cee70085c63a81e, 0x5c44e4f65c296a6b, 0x5beb08fc5b9d59ce, 0x5ac6c3c95a62d081, 0x5a5daa295a327841, 0x58ffb52a589e7620, 0x588fdc815842921a, 0x583e40cc57b23744, 0x5792762556fe9127, 0x56a7f9c756699858, 0x55debfc3556a4abe, 0x550cbb7354e779b5, 0x53fed69953ec0200, 0x53ada091537731b2, 0x531d057c522b81ee, 0x51ff8c1951fea885, 0x51e100bc516f26ca, 0x5109346c509ff707, 0x509c3bdd50610db5, 0x505d4f1f4fec0ec4, 0x4f879e074e7d65f5, 0x4dea1aa44da15758, 0x4cfac11e4cdd48a1, 0x4c9d13904c288505, 0x4bc16e2e4b994c70, 0x4b69e9924b1e8663, 0x4aa8e1384a6a9e20, 0x4a5640db4a4e59f3], fw [0x770271c076ec5fec, 0x76b47f5e766bbc12, 0x765f923775bbc7c2, 0x75aba9f47556e6e1, 0x753d48337531a5ac, 0x744679f9740187e3, 0x73ea3d4973d2e24a, 0x736d0e25729e81c3, 0x7275ade57262cc04, 0x725caec071f79d83, 0x719630bb7178fb58, 0x7110b9f970f1411a, 0x7014f6c67010d78a, 0x700df5236fbbd78f, 0x6fa42bb76e9f3ec1, 0x6e68cca56e605203, 0x6db1a0f76cffdfc8, 0x6ce15b606c99f0ff, 0x6c4512b56c18215c, 0x6bacd4de6ba45a3c, 0x6af6c5db6a256399, 0x69d74503684eaa29, 0x67cff7e667514200, 0x6696b0b8668277f5, 0x667af354657ba7e2, 0x654e581e64fa9e70, 0x6470dee46437493d, 0x63dab8f163235ef3, 0x631bda5262b0dcab, 0x626fe0ac6169587f, 0x60cc3def6053dad7, 0x5fcce77a5ef26629], fw [0x93ccd0ff93c12a95, 0x938e86b793786749, 0x92d87c3192aa490f, 0x926b5c5191d7bc8c, 0x8faf648a8ed5f1e5, 0x8ea2dbf28e78629a, 0x8e732f9a8e6d0c50, 0x8e3fb9f18df6f6a5, 0x8d6dc0de8cf87b15, 0x8cc9f83b8c19fa1e, 0x8bbc6ad38b8e94de, 0x8b0df34e8ab6b574, 0x8996a2a98957b5eb, 0x88329654882f7bdc, 0x86e48170869bbe24, 0x85ee774385e5a221, 0x85481e9d8547dfcd, 0x8509bd2e84ef4a74, 0x844f8a1b83a54551, 0x82885319826653dc, 0x81e9059b81bd2a52, 0x81aaa42c8174efa5, 0x8149da50809e52b9, 0x7fc66f297efd73f5, 0x7eccc5b07e5e1150, 0x7e23d4ad7d944f4c, 0x7d1d8acb7d0a7762, 0x7cf5690d7c83e264, 0x7b9e5af37b67dce6, 0x7ab316507a209280, 0x79beab3979be71c9, 0x7982dab57812dea8], fw [0xa7951246a75c2d8b, 0xa6beddd3a6b3037e, 0xa6ab3e84a5f396af, 0xa5a29696a46d1042, 0xa468bfada3d1ca82, 0xa353ea7ca32ac4a5, 0xa3087e43a2ff4cec, 0xa2f24d58a2da4b21, 0xa2b60feca261e809, 0xa246680ba2437d94, 0xa23322bea14ee2db, 0xa0d6f893a072b180, 0xa06806e59fba4251, 0x9fa923269fa722b5, 0x9f9334569e6fbc03, 0x9e5bfc659ddf7df4, 0x9da8db4a9d98929a, 0x9d282d009d08f17b, 0x9c8c0daf9b818036, 0x9b77efe39b1f5a59, 0x9afce36399a9d879, 0x989cfa0e985e0d50, 0x98276aa698226734, 0x9818f5eb981721f6, 0x97ecccf597a6bc5c, 0x9773098397646e71, 0x9710006796a6db7a, 0x968840ba95a21589, 0x95853ee4956b72df, 0x955b2a2f9536d58e, 0x94fb7f4f94eac495, 0x9457628993f9d33e], fw [0xbf8b6a84bf5a1e6a, 0xbf531342bf133471, 0xbe6c7a43bdac6825, 0xbd7616bbbd188770, 0xbcdfc236bc9e26a3, 0xbbf3fa40bbbbf7e5, 0xbb474d52bae096cc, 0xba16fdb9ba09f9e0, 0xb9b96e6eb980c5c5, 0xb9380279b88e004a, 0xb8249f05b81c8106, 0xb815b4f7b78bf23c, 0xb74e0219b69ffcf2, 0xb6413bafb5d977b7, 0xb5a16ec9b553f4dd, 0xb408ea22b3a5186d, 0xb2f98298b2bffa15, 0xb2766a1db226a10f, 0xb1c5232db0e4b54e, 0xb0db7f15b0580713, 0xb03c5130afe52768, 0xaf270ea6ae6693ff, 0xad9c0f4cad7c6613, 0xad3e8971acca17a9, 0xacc3f983ac5a452b, 0xac404e77ab6344aa, 0xab4c6528ab077afd, 0xaa8291aaa964e081, 0xa950c3b3a8fb2f42, 0xa8ccfc20a8a74ce3, 0xa8549908a7c7d8af, 0xa7c0c006a79cc0e3], fw [0xdb2209d4daaca651, 0xda2c695fda0bc219, 0xda036980d9b82da3, 0xd98cd914d965bf4c, 0xd9659100d9119769, 0xd8b4e8acd87f9545, 0xd7ea39add7142ac5, 0xd6c17f0cd6b7b780, 0xd6a4507ed68b7b60, 0xd681746bd5f7b4d6, 0xd5d0d094d4ddb8f9, 0xd4b5679fd3794a5e, 0xd33bbd0fd2034666, 0xd1ffe9a7d1c593fc, 0xd19760dad0380d7b, 0xcf7ea9d8ce9c7c55, 0xce1ba1f1cd8773df, 0xcc5ad8a9cc442358, 0xcc070c87cbe592e0, 0xcbd2e2fdcb66b879, 0xca89114aca08b33e, 0xc9882b91c7605b62, 0xc6fe3226c6db96dc, 0xc6c78f7cc6b746cc, 0xc664223cc65d6eea, 0xc646e132c5aeb4c9, 0xc4db8f0ec458dce0, 0xc3a82a75c39f1924, 0xc368767ac360b391, 0xc3582dcac2e7c830, 0xc1d34454c16472d4, 0xc10b8127c0620770], fw [0xf61e3276f5af5c7d, 0xf5798cdbf52e537a, 0xf5044712f4410ca8, 0xf3918dccf251de27, 0xf1a52e10f1927e2d, 0xf0b23af8f085f595, 0xefc896e0eface2d6, 0xeed23f33eebf9c04, 0xee142671edfa4340, 0xed041c07ecf0eb0f, 0xec6ab122ec03a43d, 0xebfbcaffeb30ca54, 0xea9b2a3eea8612fa, 0xea47263ce994d3a4, 0xe980bba2e950ce8f, 0xe8aa1eb6e892b5cd, 0xe874d28de78b2e75, 0xe77bd205e75cb429, 0xe7534fd1e694d6c8, 0xe689d8aee621a2a0, 0xe5ee408ee5d6be06, 0xe54b05b4e49d8093, 0xe35e1d90e1f5960e, 0xe1c83949e1b8ae5e, 0xe1a327b7e108680a, 0xdf2dacecdef82be9, 0xdedfef8bdebd82a0, 0xde4c7043dcb31228, 0xdc74256adc55c239, 0xdc21b713dc02e50f, 0xdbdeae47dbcd8f30, 0xdb9912e7db79257a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc42be4, 0xff77be8efe76abf3, 0xfe6f2752fd2d8ca0, 0xfc18a58cfb058bae, 0xfae4482efacdab20, 0xfab6150cfa954843, 0xfa84e7d4fa77284e, 0xf9223784f8d4a738, 0xf7852f2cf7757ef8, 0xf6797709f6399f11]]
def HTl7 : List ℕ := [fw [0xcfa051e3cdcf85cf, 0xc859b7b2c706acc8, 0xc6fe3226c57f3b83, 0xbf3490dbb86ac79d, 0xb58c502baf45d9ea, 0xaf07787babbae59f, 0xa8fb2f42a71b4618, 0xa3bc6686a3087e43, 0x9fb9830f9d6ac972, 0x9b0e754699a1e704, 0x95a2158991cdb333, 0x908033429078aea1, 0x8d0f12fd859b151b, 0x845b65767efd73f5, 0x7b9e5af379855954, 0x7567a4df73d1c098, 0x73c235ad70c709ef, 0x6d2b9123691db214, 0x5ef266295ddc6a4c, 0x5d703fc855debfc3, 0x505d4f1f4da15758, 0x484ac2fe475d7c2c, 0x43ceaa7c42e50664, 0x41eeaeb7413095f5, 0x39a6483235120592, 0x34bf973b2e9594fe, 0x297579e024e20380, 0x1f77482d1f020264, 0x17f7fe9216f1a7f8, 0x1491da68137e76f4, 0x12a7da0808f5e73b, 0x5dc6999040124d2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff5cbdf6fae4482e, 0xf7852f2cf0fbed73, 0xf0c54ac9f0b50219, 0xf0449c7feb093c74, 0xe950ce8fe773d208, 0xe71642bde694d6c8, 0xe1f5960edc74256a, 0xd8644f4cd6c1b4d0, 0xd1c593fcd0b0becb]]
def NB : ℕ → ℕ
  | 3 => 2
  | 4 => 14
  | 5 => 23
  | 6 => 11
  | 7 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xac39babc009e43f1
  | 4 => fw [0xfc630532e9fe558a, 0xd80bc366c4d0985d, 0xaf3b514d9b4efac8, 0x89d609a9758ba2e3, 0x650c5e3151d07cf8, 0x3cc8df9325d3e5e0, 0x14edd326003f720f]
  | 5 => fw [0xfc69a84b, 0xf0bd1698e6f75fd1, 0xdb521e9cd0452fbd, 0xc54bee3fb8ee3356, 0xaeab4c1ba0498f40, 0x9378674986ef529a, 0x7d9756f9710b9b32, 0x6718b03a59e4f55b, 0x4e5883744360a59d, 0x385b915d2e2d6ad1, 0x223a77621688e098, 0xb691f54000344ea]
  | 6 => fw [0xf6399f11, 0xdb79257ac0620770, 0xa79cc0e393f9d33e, 0x7812dea85ef26629, 0x4a4e59f3347132da, 0x18e74b1700574528]
  | 7 => 0xd0b0becb040124d2
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | _ => 0
def PTl3 : List ℕ := [fw [0x43303003f31300, 0x7e330003b3130035, 0x313014e323001930, 0x3001830300123030, 0x15434000ae33100f, 0x331300df313007e3, 0x40005533100ca313, 0xc531300c430200, 0x834100be31200b5, 0x30300ce33100a632, 0x300a030300443310, 0xb63310050203015, 0xf32100da321006d3, 0x3006c30200d2321, 0x5e31300bc32000, 0x3d302015f33001bf, 0x313015f340000833, 0x1005b20300093030, 0x21332001b330000, 0xe3320317340017f3, 0x1301013130034313, 0x15e31301d631300, 0x413120311331005b, 0x221003332302a020, 0x40026330019b3130, 0x1c331000c310000, 0x1301007a32000ec3, 0x41000b321006e320], fw [0x64302006332000c, 0x1303028f34000473, 0x200b0303003e313, 0x11e303021634001, 0x5433001873410087, 0x313024a331024033, 0x1006830300e83130, 0x4f30301ea323003, 0x93030024340002c3, 0x3002a30300ac313, 0x1e303009f31300, 0x2432101b73230005, 0x30302a0203002433, 0x77323021f3400, 0x663020050204023, 0x43400059303005b2, 0x4004c3130167313]]
def PTl4 : List ℕ := [fw [0x1fd350009c35002, 0x2a34301e332102d5, 0x35100c432100a731, 0x40027320011f3130, 0x1e1310002b341008, 0x9351014334001d33, 0x1300a53020034303, 0x25632101e133205, 0x3630200b03410082, 0x313008f302007230, 0x201c430300813210, 0x213343020d321001, 0xde30000432000023, 0x12029134001ae313, 0x194302007330400, 0x8c33100c023203de, 0x3310134312007430, 0x3007130300e83300, 0x2a00002f2302045, 0xe3130326314006b3, 0x1201e631201e5312, 0x1301006c35001, 0x6f30301f5343001d, 0xe31025921001d334, 0x1026330301713030, 0x13a3130041331001, 0x2221012820203113, 0x300001000001d501], fw [0x453210335a4101, 0xd334300303230214, 0x33001bd343001d40, 0x20005313010d3500, 0xc700000fd31301e, 0x2303001d503022a3, 0x31003630100cd321, 0xe535201aa34302, 0x80341027e3400110, 0x33002b33320335b4, 0x1010b34100782210, 0xf130402af31202a, 0x2343019334304e82, 0x1001db3210391320, 0x3af210014734000, 0xd7313001d403001d, 0xf2001e930300eb34, 0x1013d30100e23500, 0xcc3210051302026, 0x312050330300cf3, 0x20096321001df30, 0xe734104e721002, 0x7f312045e3510046, 0x30202d7b2103a733, 0x100bc31202773430, 0xf31000b6323004, 0x32000be313025f3, 0x300513510038310], fw [0x2ca313005235102, 0x2f34004763430326, 0x343022734300fb33, 0x7e30204e03210, 0x34834102ff34002a, 0xa321022a34102753, 0x320180b210258314, 0x1be221001032001, 0x5035001e93500065, 0x30300cf312000b32, 0x25122101230000, 0x11435000d8321031, 0xd343052a20202023, 0x4200b830302ca341, 0x1e340028031302, 0xc633200b5330027e, 0x302004230203e031, 0x4001df2100963300, 0x5d303005c320002, 0xf331014335000b33, 0x20004f30104b0302, 0x541320002830201, 0x2532300f22120026, 0x321020f330019f31, 0x2020d30205143400, 0x147303015d330019, 0x6331011e33000092, 0x23000e30200fe310], fw [0x2ca343038132002, 0xc5312037f3200488, 0x3130022301020230, 0x402a632104143130, 0x4033201e0352000, 0xa301033034100553, 0x200543030052302, 0x325303001d40003, 0x203310096331036f, 0x320009133200a035, 0x1e934001eb3200, 0x2fd20201ef232030, 0xd313026630303653, 0x41000d32000df330, 0x399351001130102, 0xff30300203230010, 0x3100490341028034, 0x3004b351001c3230, 0x18302027e342050, 0x335000eab2102ce3, 0x41006c33002a6302, 0x114303009634001, 0x8232101aa31400ae, 0x32103e1340016335, 0x1004330102fc3300, 0x4542320316341032, 0x343003a351020b3, 0x1302873140432314], fw [0xd6323004030100, 0x4733003eb32400cb, 0x302009a320004422, 0x101e721202003510, 0x27734100c2323032, 0x53430040341010a3, 0x12031a32004ea303, 0x4d922103c832003, 0x2034102583130039, 0x32103c632000b832, 0x3002b33101133510, 0x157313013d332030, 0x2341001034101543, 0x3103032210572302, 0x127221014d31302, 0x3d33403b2320001e, 0x3300244320001c33, 0x14320013f3310, 0x133200196350001, 0x732102ff343009b3, 0x2300ab321029b303, 0x7f332002532002, 0x2f3500501320004b, 0x331010733001d835, 0x20081302020c3240, 0x1d100039c34204b, 0x831202ce310024b3, 0x300017340010a302], fw [0x15d340034135000, 0x1d10100893310370, 0x31402c3312001934, 0x3012932300a53210, 0x19f20200de221010, 0x331200d1340041e3, 0x41043a3420100313, 0x3321011c32104, 0x3234301703500008, 0x32400b8350002c30, 0x2011432302c83410, 0x143330013d351028, 0xd3510010351000b3, 0x410006313003b320, 0x1de10015d35000, 0x8233001d63020026, 0x221007d331005923, 0x2050334001ce2020, 0x4fb3020315221001, 0xde20040835204ae3, 0x5000753020377313, 0x20f34002f635002, 0xa2341036f3120196, 0x3300126351002135, 0x1014f31303553300, 0x1263320399313022, 0xb350012a32100dd3, 0x2012733104ae330], fw [0x4ea340001831201, 0x1d331016522101da, 0x2120115321022832, 0x30203202029b3400, 0x1a30200ed342001, 0x6313005a30200513, 0x32001131300ea101, 0x34313019c20202, 0x403120218313002f, 0x334016c332007532, 0x102ba21000743430, 0x7134301ce321001, 0x8310006e312000a3, 0x120113331006b342, 0x42f34103aa32404, 0xa0312002331301fd, 0x34000eb331022f33, 0x20033100033320, 0x3a232101b7332031, 0xd341023c303045d3, 0x31001df32050b331, 0x1730300d233102, 0x56320002b351001f, 0x302014732100d733, 0xb33201473130, 0x410341015b313018, 0x832102d233400513, 0x4101de32000b4331], fw [0x1e31303d132001, 0xd4212001d500026d, 0x33002b7302007730, 0x100f132401073500, 0x92304004c312029, 0x313016f331039b3, 0x31028f3130239331, 0x15f331000330404, 0x2534103913210176, 0x303029b35000a731, 0x30060313001e3210, 0x603510070310017, 0x930200ed35200e53, 0x4202793130087212, 0x2e6340033335204, 0x8342001f301011f, 0x221001d4010001b0, 0x103e132100053030, 0x1e3500064313005, 0x234100be34303ac3, 0x12028c32001cc323, 0x122220009a35201, 0x92b41004230102eb, 0x3300357313027532, 0x26301009f3020, 0x6530400a2342021, 0x830303a1351047f3, 0x201e632004de343], fw [0x15330010b31301, 0x8313014f3510168, 0x34300a0330012432, 0x1001434200ad3210, 0x3093120147350018, 0xa31000a21200163, 0x43003233100e7313, 0x244312035c34100, 0x2721202fa202033b, 0x3300291332006331, 0x303e932100173500, 0x25c2210139343001, 0xdf31008c330033b3, 0x50035220201c0331, 0x180a41005030201, 0x5d32102d632302d3, 0x31201e1351004530, 0x2030720202e63500, 0x192a3102c4323005, 0xc232003c32301073, 0x4000f63100144302, 0x60341003930204, 0x9d314002c301002b, 0x3030321331045134, 0x300b031300a03400, 0x40351001033200a, 0xa35100a8331026a3, 0x51033f3400021303], fw [0xb53310192a2100, 0x99313032432000b0, 0x343007e342006934, 0x2051430301fc3500, 0x1aa313017e321028, 0xc2100200341000d3, 0x100382200465313, 0x7313004e34000, 0x8a3240088324009c, 0x3030065343026331, 0x3007d34301533510, 0x3a34102c8303007, 0x9321015b35104073, 0x20030f3300321351, 0x2bd312050731200, 0x17010049221013a, 0x3030179312003233, 0x5130100933030, 0x35c35101b4320002, 0xf341016631300223, 0x51001533102af302, 0x192a4100b834000, 0xab30201613020113, 0x3410464340000734, 0x1003b32103cc3510, 0x1343020031312026, 0x33410180101002d3, 0x24003f3130355340], fw [0x93313000b30100, 0x5333003e1330001d, 0xe3202d5341046432, 0x100d4342009a3420, 0xb321010b343000, 0x7343010d34000db3, 0x13007c303007c313, 0x10d330007630300, 0x96350002ab100072, 0x31200dd21000b734, 0x1000032000eb3430, 0x60303001d102006, 0x9323001930400623, 0x200ad320001df10, 0x4b30300e734300, 0xe631304c834101b7, 0x350004e303009722, 0x1000830200063030, 0x3d32301fc340015, 0x3341003a30300213, 0x4102862320355350, 0x2d7a31000031001, 0x9210100b4343000d, 0x3210188202048531, 0x20022302010e3230, 0x3f3302010d323019, 0x2b3101b7340053f2, 0x2007634000d1350], fw [0xf302023033200, 0x4f30203a43210115, 0x3020076343014d34, 0x300e932301263410, 0xde31300a2314002, 0x1313023f35101fd3, 0x301443210263351, 0x4b8320005832103, 0xf4351006934302cf, 0x2020067332013c33, 0x2026631300173130, 0xd0323001233100d, 0x4323000c31000413, 0x1400c83120110331, 0x4e343000931002, 0x8734301e432000ea, 0xb41007b302010f35, 0x1010933004853020, 0xeab3100d130300b, 0x731301fc33000743, 0x40071304003a313, 0xfb331007932000, 0x1c34000223410400, 0x303006330300cb32, 0x1006231000462320, 0xe9342011d343025, 0x8343016331000993, 0x3017c3210230351], fw [0xaa33002d7a2100, 0xb35100e9343001b, 0x3230002310015130, 0x3009c31300df3310, 0x9a3100019303033, 0x5b2101d231300523, 0x3203e93200195330, 0xdc32000b321001, 0xa83140066232000f, 0x312001c350008d33, 0x3e135003093100, 0x8b32004ea35001a, 0x5221008533000083, 0x40464330019a343, 0x312001634100, 0x7831301b431200b7, 0x34302f2312009c34, 0x2b63130335a210, 0x187314019e22102b, 0xd2020514350027c3, 0x1304643500106221, 0xeaa31008f32401, 0x73230335b310162, 0x313001d502018e33, 0x2004d33000363200, 0x56631400be314025, 0xf31300eaa41006c3, 0x40014a3210073343], fw [0x2d33020, 0xe23400053331016, 0x531300e2320015d3, 0x1300113030131220]]
def PTl5 : List ℕ := [fw [0x79340003432100, 0x6db510012b31021b, 0x302002d304001400, 0xf833200067010, 0x6db12004972100c, 0x13030013b1201983, 0x1300073100077b32, 0xac350002434000, 0x7b3430175313002b, 0x30200c2312008234, 0x3010633100ee3130, 0xcb702004d212007, 0xd343001e33100243, 0x34002631300dcb31, 0x333310127e2000, 0x613100021a510024, 0x32100eb332007b31, 0x401713230061e410, 0xc0351001a313007, 0x134300703130061f, 0x2000c034100b2334, 0x43213000600000, 0x6b12006b34300ad, 0x33400a8702006834, 0x3007135401dc3600, 0x6f313001e34100d, 0xe332001c30400552, 0x1300d03210134202], fw [0x5b335012a35300, 0x9a35101c131300a9, 0x3230057313028e32, 0x61f3100583030, 0x1bb31300b630200a, 0x4314011c315005e2, 0x300a3314009d314, 0x5f332021b33000, 0xe23230049a51008c, 0x3510167b21002f32, 0x1002a00001dc3210, 0x96354011c31300c, 0x9351009531301b23, 0x4300e7b020048331, 0x109343004731300, 0x9234301ab343002a, 0xb020044313004630, 0x4002100000d63130, 0x6150300fe32300f, 0xd31300c330300fb3, 0x4301153430043302, 0x8d33201a731300, 0x893140088323003b, 0x3040077b02000433, 0x10372000873320, 0x114343003e321021, 0x4f0100c2b0201123, 0x4300b835000fc343], fw [0x6d312000236000, 0xc633100083310068, 0x3040135314006150, 0x200cba4101d53610, 0xa12210018330003, 0x93510130332012f3, 0x13012b33100c3360, 0x12a34101e133001, 0xd732101283430069, 0x32100b831400dcb0, 0x2003434000af3500, 0x49000004d21300d, 0x3a210065303002b3, 0x5100fd33400d3a31, 0x10d202016030301, 0x227200061e3100cb, 0xb3100ae34301d034, 0x100203020229f100, 0x229e40002a70200a, 0x8b31020c340011c3, 0x540122b5100b2314, 0x12a354011934300, 0xa7314028233000a5, 0x31300a434300ad31, 0x400a33430162b200, 0x11634300a1341000, 0xe201003600000a03, 0x1301a432100cbb02], fw [0xcb61200e834300, 0xaf303008933101dc, 0x303006d000002172, 0x100e135000611040, 0xc52320088313014, 0xf3430077b1200147, 0x200ea354006db02, 0x132331001270201, 0x4a3430102b0201a9, 0x3500127b01016e22, 0x100db31400c33500, 0x91304014634300e, 0x234300d83130077a, 0x520139b210081721, 0x1d33000b1f4001, 0x3e33000153210028, 0x33000b5221006100, 0x287e10014d3310, 0xcbb410006302009, 0x6221000433102823, 0x40002aa51006db31, 0xd8321000333100, 0x61e4200a53300132, 0x3200175303006e32, 0x1008d33100d33210, 0x214e010042232023, 0x3330006b3040021b, 0x41006a3130138354], fw [0x3d34000a733100, 0x3033400c132100a5, 0x3210002303010a35, 0x100a133401613310, 0xa3300167720006, 0x22020170b1201363, 0x3101013320114221, 0x106332009f31300, 0x6d7020081000002a, 0xb4101221010013b3, 0x100d31010229f300, 0x283340124221012, 0xf330010231200f73, 0x3201603320026321, 0x61f21009a33100, 0x983600021a210020, 0x3030049a21007700, 0xfe32100fd3140, 0x3e330024d203010, 0x2a4100fb341008b3, 0x21008c332022b330, 0x1e3030014b4100, 0x14a410049b41027f, 0x3600168321020233, 0x20045341006da310, 0x264f01008c341008, 0xa32400eb32101677, 0x2100ea3430153341], fw [0x17b332028833000, 0x137120127e010061, 0x504013e213013420, 0x3011c34300a80000, 0x2d31400d0721002, 0x213017cb510036b, 0x3100d7341013ca31, 0x9834000e830400, 0xb150200523340287, 0xf1000c2302002830, 0x4011c31401543020, 0xaf36000b1f3000a, 0xe314015230400ad3, 0x6001d7330016e353, 0x112313000671200, 0xb1e20019134100b8, 0x3310061404017731, 0x30012712014a3140, 0x3032100a630400a, 0xc340003d331003c3, 0x1200c3341002aa41, 0xae304010a31301, 0xbe35000b6303009d, 0x301005e202011234, 0x101372210214e300, 0x162b310106321022, 0xa30200a8a5100a03, 0x4017c7120122b20], fw [0x1aa3430061f3200, 0x3b36101713030003, 0x31000213020118b2, 0x453610122a510, 0x13f3430006b01020, 0xa3200073331013d3, 0x23006733400b1104, 0x11b22101dc34000, 0xe431300ce3210003, 0x330000f3600012b4, 0x1003036001363320, 0x16f3120127f40016, 0xe33401b433200c20, 0x1b132300c2b12, 0x615010127f3000, 0x9b221010e1010012, 0xb1200c732100db33, 0x1001122101667120, 0x61e20023d313021, 0x2203002d36100133, 0x2012a31300e1360, 0x128332009832100, 0x333300132323009a, 0x341002a3010120b3, 0x1016710100283600, 0x77b420061403002, 0x8321012a35100b1e, 0x42016131200b1b01], fw [0xf922101d034301, 0x27e3000e7a3101ce, 0x3430086323016133, 0x200aa34101143410, 0x1c035301df35101d, 0x7332008433100833, 0x201c93320153313, 0x15b3430167a2100, 0x1834000153010151, 0x343002ab120127e4, 0xa8b4101013030, 0x62203004b330017, 0x220201d7331004f3, 0x4101be343014d343, 0x154332023622100, 0x4f36100443100285, 0x3300167b20018731, 0x3015232401af3420, 0x1052130013b0100f, 0x730301dc35000603, 0x3002ab31014f313, 0xdf321022950000, 0xa30100cbb510036, 0xb010024330000830, 0x101667020013b510, 0x170b0200d0000005, 0xa34100a633000e7b, 0x310014b3101a9340], fw [0xac33101e535301, 0x7435000b4341003d, 0x32100211010229f4, 0x37721004f3310, 0x2234000ab301010, 0xeb2100b1f2101eb3, 0x32017634300a6334, 0x120a51014c22101, 0x7131301d1331017c, 0xa41025136000b140, 0x3016b350005b3210, 0x13a41014533100b, 0x150401be3210102b, 0x31009c33101c9321, 0x21b21013ca2100, 0x6433000193100094, 0x3230168331001733, 0x1e73140037b200, 0x3d3300036b21003, 0xb331005232101df3, 0x430014321016e354, 0x21a31002b33202, 0x2e33001402210061, 0xf4100573030036b5, 0x1017fb0201683230, 0x13822100b1404011, 0x8720013c10101df3, 0x5400073300115341], fw [0x25c302000534300, 0xee20301153600209, 0x354001230100fc34, 0x36a4102823500, 0x42340000234300c, 0xb312000133101d73, 0x200040320000c301, 0xc7334008b23100, 0x3933101903430077, 0x702018e314003a33, 0xb1f32018d3430, 0xf34000b7332003, 0x933000c1313013f3, 0x4013a331028e330, 0x27f340006db4101, 0x803500061f100101, 0x2120007312021233, 0x2000235000323310, 0x27a21001edb12011, 0x8b12006a30300bb3, 0x230061f400136303, 0x2b341018d31400, 0xab332006d71200bf, 0x331002a10101f633, 0x2018a321012d3410, 0x10eb02004832101a, 0xe221017933100633, 0x2100693300139a21], fw [0x15a36000b730102, 0x1450000b73610048, 0x33000ee323017c61, 0x20004332016a2030, 0x723500003332000, 0x120100c332100013, 0x30053232001c354, 0x4e303017333001, 0x67321022322100ab, 0x361028433000e770, 0x200bf34100183310, 0x270210014d361004, 0x623200c031302823, 0x60000430200aa361, 0xde31200a8b2100, 0xb1f2000126120013, 0xa510036a21001031, 0x300aa3320120a210, 0x30330015b221000, 0xd343015130401597, 0x200167a410146361, 0x146341005334001, 0x4d304000b33200f7, 0x2130049101009d36, 0x100d233100263600, 0x1a6343009d332011, 0x871201e9b0200ae3, 0x13010d203022b350], fw [0x3f341000430100, 0x6150000c9313003e, 0x33101ad101010932, 0x3023834301803600, 0x13a310162b21015, 0x9b10002b36101642, 0x2003834101dc343, 0x35343017632400, 0x72321000931300b1, 0xe41002ab01023034, 0x3017030200323320, 0x36a5101e4212003, 0x1313000c21300393, 0x41001f3010069331, 0x2c353007533000, 0xa7221002b34201e4, 0x213003b3410120b4, 0x100d332002297100, 0x16b34000fc31300b, 0x8304013020301743, 0x6001b7b0200a8b01, 0x12101002634301, 0xc7323009c2210000, 0x310001a361003034, 0xf31300073130, 0x1d321020a330016, 0xb36001d821300b73, 0x41002ab510061101], fw [0xa8a31006034300, 0x3d334003c3130014, 0xa3100a030301f434, 0x301ef35000dc3020, 0xcf3320214b0101f, 0x233201f034300777, 0x1011e3230030331, 0x38303011533001, 0x121300e433001f4, 0x3140119323004431, 0x200b140100c83320, 0xc1350005631300f, 0x1221019032400223, 0x32018e331001d360, 0x116323003132302, 0x7f35000513430050, 0x32100f821200dd33, 0x1020622101b63300, 0x2833100b1f0100a, 0xb341024935400cb3, 0x2010c3300159620, 0x1b313001c33202, 0x2b340000a302002a, 0x312000931201d321, 0x3001530200131010, 0x393610046354017, 0x93230043332001e3, 0x40013b410162a21], fw [0x79343005a30300, 0x12a5100593120014, 0x30200a8a21005832, 0x30061e4000263030, 0x743230012302007, 0x332300483040012a, 0x3101c73130048360, 0xb202007131300, 0x703230125304004f, 0x3030061f4300b110, 0x100c130400eb3030, 0x229e10003d360027, 0xf343006f304026d3, 0x21026c3540055303, 0xa8101004530301, 0x3c321020c3430052, 0x33501f5b1201ad32, 0x10127f32000f3300, 0x1692020229e30012, 0x7f4100e7b4100361, 0x101a43300061102, 0x17cb31002a61201, 0xf83500130312012f, 0x3230034331009933, 0x100983310036b410, 0x1fb3130031303001, 0x4a210012b0100443, 0x20036a310020323], fw [0x9f343000033001, 0x27f21016b323009e, 0x34100e7712009d32, 0x40127f2000003310, 0x12d31301ef360000, 0x73230006b0200913, 0x430078312022e320, 0x23533201ea33000, 0xb1e01022a312008e, 0x3310005354010521, 0x20077a42008c3010, 0x17d3030231343001, 0x36120038304022e3, 0x31022b343020c303, 0x5f301000034300, 0xd93310005353027f, 0x30301cf360007231, 0x301d830201cf3400, 0x269b020063334008, 0x734200f721200583, 0x1024d2020067331, 0x5a313005a36101, 0xc836001d13030066, 0x304006e32301c834, 0x1dd71200067020, 0x9130300ad330005, 0xd30300b1f3100fc3, 0x21007b35301ba303], fw [0xa532301edb0200, 0x253510001320000e, 0x342015c2210012b5, 0x100be34100233430, 0x22b3600093313018, 0x2331024121300223, 0x5402123310029321, 0x17a221009b31300, 0x1f33101be3030025, 0x3530127f01021220, 0x2002334200b11020, 0x1a933000b6331001, 0x4b5100b434300b33, 0x320214e2000fc350, 0xf933101a936000, 0xb1100001933101f8, 0x3300018343001734, 0x301773230120b210, 0xab324007a303021, 0x4f3001f230300123, 0x12013e2100086324, 0x1b343007633400, 0x534101f03040018, 0x34101f8360000432, 0x100a435300743130, 0xa3353027eb02000, 0x332101ef34000843, 0x340083303001d340], fw [0xe6343004d33200, 0x2835000c13140038, 0x343005435301aa31, 0x3001370201ee2210, 0x14b020036720019, 0x1340000034000c13, 0x6000513530012b02, 0x30314004e31200, 0x2734200093010223, 0x3320006312004232, 0x4002c35400403320, 0x1123400024360008, 0x1720000c3230203b, 0x201ba302001f330, 0x81b20002831400, 0x39343001d3430025, 0x3140097323001e36, 0x1021e72000333320, 0x90303008f30300a, 0xf313002e31300b1f, 0x4300c2702001a340, 0x2c315000f32101, 0x68303025c3300214, 0xf20020e31300ad32, 0x1001e343024c2120, 0x16732000c8354013, 0x1303022a30300113, 0x430001301002c313], fw [0x1d821001d330200, 0xb31301642030226, 0xb020027323010433, 0x1007236001ce3130, 0x10c3600064323004, 0xc3310032312004b3, 0x1200d52210057323, 0x4535100bf36100, 0x54341013972100da, 0x3030002314006031, 0x40001323010ea210, 0x1d3310002304022, 0x9e2001c430300523, 0x5400513410041343, 0x12710001be31300, 0xc331300217020049, 0x720008e330001a30, 0x300b431300603130, 0xb4361000232100f, 0x343017e22100063, 0x1002d3510013312, 0x44323001133100, 0x5435400eb331005c, 0x342001a35100e931, 0x40061e1000533540, 0x1a3410034360002, 0xf3530051354000e3, 0x23003d341003c332], fw [0x6f343000932300, 0x4c3120008323004b, 0x323007f221011c35, 0x30130202000e3430, 0x7b3150012a41019, 0x930300793140021b, 0x2001f32101d3210, 0x531300cba3100, 0xa3320041331007b, 0x313006731400af30, 0x4006231200793130, 0x1c305012b221003, 0xb3510066343010c3, 0x50006f3140075331, 0x5351022910000, 0x263500036301020c, 0x3500069323005e33, 0x1013972000303500, 0x6433100f6313026, 0x4e0100933030013b, 0x20000341010c343, 0x2f334009530401, 0xb343001d3500010, 0x301002a302000d30, 0x4011535000793030, 0x2a712000b203010, 0x8343010733200d73, 0x1300f02210014101], fw [0x25343002c31400, 0x21b3100243410235, 0x203000c3020061f3, 0x61e30027f3410, 0x127f4300a431300a, 0x3313009531402543, 0x30006030401be304, 0x82342002132100, 0x463050091314001e, 0x35100b1e40002734, 0x3004330300623230, 0x76221007d342008, 0xe3430025354020c3, 0x60008634301b4330, 0x3e323009835000, 0x9131300983300084, 0x34100203130214f4, 0x5e312008e3410, 0x7f3320035324003, 0x6b20001d34100323, 0x3007b35400fb350, 0x12710200b232100, 0x2e303001b221002b, 0x3040126341001a34, 0x3000f343006c3420, 0x24bb02004f351001, 0x5331002631400113, 0x4101603310075302], fw [0xb1500012710101, 0x5831300fc360004e, 0x31300a9313004c33, 0x2001f23100723040, 0x4321000c334300f, 0xb340009635300a63, 0x14003f33100be351, 0xa4354003b34300, 0xa335400453130092, 0x342012750000e761, 0x200a034100a23030, 0x38331006d302003, 0x43500061100009c3, 0x4100cb1010041341, 0x8d330007f30100, 0x14b210034330003f, 0x35300cb712009534, 0x300fc33000943430, 0x134312006c32300b, 0x1e300288332002d3, 0x4300a9321002c343, 0x10c340003732100, 0x7230300a43150115, 0x31300a33150014a5, 0x1002d313004e3020, 0x2f354002435000d, 0x93030214e4001143, 0x13016a2020229f20], fw [0x10303000d30300, 0x1b34102363230092, 0x323000930200a830, 0x10008302000b3120, 0xca3430014721006, 0x5313008d30200ee2, 0x200643210230313, 0x6231301b432101, 0x22b2100c7354000c, 0x31200a9330028ab0, 0x2005c33200c13430, 0xf350005b35400b, 0x231300be34300d83, 0x230122a3100d7343, 0x5831301a622100, 0x5e33200023130056, 0x34301be360000132, 0x1000a33100bb3430, 0x5431300ad31300c, 0xbb1200d0720005c3, 0x4300513130049b31, 0xb6332004e33200, 0x4a33200823230254, 0x3020056354002630, 0x4005435102141000, 0xac341007d323004, 0x831400be35400473, 0x3202352020051351], fw [0x6c34300, 0xae3510020312006a, 0x323016531300d234, 0x1000f31400c33400, 0xd372000a6350011, 0x5340023c323023c3, 0x300096334008d321]]
def PTl6 : List ℕ := [fw [0x1c3700023e0100, 0x16e410016104001e, 0x3510011332001033, 0x1004735000060000, 0x6b010005b41001, 0x8e410045b0200123, 0x420044b130016e32, 0x6e53000500000, 0x1d35100033700010, 0x3530017b02001810, 0x16e4200065030, 0x23e40002e370001, 0x7e41002f321000f3, 0x4300177010041b32, 0x5b32001c35100, 0x6e51000f3640018, 0xf30002e313000e33, 0x20010330000d3320, 0x184000019321002, 0x4720000672000053, 0x20006f31000e343, 0x17e30001bb6100, 0xd353003bb320023, 0x5000041b02001a34, 0x20019342000c3310, 0x1b3310020360001, 0x6f210016e210023e, 0x500005712004b330], fw [0x12340001a31300, 0x650500193130043, 0x3600026314004234, 0x16101001b3320, 0x18f420014203001, 0xa34100193410017e, 0x50001e3600019340, 0x33030044b3200, 0x23b0200064050026, 0x3510049b020024e2, 0x253150016f420, 0x253130046b13004, 0xd3300018e5400065, 0x200173210003304, 0x41b12003010100, 0x21314002e3210017, 0xe540020341001810, 0x400417310044b020, 0x1d3600045b32002, 0xf37000153430016e, 0x54004b3700023100, 0x1e314003820400, 0x1432100061050030, 0xa310017400001870, 0x10017e4200171040, 0x15364001d314002, 0x1323001434200133, 0x430006f510012321], fw [0x20313001036000, 0x1f321004fb120016, 0x5030005713002d34, 0x10017e52001e3430, 0x142040018f51002, 0x351001f3420006e, 0x5200173020024100, 0x17e40002e35100, 0x6e320016e51001e, 0x354001d343003533, 0x187210017f320, 0x16e520017e02004, 0x33700042360001d3, 0x30017f51002f350, 0x23f50001c36000, 0x1d3540016f310017, 0xf40001c3310024f4, 0x24e4000185040, 0x6f430043303002, 0xbb61002bb020030b, 0x6100433040029341, 0x28341004733000, 0x3e321001c3530049, 0xb3200175040017f4, 0x2002832400033210, 0x16504001bb41001, 0x6f41002832300064, 0x4001b3210017102], fw [0x1bb020006e2100, 0x6f520016e300006, 0xe3100002210024f3, 0x3831200373410, 0x17f30001c340001, 0x810500353140024f, 0x4100283040023f30, 0x24f42001650200, 0x640000343410004, 0x340002e3600023f4, 0x2002e3500023b010, 0x5b510017105002, 0x122100180000030b, 0x41001ba610005b13, 0x18e53001610500, 0x3532300167020017, 0xf520005b12003b73, 0x4d3400018f500, 0x1b7300005702001, 0x850300067010016f, 0x5100170000030312, 0x223430017e5300, 0x1a34000160000016, 0xb020013221002f34, 0x100223640016e530, 0x1b7310021343001, 0x75030018e5000303, 0x310016e50002e314], fw [0x3f351000233200, 0x4173000167210023, 0x503002f3130023b2, 0x10016f430018f310, 0x3e3420016f52001, 0x7500001840400013, 0x410024e510016500, 0x2ba31001850500, 0x2f35100003410016, 0xf01004b360002d31, 0x3004332100163010, 0x1c3500023e52001, 0x7f31002c33100247, 0x1000174040017721, 0x2d351002bb4100, 0x1750500033600023, 0xf510018405001640, 0x4002b32100057030, 0x165050018e30001, 0x8f400024504004b3, 0x4000174050029313, 0x28313000672100, 0x185020023e300023, 0x504002f360001640, 0x500293510005b010, 0x43300037313001, 0xc3300024b100006b, 0x200038314001b000], fw [0x17b010018f2000, 0x203400018b210006, 0x4010006f01004471, 0x20023405002bb310, 0x44b410046b02001, 0x7e51003e33000245, 0x20017f020046313, 0x61020006f5400, 0x103210016f32002b, 0xa610024501000510, 0x100013400018b010, 0x443130017f50002, 0x350200457300016b, 0x2100061030050730, 0x241050018e5200, 0x24e2100283030006, 0xf300018e32000533, 0x2001d35000231050, 0x343130005613000, 0x4331004b35000033, 0x5300433150024000, 0x42330003435100, 0x423150018f430024, 0xe530043313001b72, 0x1003f31400053010, 0x42313003e323001, 0x933000245030023e, 0x53002c2210017f43], fw [0x171000016e4000, 0x171010024f43001e, 0x37000372040024f5, 0x1001522100413310, 0x3ba210023f43002, 0x4e10000e30200203, 0x500024f200030b02, 0x64030006f2000, 0x17b210023f520023, 0xf400016f300024e3, 0x23e21001d3700, 0x6f50001d321001, 0x7e010023f010044b, 0x3003bb410018401, 0x41a310018f5200, 0x41a410024404000c, 0x3410024505002b70, 0x3001d3040023f310, 0x234040012330001, 0x7401004961300235, 0x500103400049b61, 0x457120017e3200, 0x43305001e321002e, 0x3040006100002f34, 0xc30200307300, 0x466120046b61002, 0x4405002bb030016e, 0x310045b410018e51], fw [0x3354000734300, 0x24b210047360002b, 0x7320023f210024f3, 0x1003ba6100013300, 0x73410005313000, 0x3305000822100043, 0x430023f320003315, 0x23e510023f0200, 0x5312001e3300004, 0x3410006e20002370, 0x1000f32100033130, 0x3b7200006f53000, 0x2331003e34000143, 0x310016e01002b721, 0x10370000134300, 0x247210006e400006, 0xf320000343001233, 0x1000234300142020, 0x64020010341002, 0x4e520002342001b7, 0x3200013240010350, 0x24e320016f4000, 0x1810100003540049, 0xb030005a61000132, 0x10005a41004fb030, 0x201003bb20000, 0x351000c30400413, 0x12001e3500006e43], fw [0x1d313002d22100, 0x1e3400016e020000, 0x331000e342002f30, 0x3000d35200473700, 0x16f020006500000, 0x13230018e20001ba, 0x510006f400016f50, 0x353000220200, 0x30731000c3240006, 0xe300002204000630, 0x1004fb02000c3210, 0x237020023101000, 0xa3300018f0100423, 0x700042350002bb32, 0xb331004f31200, 0x9332000a3430037, 0x2030008354001a32, 0x3001932300057320, 0x2e303000a342000, 0x6320001230200185, 0x4d3130024f52, 0x83650005b0300, 0x4b3130006e500007, 0x3320038202000836, 0x3002340100282210, 0x24f500005b61004, 0xb351001770200203, 0x21003bb210004332], fw [0x18e400016b0100, 0x932100153540008, 0x3430014332002631, 0x30006f4200083640, 0x307320013354000, 0x5b02001233200153, 0x6500113430014343, 0x10343000732100, 0x1610000153630021, 0x3030014341001670, 0x1001331500073420, 0x507200012343000, 0x6321000432100113, 0x400033430010354, 0x13313001234100, 0x6e5400382030035, 0x340000c301000f35, 0x400043420046b030, 0x103510003314000, 0x22030021313000e3, 0x30006e410006104, 0xd343000f36500, 0x2450000023120005, 0x303001e313000f36, 0x3001a303000e3400, 0x47340000d354003, 0xb1200013310017f, 0x10002341000c343], fw [0x65, 0x4000b3210006f41, 0x6f21003720200, 0xb3320006101000a, 0x30200187200024f1, 0x18e0100163210, 0x3b7320023e02000, 0x6e01000a3400024e, 0x5000203030020370]]
def PTl7 : List ℕ := [fw [0xf620000e2000, 0xf4000004050000, 0x7100000506000040, 0x6000050300005020, 0x1060000e32000, 0xf6100000000000e, 0x6400005040000b20, 0xe610000e6200, 0xf410000f600000, 0x73000005050000f5, 0x10000f3100001010, 0xf520000f53000, 0x31000003310000e, 0x650000f320000e51, 0x1050000e4200, 0xe520000e500000, 0x7200000f210000e2, 0x1000032100003320, 0x3300000f64000, 0x5000000f430000f, 0x1000004030000e40, 0xe54000040200, 0x4040000f300000, 0x1020000401000010, 0x30000f6500001040, 0x3200000b31000, 0xe100000e5300005, 0x10000e300000f50], fw [0x1000000b10, 0x731000040000, 0xe310000f630000, 0xe410000f200000b3, 0x20000f420000e600, 0xb300000b21000, 0x7320000e630000e, 0x4300007210000f54]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 72 (Sgen 72 8 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_12 : span (Z 3) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_72_12 : span (Z 3) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_84_12 : span (Z 3) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_96_7 : span (Z 3) 7 96 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_24 : span (Z 3) 24 48 = true := @span_join (Z 3) 12 48 12 h_3_48_12 h_3_60_12
theorem j_3_72_24 : span (Z 3) 24 72 = true := @span_join (Z 3) 12 72 12 h_3_72_12 h_3_84_12
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_48_48 : span (Z 3) 48 48 = true := @span_join (Z 3) 24 48 24 j_3_48_24 j_3_72_24
theorem j_3_0_96 : span (Z 3) 96 0 = true := @span_join (Z 3) 48 0 48 j_3_0_48 j_3_48_48
theorem j_3_0_103 : span (Z 3) 103 0 = true := @span_join (Z 3) 96 0 7 j_3_0_96 h_3_96_7
theorem z_3 : span (Z 3) 103 0 = true := j_3_0_103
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
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_408_12 : span (Z 4) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_420_12 : span (Z 4) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_432_12 : span (Z 4) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_444_12 : span (Z 4) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_456_12 : span (Z 4) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_468_12 : span (Z 4) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_480_12 : span (Z 4) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_492_12 : span (Z 4) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_504_12 : span (Z 4) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_516_12 : span (Z 4) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_528_12 : span (Z 4) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_540_12 : span (Z 4) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_552_12 : span (Z 4) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_564_12 : span (Z 4) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_576_12 : span (Z 4) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_588_12 : span (Z 4) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_600_12 : span (Z 4) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_612_12 : span (Z 4) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_624_12 : span (Z 4) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_636_12 : span (Z 4) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_648_12 : span (Z 4) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_660_12 : span (Z 4) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_672_12 : span (Z 4) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_684_12 : span (Z 4) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_696_12 : span (Z 4) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_708_12 : span (Z 4) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_720_12 : span (Z 4) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_732_12 : span (Z 4) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_744_12 : span (Z 4) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_756_12 : span (Z 4) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_768_12 : span (Z 4) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_780_12 : span (Z 4) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_792_12 : span (Z 4) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_804_12 : span (Z 4) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_816_12 : span (Z 4) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_828_12 : span (Z 4) 12 828 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_408_24 : span (Z 4) 24 408 = true := @span_join (Z 4) 12 408 12 h_4_408_12 h_4_420_12
theorem j_4_432_24 : span (Z 4) 24 432 = true := @span_join (Z 4) 12 432 12 h_4_432_12 h_4_444_12
theorem j_4_456_24 : span (Z 4) 24 456 = true := @span_join (Z 4) 12 456 12 h_4_456_12 h_4_468_12
theorem j_4_480_24 : span (Z 4) 24 480 = true := @span_join (Z 4) 12 480 12 h_4_480_12 h_4_492_12
theorem j_4_504_24 : span (Z 4) 24 504 = true := @span_join (Z 4) 12 504 12 h_4_504_12 h_4_516_12
theorem j_4_528_24 : span (Z 4) 24 528 = true := @span_join (Z 4) 12 528 12 h_4_528_12 h_4_540_12
theorem j_4_552_24 : span (Z 4) 24 552 = true := @span_join (Z 4) 12 552 12 h_4_552_12 h_4_564_12
theorem j_4_576_24 : span (Z 4) 24 576 = true := @span_join (Z 4) 12 576 12 h_4_576_12 h_4_588_12
theorem j_4_600_24 : span (Z 4) 24 600 = true := @span_join (Z 4) 12 600 12 h_4_600_12 h_4_612_12
theorem j_4_624_24 : span (Z 4) 24 624 = true := @span_join (Z 4) 12 624 12 h_4_624_12 h_4_636_12
theorem j_4_648_24 : span (Z 4) 24 648 = true := @span_join (Z 4) 12 648 12 h_4_648_12 h_4_660_12
theorem j_4_672_24 : span (Z 4) 24 672 = true := @span_join (Z 4) 12 672 12 h_4_672_12 h_4_684_12
theorem j_4_696_24 : span (Z 4) 24 696 = true := @span_join (Z 4) 12 696 12 h_4_696_12 h_4_708_12
theorem j_4_720_24 : span (Z 4) 24 720 = true := @span_join (Z 4) 12 720 12 h_4_720_12 h_4_732_12
theorem j_4_744_24 : span (Z 4) 24 744 = true := @span_join (Z 4) 12 744 12 h_4_744_12 h_4_756_12
theorem j_4_768_24 : span (Z 4) 24 768 = true := @span_join (Z 4) 12 768 12 h_4_768_12 h_4_780_12
theorem j_4_792_24 : span (Z 4) 24 792 = true := @span_join (Z 4) 12 792 12 h_4_792_12 h_4_804_12
theorem j_4_816_24 : span (Z 4) 24 816 = true := @span_join (Z 4) 12 816 12 h_4_816_12 h_4_828_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_48 : span (Z 4) 48 384 = true := @span_join (Z 4) 24 384 24 j_4_384_24 j_4_408_24
theorem j_4_432_48 : span (Z 4) 48 432 = true := @span_join (Z 4) 24 432 24 j_4_432_24 j_4_456_24
theorem j_4_480_48 : span (Z 4) 48 480 = true := @span_join (Z 4) 24 480 24 j_4_480_24 j_4_504_24
theorem j_4_528_48 : span (Z 4) 48 528 = true := @span_join (Z 4) 24 528 24 j_4_528_24 j_4_552_24
theorem j_4_576_48 : span (Z 4) 48 576 = true := @span_join (Z 4) 24 576 24 j_4_576_24 j_4_600_24
theorem j_4_624_48 : span (Z 4) 48 624 = true := @span_join (Z 4) 24 624 24 j_4_624_24 j_4_648_24
theorem j_4_672_48 : span (Z 4) 48 672 = true := @span_join (Z 4) 24 672 24 j_4_672_24 j_4_696_24
theorem j_4_720_48 : span (Z 4) 48 720 = true := @span_join (Z 4) 24 720 24 j_4_720_24 j_4_744_24
theorem j_4_768_48 : span (Z 4) 48 768 = true := @span_join (Z 4) 24 768 24 j_4_768_24 j_4_792_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_96 : span (Z 4) 96 384 = true := @span_join (Z 4) 48 384 48 j_4_384_48 j_4_432_48
theorem j_4_480_96 : span (Z 4) 96 480 = true := @span_join (Z 4) 48 480 48 j_4_480_48 j_4_528_48
theorem j_4_576_96 : span (Z 4) 96 576 = true := @span_join (Z 4) 48 576 48 j_4_576_48 j_4_624_48
theorem j_4_672_96 : span (Z 4) 96 672 = true := @span_join (Z 4) 48 672 48 j_4_672_48 j_4_720_48
theorem j_4_768_72 : span (Z 4) 72 768 = true := @span_join (Z 4) 48 768 24 j_4_768_48 j_4_816_24
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_384_192 : span (Z 4) 192 384 = true := @span_join (Z 4) 96 384 96 j_4_384_96 j_4_480_96
theorem j_4_576_192 : span (Z 4) 192 576 = true := @span_join (Z 4) 96 576 96 j_4_576_96 j_4_672_96
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_384_384 : span (Z 4) 384 384 = true := @span_join (Z 4) 192 384 192 j_4_384_192 j_4_576_192
theorem j_4_0_768 : span (Z 4) 768 0 = true := @span_join (Z 4) 384 0 384 j_4_0_384 j_4_384_384
theorem j_4_0_840 : span (Z 4) 840 0 = true := @span_join (Z 4) 768 0 72 j_4_0_768 j_4_768_72
theorem z_4 : span (Z 4) 840 0 = true := j_4_0_840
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
theorem h_5_1200_12 : span (Z 5) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1212_12 : span (Z 5) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1224_12 : span (Z 5) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1236_12 : span (Z 5) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1248_12 : span (Z 5) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1260_12 : span (Z 5) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1272_12 : span (Z 5) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1284_12 : span (Z 5) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1296_12 : span (Z 5) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1308_12 : span (Z 5) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1320_12 : span (Z 5) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1332_12 : span (Z 5) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1344_12 : span (Z 5) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1356_12 : span (Z 5) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1368_12 : span (Z 5) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1380_12 : span (Z 5) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1392_12 : span (Z 5) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1404_12 : span (Z 5) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1416_7 : span (Z 5) 7 1416 = true := by decide +kernel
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
theorem j_5_1200_24 : span (Z 5) 24 1200 = true := @span_join (Z 5) 12 1200 12 h_5_1200_12 h_5_1212_12
theorem j_5_1224_24 : span (Z 5) 24 1224 = true := @span_join (Z 5) 12 1224 12 h_5_1224_12 h_5_1236_12
theorem j_5_1248_24 : span (Z 5) 24 1248 = true := @span_join (Z 5) 12 1248 12 h_5_1248_12 h_5_1260_12
theorem j_5_1272_24 : span (Z 5) 24 1272 = true := @span_join (Z 5) 12 1272 12 h_5_1272_12 h_5_1284_12
theorem j_5_1296_24 : span (Z 5) 24 1296 = true := @span_join (Z 5) 12 1296 12 h_5_1296_12 h_5_1308_12
theorem j_5_1320_24 : span (Z 5) 24 1320 = true := @span_join (Z 5) 12 1320 12 h_5_1320_12 h_5_1332_12
theorem j_5_1344_24 : span (Z 5) 24 1344 = true := @span_join (Z 5) 12 1344 12 h_5_1344_12 h_5_1356_12
theorem j_5_1368_24 : span (Z 5) 24 1368 = true := @span_join (Z 5) 12 1368 12 h_5_1368_12 h_5_1380_12
theorem j_5_1392_24 : span (Z 5) 24 1392 = true := @span_join (Z 5) 12 1392 12 h_5_1392_12 h_5_1404_12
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
theorem j_5_1200_48 : span (Z 5) 48 1200 = true := @span_join (Z 5) 24 1200 24 j_5_1200_24 j_5_1224_24
theorem j_5_1248_48 : span (Z 5) 48 1248 = true := @span_join (Z 5) 24 1248 24 j_5_1248_24 j_5_1272_24
theorem j_5_1296_48 : span (Z 5) 48 1296 = true := @span_join (Z 5) 24 1296 24 j_5_1296_24 j_5_1320_24
theorem j_5_1344_48 : span (Z 5) 48 1344 = true := @span_join (Z 5) 24 1344 24 j_5_1344_24 j_5_1368_24
theorem j_5_1392_31 : span (Z 5) 31 1392 = true := @span_join (Z 5) 24 1392 7 j_5_1392_24 h_5_1416_7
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
theorem j_5_1152_96 : span (Z 5) 96 1152 = true := @span_join (Z 5) 48 1152 48 j_5_1152_48 j_5_1200_48
theorem j_5_1248_96 : span (Z 5) 96 1248 = true := @span_join (Z 5) 48 1248 48 j_5_1248_48 j_5_1296_48
theorem j_5_1344_79 : span (Z 5) 79 1344 = true := @span_join (Z 5) 48 1344 31 j_5_1344_48 j_5_1392_31
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_1152_192 : span (Z 5) 192 1152 = true := @span_join (Z 5) 96 1152 96 j_5_1152_96 j_5_1248_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_1152_271 : span (Z 5) 271 1152 = true := @span_join (Z 5) 192 1152 79 j_5_1152_192 j_5_1344_79
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_655 : span (Z 5) 655 768 = true := @span_join (Z 5) 384 768 271 j_5_768_384 j_5_1152_271
theorem j_5_0_1423 : span (Z 5) 1423 0 = true := @span_join (Z 5) 768 0 655 j_5_0_768 j_5_768_655
theorem z_5 : span (Z 5) 1423 0 = true := j_5_0_1423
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
theorem h_6_648_11 : span (Z 6) 11 648 = true := by decide +kernel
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
theorem j_6_624_35 : span (Z 6) 35 624 = true := @span_join (Z 6) 24 624 11 j_6_624_24 h_6_648_11
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_83 : span (Z 6) 83 576 = true := @span_join (Z 6) 48 576 35 j_6_576_48 j_6_624_35
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_275 : span (Z 6) 275 384 = true := @span_join (Z 6) 192 384 83 j_6_384_192 j_6_576_83
theorem j_6_0_659 : span (Z 6) 659 0 = true := @span_join (Z 6) 384 0 275 j_6_0_384 j_6_384_275
theorem z_6 : span (Z 6) 659 0 = true := j_6_0_659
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
theorem h_7_72_10 : span (Z 7) 10 72 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_34 : span (Z 7) 34 48 = true := @span_join (Z 7) 24 48 10 j_7_48_24 h_7_72_10
theorem j_7_0_82 : span (Z 7) 82 0 = true := @span_join (Z 7) 48 0 34 j_7_0_48 j_7_48_34
theorem z_7 : span (Z 7) 82 0 = true := j_7_0_82
set_option maxRecDepth 1000000 in
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 9 ≤ t := by
  refine prove_base 7 72 8 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (1 : ℕ).testBit i.val, fun i => (17 : ℕ).testBit i.val, by decide +kernel⟩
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
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 12]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_106922__k9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_106922__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841709092004843629656068194304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841709092004843629656068194304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_106922__k9.upper, PEqualNP.Outside.V_meta_106922__k9.lower⟩
