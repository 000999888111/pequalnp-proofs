import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_109351__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xfee8fea8eae8aaa8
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
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 3, 5, 7, 9, 11, 13, 15, 19, 21, 22, 23, 25, 27, 29, 30, 31, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2aaa, 0xaaaaaaaaaaaaaadd, 0x5f7bff5555555555, 0x55555556eafbdffa, 0xaaaaaaaaaaaaaaaa, 0xb757deffd5555555, 0x5555555555babef7, 0xfeaaaaaaaaaaaaaa, 0xaaadd5f7bff55555, 0x5555555555556eaf, 0xbdffaaaaaaaaaaaa, 0xaaaaab757deffd55, 0x555555555555555b, 0xabef7feaaaaaaaaa, 0xaaaaaaaadd5f7bff, 0x5555555555555555, 0x56eafbdffaaaaaaa, 0xaaaaaaaaaab757de, 0xffd5555555555555, 0x5555babef7feaaaa, 0xaaaaaaaaaaaaadd5, 0xf7bff55555555555, 0x5555556eafbdffaa, 0xaaaaaaaaaaaaaaab, 0x757deffd55555555, 0x555555555babef7f, 0xeaaaaaaaaaaaaaaa, 0xaadd5f7bff555555, 0x555555555556eafb, 0xdffaaaaaaaaaaaaa, 0xaaaab757deffd555, 0x55555555555555ba, 0xbef7feaaaaaaaaaa, 0xaaaaaaadd5f7bff5, 0x5555555555555555, 0x6eafbdffaaaaaaaa, 0xaaaaaaaaab757def, 0xfd55555555555555, 0x555babef7feaaaaa, 0xaaaaaaaaaaaadd5f, 0x7bff555555555555, 0x555556eafbdffaaa, 0xaaaaaaaaaaaaaab7, 0x57deff8000000000, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xfffffffffff80000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffe0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffe000000000, 0x0], fw [0x3333, 0x333333333333336e, 0x6badab9999999999, 0x9999999b735d6d5c, 0xcccccccccccccccc, 0xdb9aeb6ae6666666, 0x6666666666dcd75b, 0x5733333333333333, 0x3336e6badab99999, 0x999999999999b735, 0xd6d5cccccccccccc, 0xcccccdb9aeb6ae66, 0x666666666666666d, 0xcd75b57333333333, 0x333333336e6badab, 0x9999999999999999, 0x9b735d6d5ccccccc, 0xccccccccccdb9aeb, 0x6ae6666666666666, 0x6666dcd75b573333, 0x33333333333336e6, 0xbadab99999999999, 0x999999b735d6d5cc, 0xcccccccccccccccd, 0xb9aeb6ae66666666, 0x666666666dcd75b5, 0x7333333333333333, 0x336e6badab999999, 0x99999999999b735d, 0x6d5ccccccccccccc, 0xccccdb9aeb6ae666, 0x66666666666666dc, 0xd75b573333333333, 0x33333336e6badab9, 0x9999999999999999, 0xb735d6d5cccccccc, 0xcccccccccdb9aeb6, 0xae66666666666666, 0x666dcd75b5733333, 0x3333333333336e6b, 0xadab999999999999, 0x99999b735d6d5ccc, 0xccccccccccccccdb, 0x9aeb6a8000000000, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x1ff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x7fffffffffffffff, 0xfffffffffc000000, 0x0, 0x0, 0x0, 0x0, 0x7ffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffff800000, 0x0, 0x0, 0x1fff, 0xffffffffffffffff, 0xffffff0000000000, 0x7, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x1ffffffffffffff, 0xfffffffffff00000, 0x0, 0x7fffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x0], fw [0x3c3c, 0x3c3c3c3c3c3c3c77, 0x8dcecde1e1e1e1e1, 0xe1e1e1e3bc6e766f, 0xf0f0f0f0f0f0f0f, 0x1de373b378787878, 0x7878787878ef1b9d, 0x9bc3c3c3c3c3c3c3, 0xc3c778dcecde1e1e, 0x1e1e1e1e1e1e3bc6, 0xe766f0f0f0f0f0f0, 0xf0f0f1de373b3787, 0x878787878787878e, 0xf1b9d9bc3c3c3c3c, 0x3c3c3c3c778dcecd, 0xe1e1e1e1e1e1e1e1, 0xe3bc6e766f0f0f0f, 0xf0f0f0f0f1de373, 0xb378787878787878, 0x7878ef1b9d9bc3c3, 0xc3c3c3c3c3c3c778, 0xdcecde1e1e1e1e1e, 0x1e1e1e3bc6e766f0, 0xf0f0f0f0f0f0f0f1, 0xde373b3787878787, 0x878787878ef1b9d9, 0xbc3c3c3c3c3c3c3c, 0x3c778dcecde1e1e1, 0xe1e1e1e1e1e3bc6e, 0x766f0f0f0f0f0f0f, 0xf0f1de373b37878, 0x78787878787878ef, 0x1b9d9bc3c3c3c3c3, 0xc3c3c3c778dcecde, 0x1e1e1e1e1e1e1e1e, 0x3bc6e766f0f0f0f0, 0xf0f0f0f0f1de373b, 0x3787878787878787, 0x878ef1b9d9bc3c3c, 0x3c3c3c3c3c3c778d, 0xcecde1e1e1e1e1e1, 0xe1e1e3bc6e766f0f, 0xf0f0f0f0f0f0f1d, 0xe373b30000000000, 0x3, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000000, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff8, 0x0, 0x0, 0x0, 0x1ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff800000000000, 0x0, 0x0, 0x0, 0x0], fw [0x3fc0, 0x3fc03fc03fc03f87, 0xf1f0f1fe01fe01fe, 0x1fe01fc3f8f878f, 0xf00ff00ff00ff00f, 0xe1fc7c3c7f807f80, 0x7f807f807f0fe3e1, 0xe3fc03fc03fc03fc, 0x3f87f1f0f1fe01f, 0xe01fe01fe01fc3f8, 0xf878ff00ff00ff00, 0xff00fe1fc7c3c7f8, 0x7f807f807f807f0, 0xfe3e1e3fc03fc03f, 0xc03fc03f87f1f0f1, 0xfe01fe01fe01fe01, 0xfc3f8f878ff00ff0, 0xff00ff00fe1fc7c, 0x3c7f807f807f807f, 0x807f0fe3e1e3fc03, 0xfc03fc03fc03f87f, 0x1f0f1fe01fe01fe0, 0x1fe01fc3f8f878ff, 0xff00ff00ff00fe, 0x1fc7c3c7f807f807, 0xf807f807f0fe3e1e, 0x3fc03fc03fc03fc0, 0x3f87f1f0f1fe01fe, 0x1fe01fe01fc3f8f, 0x878ff00ff00ff00f, 0xf00fe1fc7c3c7f80, 0x7f807f807f807f0f, 0xe3e1e3fc03fc03fc, 0x3fc03f87f1f0f1f, 0xe01fe01fe01fe01f, 0xc3f8f878ff00ff00, 0xff00ff00fe1fc7c3, 0xc7f807f807f807f8, 0x7f0fe3e1e3fc03f, 0xc03fc03fc03f87f1, 0xf0f1fe01fe01fe01, 0xfe01fc3f8f878ff0, 0xff00ff00ff00fe1, 0xfc7c3c7fffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff, 0xc0003fffc0003ff8, 0x1ff01fffe0001ff, 0xfe0001ffc00ff80f, 0xfff0000ffff0000f, 0xfe007fc07fff8000, 0x7fff80007ff003fe, 0x3fffc0003fffc00, 0x3ff801ff01fffe0, 0x1fffe0001ffc00, 0xff80ffff0000ffff, 0xffe007fc07ff, 0xf80007fff80007ff, 0x3fe03fffc0003f, 0xffc0003ff801ff01, 0xfffe0001fffe0001, 0xffc00ff80ffff000, 0xffff0000ffe007f, 0xc07fff80007fff80, 0x7ff003fe03fffc, 0x3fffc0003ff80, 0x1ff01fffe0001fff, 0xe0001ffc00ff80ff, 0xff0000ffff0000ff, 0xe007fc07fff80007, 0xfff80007ff003fe0, 0x3fffc0003fffc000, 0x3ff801ff01fffe00, 0x1fffe0001ffc00f, 0xf80ffff0000ffff0, 0xffe007fc07fff, 0x80007fff80007ff0, 0x3fe03fffc0003ff, 0xfc0003ff801ff01f, 0xffe0001fffe0001f, 0xfc00ff80ffff0000, 0xffff0000ffe007fc, 0x7fff80007fff800, 0x7ff003fe03fffc0, 0x3fffc0003ff801, 0xff01fffe0001fffe, 0x1ffc00ff80fff, 0xf0000ffff0000ffe, 0x7fc07fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff, 0xffffc00000003fff, 0xfe0001fffffffe00, 0x1fffff0000f, 0xfffffff00000000f, 0xffff80007fffffff, 0x800000007ffffc00, 0x3fffffffc000000, 0x3ffffe0001fffff, 0xffe00000001fffff, 0xffffffff0000, 0xfffff80007ff, 0xfffff800000007ff, 0xffc0003fffffffc0, 0x3ffffe0001, 0xfffffffe00000001, 0xfffff0000fffffff, 0xf00000000fffff80, 0x7fffffff800000, 0x7ffffc0003ffff, 0xfffc00000003ffff, 0xe0001fffffffe000, 0x1fffff0000ff, 0xffffff00000000ff, 0xfff80007fffffff8, 0x7ffffc000, 0x3fffffffc0000000, 0x3ffffe0001ffffff, 0xfe00000001fffff0, 0xffffffff00000, 0xfffff80007fff, 0xffff800000007fff, 0xfc0003fffffffc00, 0x3ffffe0001f, 0xffffffe00000001f, 0xffff0000ffffffff, 0xfffff800, 0x7fffffff8000000, 0x7ffffc0003fffff, 0xffc00000003ffffe, 0x1fffffffe0000, 0x1fffff0000fff, 0xfffff00000000fff, 0xff80007fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff, 0xffffffffffffc000, 0x1ffffffffff, 0xfffffe000000000f, 0xfffffffffffffff0, 0x7fffffff, 0xffffffff80000000, 0x3ffffffffffffff, 0xfc000000001fffff, 0xffffffffffe00000, 0xffffffffffff, 0xffff0000000007ff, 0xfffffffffffff800, 0x3fffffffff, 0xffffffc000000001, 0xfffffffffffffffe, 0xfffffff, 0xfffffffff0000000, 0x7fffffffffffff, 0xff8000000003ffff, 0xfffffffffffc0000, 0x1fffffffffff, 0xffffe000000000ff, 0xffffffffffffff00, 0x7ffffffff, 0xfffffff800000000, 0x3fffffffffffffff, 0xc000000001ffffff, 0xfffffffffe000000, 0xfffffffffffff, 0xfff0000000007fff, 0xffffffffffff8000, 0x3ffffffffff, 0xfffffc000000001f, 0xffffffffffffffe0, 0xffffffff, 0xffffffff00000000, 0x7ffffffffffffff, 0xf8000000003fffff, 0xffffffffffc00000, 0x1ffffffffffff, 0xfffe000000000fff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 3 => 21
  | 4 => 230
  | 5 => 1109
  | 6 => 2738
  | 7 => 1578
  | 8 => 75
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe9ca22c3, 0xe67aec4be65ee8ce, 0xe45f92c1d5a87141, 0xcdcc5374cd0c0ad6, 0xbcc4c3db9f8c6dd2, 0x9b83928f82cbead3, 0x7a3096015813342e, 0x572df92a464f8e9e, 0x3620e01b28b22af3, 0x1332f09f0cac3e4f, 0x790c16902b9d7f8]]
def HTl4 : List ℕ := [fw [0x4209e20c4147e674, 0x3fac43403b0d153d, 0x39bddc3e398d50f4, 0x39214ca138c6c106, 0x37f5a0853618ed24, 0x3607009d35ca307c, 0x3377552833487325, 0x32ff593b32b2e88e, 0x2fe605952f701a75, 0x2ec8b2c42da4df6d, 0x2ba951152b9ac959, 0x2b54482c2a6d72f6, 0x2977be1b28efad07, 0x2894ede325276d94, 0x220e2aa21edea067, 0x1e0dff811dc88c50, 0x1dc00cef1d203340, 0x1cfbe1b51cbf5bb8, 0x1cb404741a182e7a, 0x19306a2718b55a5a, 0x188706b616476bec, 0x15bceeac1527e886, 0x1171b742114a47ec, 0x10928e901076e94a, 0xfbe2e7d0e9de6a5, 0xde8c0840bbc5608, 0xb997c1c0b3d01fb, 0xa7b8adf094290ac, 0x6d5fca5066fa2ed, 0x50bc92e043119a7, 0x33124c002027840, 0x8be79800628157], fw [0x833ad187833997a8, 0x829a62fd82194fd0, 0x81d8d0c2804ee4d5, 0x8001676a7f20a258, 0x7f0072e37c937131, 0x77011cd576c5e129, 0x7648e714760a280f, 0x7570ea2f73843427, 0x733a70e07263c8f3, 0x7233fe01707b6ff1, 0x6f716a906f704086, 0x6de3bc156d840c54, 0x6d78864d6cf45917, 0x6b27763569964e71, 0x693f7d3868d6def4, 0x680280646801acb5, 0x66cc366766a0556a, 0x66491d4765c7c9d3, 0x647b9f2663eafcf8, 0x63334b3c6302a394, 0x622fbae761863105, 0x5fb847765f672b92, 0x5f3599c45e7e18d6, 0x5dd47b195d8379b7, 0x59d13399588e75b7, 0x584f8f0557d6b880, 0x577a0385551f1bf0, 0x53bbcc9e533c2e2c, 0x501b0c974f374548, 0x4f183a1f4b9b4117, 0x4b6de9c44750ffd0, 0x43de102443ba7827], fw [0xcc2bd05bcc10eb80, 0xcbb181dccaf56cb0, 0xc9a6bf56c8a2e6b5, 0xc8189bbcc71cd5e9, 0xc4aafd9ec3af3f43, 0xc29d83f4c27583f6, 0xbfa775cdb9bc21d0, 0xb8eaa113b8b190ca, 0xb7d8defcb6595808, 0xb48f6145b3f7256b, 0xb287aa7baff358eb, 0xaf495be3af0a7531, 0xae92c172ac422a31, 0xa98680e1a7ea7a9f, 0xa75432cfa6d5f2c3, 0xa59b0624a50b9d86, 0xa1204898a0b5e204, 0xa08438069f4f25cd, 0x9df540b89ca6855b, 0x9c5aa2369b81a78e, 0x9b7761b199e64b75, 0x9840ecd897149cd4, 0x96ff924b953b9a2f, 0x93f5899c9254cc98, 0x91bc73e191905ffe, 0x9143f57b8fb5bb90, 0x8ef86aa38d9397a5, 0x8d086f548cbe6566, 0x8b0a716a8a001311, 0x893857d78921154d, 0x88a351b187164858, 0x84c3036383f25275], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe1873fcfc55ec50, 0xf8ec0f07f61ae541, 0xf575a820f55b75c4, 0xf3ca4e00f3616b87, 0xf10035f6f046b515, 0xef3f32a7ed2329f3, 0xecc756f5ebba3094, 0xea71d399e6ff9d52, 0xe54e5232e480b312, 0xe4212d41e3a1fe53, 0xe30b7e65e2cde3d0, 0xe2717d54df3b0489, 0xdea2df60ddcdad21, 0xdd611f1cdd144262, 0xdb06a981da479f92, 0xd977d8d1d940c9b3, 0xd5019a30d44a1942, 0xd448e5c6d0fee2e2, 0xcda2b8ecccad5f68]]
def HTl5 : List ℕ := [fw [0xf160c190de11134, 0xd8318e60d55e0c9, 0xd2d0fcc0d19b1cb, 0xd042c170ce505cb, 0xc681cff0c1f1e72, 0xbfd69810bf42714, 0xbcc8b9f0b9b7c0c, 0xb7c5dab0b42a733, 0xb0265eb0af83ecc, 0xabe167b0a5aaecf, 0xa0b59cc09e3ae4f, 0x97bf45e0925a793, 0x918284d09094edd, 0x8b9cd2308727c8a, 0x8655745083d1384, 0x7fd96d607f5c805, 0x7b3b44b07ac0648, 0x722179d0702a2d7, 0x6f4130406e330eb, 0x6d6a0bb06cc29e3, 0x614841705f22ff3, 0x5bd5aed05387efc, 0x50630a504eec510, 0x4e7cc16047b72d8, 0x422103d03e93542, 0x3a384a70380d869, 0x35b71b4034a6e83, 0x1ea9a0501d2f781, 0x1cfd012010f76f9, 0x106fb260105e5e8, 0xdea11e00de3240, 0xc69dc00042104], fw [0x1e33567c1dffeea8, 0x1dfb4e851d3c5318, 0x1d28b4f21cf5cd49, 0x1cc3fe3e1c2bb714, 0x1c0c28331b4f82b5, 0x1b234f091aa2d5fa, 0x1a6c20431a24ed36, 0x19ddf16719cfe44d, 0x198d91b719657db9, 0x1961423018de2af6, 0x18cc5842188706b6, 0x1840a0dc18391a1a, 0x17f35a3c17c6da3e, 0x1797235e1783df3d, 0x171feeea171ee045, 0x1717d4dd16ce54fc, 0x16cb270316ae94e9, 0x16725cb915607b70, 0x153d2d38151426c9, 0x150a3deb14dcbf2d, 0x14a3ab1b140eda30, 0x13d9075913a0109e, 0x137c634412cae314, 0x12a92bfc127470c0, 0x1273152e1269faa0, 0x121c701f11de58b4, 0x115aef411147c8e5, 0x11384fb710d15eea, 0x10c35ccd106fce2a, 0x10486b4d101a7534, 0xfc438890fc12458, 0xfa52c010f193763], fw [0x2f3a22102f00151c, 0x2e2ae2dd2dca1c49, 0x2dbf79462db4443e, 0x2d220ff62ca3b991, 0x2bea835c2bdfe392, 0x2ba951152b62522c, 0x2b3325f52b1a0c1e, 0x2aaf5b572aa4d54e, 0x2a4239492a072022, 0x293c3e9f29117e82, 0x2901fb6628debd62, 0x28b7d7002872906f, 0x27edffb727425d27, 0x272212df26d77d40, 0x25e9b65f25e17d9e, 0x255ecfec2559830f, 0x251f87fc24e39d87, 0x24dc88fa24c5a3f4, 0x24afc7e724a74efe, 0x248a91d324072eff, 0x24048c1523739779, 0x23497ab523459760, 0x22bce8a522b01e7e, 0x22a7a24022686838, 0x2243167a22000aa8, 0x21f2f14921bede24, 0x21ab5c14218b9ba2, 0x214c2e5120c79fe7, 0x2032a2aa1ffa69c1, 0x1fbb38221f74a594, 0x1f4e192b1f3a5d65, 0x1efc23a21eeef646], fw [0x3dbcad733db0c8b4, 0x3d7a6f853ced938c, 0x3c827ed33c6c25c1, 0x3c39e6893c278576, 0x3bec18cf3bb80d73, 0x3ba924503b99102f, 0x3b6980313a70bf46, 0x3a303a8d3a01cee7, 0x39c6f69c39c50577, 0x39ad6a4f3994baac, 0x39586e68394ed018, 0x394926253931f076, 0x38fcaa1d37ba4b1f, 0x378b98273777f548, 0x3746685d365046dd, 0x36199bea35959a80, 0x358b61063551a228, 0x35246e9e349cda04, 0x349b32643480f13a, 0x345b2ec33436094e, 0x342c0d5033fe3103, 0x33c8366d33bccd84, 0x339f5bd533706496, 0x333304ad32c88851, 0x32bd271f32abd2cf, 0x32a7ee95320e6fa1, 0x31fbf67831c36475, 0x319054a23185f2a6, 0x3110362830d4f42a, 0x3030efc72fc38295, 0x2fa2dba92f7caa05, 0x2f7acf2c2f6c3f59], fw [0x4a628c3a4a370a79, 0x4a23b1c14a0c3dec, 0x4a0b039749ef79bc, 0x49e17aa049e12470, 0x49d2d67449cfa48c, 0x49cf508849b85373, 0x491429cd4900d285, 0x48c822ba48a188e0, 0x487064724849f55a, 0x480bb40e47bd9e81, 0x46d6c94146781afd, 0x465254a1462a10e0, 0x45e7c03c45a5a266, 0x45728ff2453e42be, 0x4506577844ad3f72, 0x4493d48a44724663, 0x43de102443282c7b, 0x42e44c9842cb8df6, 0x4276f85842732c9c, 0x4259722f424810a2, 0x41d29440418026b9, 0x415af76e414dc4f1, 0x414a6c5a41448497, 0x40e716474080b9ee, 0x4075046b3fd79761, 0x3fc38f7f3f94e409, 0x3f4353583ef3f882, 0x3eeee8453edf6f17, 0x3ed5b2db3ecb2f9c, 0x3e51a2f03e36af6a, 0x3e22366a3e16ed8a, 0x3e06c06f3dfffcc8], fw [0x57065fd7567e1c85, 0x567d48d655fe0ccb, 0x55fd512755b3d79a, 0x5549a3f15532eb04, 0x5529293c551bf18b, 0x54e76dba54bb5258, 0x548c4fe6542ea80a, 0x53ed7a16535998a3, 0x5305ef4c52f73b47, 0x5292309652846664, 0x5256e7475254967f, 0x520855b451aee75d, 0x5189aad751889a24, 0x50fa029650ecb6c0, 0x502a66fe5029dc9f, 0x4fefdea64fcb5610, 0x4fa72a084f9c9877, 0x4f8df74a4f65fd84, 0x4f32bb024efe58d5, 0x4ef623d14ef34db1, 0x4eefadff4ee892aa, 0x4e27fed84df1a5a9, 0x4de2c7b34dc1be14, 0x4db135e54d866dac, 0x4d60d9034d1e9d01, 0x4d0e05774d06517d, 0x4cf9b4f74c634ef3, 0x4c2ff7af4c1fe7c9, 0x4bebf2554bccb8f8, 0x4ba70e084b701642, 0x4b61a8924b462049, 0x4ae7f56a4a659469], fw [0x6507f16964faab28, 0x64ed87bd64d5ff83, 0x649e38c96485c430, 0x6464b03a644e3a38, 0x63823ddd6323032b, 0x6321d2e5630c8558, 0x627f8bd861f42c5b, 0x61dd28ae61aaddb6, 0x61735f52611b4c61, 0x6102082360c7adc2, 0x60b06ef160a19d22, 0x604dc5eb602b61d0, 0x5ffe73d95fe1e646, 0x5fa315d85f5fc8ce, 0x5f2a749b5f286c20, 0x5f1f472d5e84ce0d, 0x5e534ad25e36cbc0, 0x5e06edd65e0254ff, 0x5ddcfdc95d9e1717, 0x5d0da1175d02e153, 0x5cd0c8f65ca7347c, 0x5c5f58365c552f23, 0x5bffa8755bb4f4a8, 0x5b885e3e5b6698a6, 0x5b49307a5b377cf0, 0x5b126ee55ae2caa5, 0x5ac327a05a9ae7e5, 0x5a6ed7c55a39a039, 0x5a385ef05a338c9b, 0x59020348584bf4ae, 0x580ef65857738fa7, 0x57527b15570f29c1], fw [0x73f19e3973eb84d2, 0x73ad3212737e75b6, 0x736afea0733e9f84, 0x72edc250726b6059, 0x71fd248b71d23c61, 0x71a85a8471988371, 0x716bd45671663f66, 0x70bcec5370aa247b, 0x708a1f3570618884, 0x702b88ed70272483, 0x7000918f6f9d0db8, 0x6f5371466f0a9640, 0x6eda33ba6eca80f6, 0x6e8c09396e7e3f07, 0x6d7d68f76d73446d, 0x6cb9feff6c724efc, 0x6c1d34ba6b63ccd3, 0x6b57e8146b218ee5, 0x6af831786ae11f21, 0x6ad19e846ab19a3f, 0x6a299e3369964e71, 0x6993382f695f2cd3, 0x68702d39684fc3b6, 0x6817dea667d4c9ef, 0x677e42f967435bf1, 0x673cb64066ff8dc8, 0x66f6851466f5ef78, 0x66db0e46668222e5, 0x6634d9c86612daf2, 0x660077a865b47af5, 0x65b22c16657cb8f6, 0x65646a73652d575a], fw [0x80a878f78088d384, 0x804ee4d580381002, 0x7ffbb5df7ff0f809, 0x7fcaa76a7fc9791a, 0x7fc016df7faf7514, 0x7f47f4ca7f2fb984, 0x7ef5752b7ee7cd09, 0x7e3157b17e0731ea, 0x7df6ffcd7dd1865e, 0x7dca79487d8c0a1a, 0x7d8a17f47d7406c4, 0x7d48be927d3516aa, 0x7ca578357c9f4114, 0x7c8fb20a7c19ca88, 0x7be0c0707bd344b9, 0x7b840b757b6f679c, 0x7b68dd747b4412cc, 0x7abf72417a47930e, 0x7a00c679798fed42, 0x79860d8b794997b3, 0x790d4abe78fdfca6, 0x78c12c8878ad68c1, 0x788199d077f09cee, 0x77cad12177b3ec64, 0x77acf296775f72d3, 0x7736889b771eedd2, 0x7676b3be766156ad, 0x7629623a75fc57b5, 0x75ea7b8875b2d36e, 0x75b077cf74998b2e, 0x7482645174641eaa, 0x74599b6b7434706f], fw [0x92896d8892778ccd, 0x91d6ec7e91d3b083, 0x919f204b9176b7b0, 0x913c519491051f3a, 0x90d79c4990c8f245, 0x906dcc1290071712, 0x8ffcc5078f317e25, 0x8e48a9eb8dd28130, 0x8dd00bb08cc6668d, 0x8c4f08438c0c8854, 0x8bfa6a328bb48345, 0x8ba7e4488ad63e57, 0x8aaa00b38a49be27, 0x89748be88962f8a9, 0x892f7d9e8861e796, 0x883f53758813997a, 0x878a435b875007df, 0x871b79c986e90686, 0x86cb772785ee7e59, 0x859038f5855898cc, 0x8551524384d6586c, 0x84c72dcf8462baf6, 0x83c114f783afa945, 0x8395de5f82e52385, 0x8294a08e829453af, 0x826271b88237daa5, 0x81f2461c81b40206, 0x81ae5398819c6514, 0x81949976818d81a7, 0x815c7a5f8145dfa8, 0x812b26a98100b803, 0x80d149f480d068b9], fw [0x9e9d6c4d9e831291, 0x9e5143db9e2ac482, 0x9e08a7e49dd090b6, 0x9dcc5fb59dbce687, 0x9da125279d82894d, 0x9cfba0619cfa90a6, 0x9cf464fa9cd1c7c0, 0x9cb7a7ca9c5a268d, 0x9c2bb9699c255e67, 0x9bb6cbd99af78c4f, 0x9ae61aeb9abdc652, 0x9aa734399a8b1383, 0x9a611e5f9a52e66b, 0x99e312a7990d1846, 0x98da4d8798d9d11f, 0x989f50d8988b1008, 0x9830a57197c6544b, 0x978e3c17976f0293, 0x974c7c04973ba01a, 0x96ef00a496d4f2cc, 0x96c4e3e0968b69e6, 0x96008b2e95cfcef0, 0x959e576b959cbf1d, 0x958de5ad94f7135a, 0x94e3d5a094b8e06a, 0x949da474947a5ed5, 0x946bd6319444a62f, 0x93e5798d93ae319d, 0x93ac5b40938739a7, 0x93594b7693507986, 0x9336a14d930bd6b2, 0x92bdc3ce92ad274e], fw [0xae4f9857ae4374f4, 0xae103272add0c521, 0xad7d3812ad28d37a, 0xacac15e2ac3e5073, 0xab070152aae98e36, 0xaab7ed4ca9c7f51a, 0xa9c4ed0fa95183ab, 0xa8ed7de9a8b03c57, 0xa81afff9a8009351, 0xa7eeb26ea7d41985, 0xa7799a2ea76ff32b, 0xa72d2ceba7276cca, 0xa71ac500a70bf8a0, 0xa6fa5ea5a6f0b713, 0xa6ebcdc1a6b48815, 0xa6b305d6a69ce591, 0xa6547b1da622adcc, 0xa5d42a43a55e3f23, 0xa538e136a50b9d86, 0xa4ff8b94a499020f, 0xa487601ba47dfa3f, 0xa458ecc5a4239164, 0xa41bba2ea3a485ba, 0xa241a5c3a20129a9, 0xa200bacba1fe39e0, 0xa1c1c408a192a432, 0xa1458574a1121e00, 0xa109c4c7a0bda88d, 0xa09d7921a05d9e29, 0xa02c204da0127fb9, 0xa00d10e39f971a27, 0x9f811a5c9ea106ef], fw [0xbe775f44bdefe905, 0xbd87a717bcf486c1, 0xbccdc11ebc4af4c8, 0xbc0140d5bbebcd9d, 0xbbb96cefbb84abec, 0xbb74fa95bb6c33b7, 0xbb35bbeebb0079f2, 0xba8c3e70ba441016, 0xba2d1dfdb9f38428, 0xb9c04215b9bc21d0, 0xb95ba2a5b90f2cc0, 0xb8550a04b80f3db5, 0xb7f0dd87b7edc3d5, 0xb7edaf8eb7d6328d, 0xb791fb24b7426dd5, 0xb7296c1eb6b04e4b, 0xb65ed488b59a67ee, 0xb5699e86b53162bb, 0xb4c29929b49eebcf, 0xb3e6efbcb3bfc380, 0xb3a6a9afb3959db9, 0xb2ffb82cb2bebc83, 0xb27d77ccb23632e8, 0xb1e366bcb1bcbb98, 0xb13cfdbfb0f12017, 0xb0b1307ab0893f3c, 0xb03bbfeeafca2e30, 0xafb8eecdafb54fb4, 0xafb26d26afac00ec, 0xaf8f331daf41d9a7, 0xaf248d7baf0f714f, 0xaf0399bfaea1faa6], fw [0xce168e8ccdb50964, 0xcd962abecd2839bc, 0xcd265420cc5c2e31, 0xcbd1e3e2cbb6be1c, 0xcb52fd99cb29a8ad, 0xcb0d409eca8a92ec, 0xca414443ca355f84, 0xca0145edc9ff0655, 0xc9db58dac9d311fe, 0xc9be9691c915a576, 0xc90715a3c8c71202, 0xc870af9fc83dc842, 0xc83ca443c803fe75, 0xc7fa05cbc6f55616, 0xc6816ce7c5dd0538, 0xc5d366e8c5cdbcf5, 0xc5406440c53da107, 0xc5262cc1c46c0340, 0xc3fad7bcc3f37075, 0xc3caff2dc335f2a7, 0xc32bb1a8c229e22f, 0xc1f89c04c1eb582c, 0xc15c0e72c1537aa0, 0xc13fba3ec101d6d7, 0xc0d61643c09a062c, 0xc04bc6d1c01eac2d, 0xbfab60dabf9b50f4, 0xbf482223bf227733, 0xbf1dd710bf10c5c6, 0xbefd54bfbedc0311, 0xbe930671be88c957, 0xbe808d48be7b4240], fw [0xdd613087dd5c54a5, 0xdd511f67dccbacdb, 0xdcaefdcedc70a20f, 0xdc4fece0dc128e1a, 0xdbe2e6ecdbb5ee81, 0xdb82efa5db6d297a, 0xdacff2dadabec51c, 0xda567771da4654e4, 0xda393c03da35ccb5, 0xda1a0df9d9d921a6, 0xd9683ef7d93589cf, 0xd90114d7d8ae20b2, 0xd7f4ad12d7927661, 0xd7737e0fd76d2833, 0xd75426a5d684bf3a, 0xd671f1d8d665bb40, 0xd653e758d63cea43, 0xd54cb98ad520b98e, 0xd4c1e460d4904ade, 0xd45543a5d448e5c6, 0xd42bd81cd3bb0f75, 0xd3b29d7cd35fdbc1, 0xd356a5ddd2aea7b0, 0xd2a5ddc6d29cc962, 0xd28aa982d2003738, 0xd1a5aa0ed1825701, 0xd10167b8d0d053c9, 0xd0890a42d02296fe, 0xcfd0984ecfbf5847, 0xcf728afacf4ec91b, 0xcf3a5707cf049bf3, 0xceeca4d4cec499a5], fw [0xedc8558bed7c2fa4, 0xed52803aed2ac58e, 0xed2329f3ecef4183, 0xecaff8a0eca32fd8, 0xec3c95b3ebbc1227, 0xeba3ddfdeb8514c5, 0xeb2ec677eb005f95, 0xeac5896eea0830ce, 0xe9a0b71ee992ecfd, 0xe9877823e977c0e0, 0xe80cf50ee7f2ab58, 0xe7bc13c0e79aa388, 0xe76d0764e6a78be4, 0xe60e72a7e5bc66eb, 0xe5b65d15e55f8f3e, 0xe523c3afe4f7bf0b, 0xe4e73d81e4ddb46f, 0xe496fb3fe3d711e5, 0xe3d1e0c3e38af6a7, 0xe37bfabae31876e3, 0xe292091ce285ff6b, 0xe2704d7ce245ea21, 0xe171cb1fe13b7056, 0xe1155215e1004066, 0xe07210e6e065dbe3, 0xe0343f94e0320c5a, 0xdfedb827dfde2f73, 0xdfc8cc00df7bd217, 0xdf3de666df16c766, 0xdef6b40cded92d4f, 0xde9d8e4fde8cec84, 0xde4d07afdddc9c7e], fw [0xfbba71c0fb5c28c4, 0xfb457726fb10a009, 0xfb02d5d7fae54661, 0xfacb710afa53f5fc, 0xfa46e052f9eef704, 0xf9e89c35f971a948, 0xf961edbaf93e95cf, 0xf8bc3a34f84d39ea, 0xf83ebf03f831b24c, 0xf7c6f570f7bedbed, 0xf77cc848f765b5f1, 0xf73c7e22f61ae541, 0xf5ef8c18f5dddae3, 0xf59e8075f52f6b31, 0xf508a8a4f4f4c409, 0xf4c148d3f4a6c261, 0xf460fa66f4217240, 0xf40f122af4043caf, 0xf3f70fb8f3ca4e00, 0xf37b1be4f34c8e07, 0xf2ab22aff271b205, 0xf2633634f236c2e6, 0xf225490ff1acc0dc, 0xf1829b15f166e4f8, 0xf0d2d108f09d83ed, 0xf046b515efb51c8a, 0xefa669b5ef911c28, 0xef4eade4ef1af504, 0xef18e32aef0c8803, 0xef0783b4eedf9d49, 0xeedc0e52eeba48f6, 0xee41258cede17ec1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffef9570, 0xffee37bfffed0a81, 0xffc5e408ffab76ca, 0xffa75698ff75d35d, 0xff297661feeff729, 0xfebb797dfe3253b6, 0xfe3029a2fe11c2b3, 0xfdf365c8fd77b7ae, 0xfd4ae222fce61f54, 0xfcd38fa4fcabbb53, 0xfbd80816fbcd0196]]
def HTl6 : List ℕ := [fw [0x6699cd80647ec78, 0x642765f061d1651, 0x6186ce30612bf7f, 0x5ff7b5e05f2f472, 0x5b6178c059a7c66, 0x59046ac057bd314, 0x549f11d0546c324, 0x5407d560524abe2, 0x51f5a0a04ea1b31, 0x4c57309047c18db, 0x46ff81f045fe592, 0x3e8376803b8c959, 0x3a1adf5039fcf60, 0x38fc2ea035e08be, 0x320cf5b0307920b, 0x2e3354402c3fbc0, 0x296f4790292edc8, 0x28a765102731f9e, 0x2552f510254a37a, 0x23b2d2502362ff7, 0x21738e901f7ff65, 0x1ecacaa01e1616a, 0x1dcceed01c85047, 0x1a4eb920162b35d, 0x13f4dd5013506de, 0x124c81d010ef9bf, 0xeeb14f00df1663, 0xd0885300c80efb, 0xb905c300aa7d52, 0x6b895b0059f4d5, 0x5970b50036867c, 0x1c960f000e118a], fw [0xc48fc750c16fd03, 0xbf427140beb1cf4, 0xbe5ae2a0bb7ef39, 0xbb5114e0b71696a, 0xb620a100b282444, 0xaf8052a0ad6ace6, 0xad6759a0ad4eeb9, 0xabe167b0ab543da, 0xaa753350a960db5, 0xa8d0f480a83b581, 0xa7f4c330a4bf8e5, 0xa1be6c309d045b8, 0x9cb1ed609bb78db, 0x99eeb2a099d95e4, 0x994db580956feaf, 0x956e0a90941cbb6, 0x94158f609378bf2, 0x93175af092589e3, 0x91e721b0916f01f, 0x90c0e320907364e, 0x8e7bc64089c62c4, 0x8996aba087ff555, 0x87146ca08598d88, 0x856173307bd766d, 0x7b58a460794fe9c, 0x780b2960765fd2c, 0x76489dc075b33ab, 0x7575b2d0747f463, 0x7356ca6070ee147, 0x6f1445306bce6ba, 0x6bc3cfd06b4b63b, 0x696870c0688fc2e], fw [0x127a2026126eb072, 0x12240b481222f39a, 0x1218a2e312180e5e, 0x120b660111f4eef9, 0x11d90edc11c919de, 0x11c2128211c13381, 0x11bf3985118f01d7, 0x118c1def116e5512, 0x114d7900113aa8cd, 0x1127fbc21120ae24, 0x11112b9210ee5481, 0x10e4045910d6b1d6, 0x10cb63af10ba0095, 0x10ac6b5210616018, 0x105f4c231055b635, 0x10398fe11026f835, 0x100737c310004f92, 0xff8dab40ff886b0, 0xfce7f050fc7ca72, 0xfb991a40fb86ecc, 0xfb3621f0fade5f2, 0xf788a910f3b34c3, 0xf365f750ee1e997, 0xeda0a130e9da4c6, 0xe9ce60b0e9ac8f4, 0xe77d46f0e6a9889, 0xe45c4330e30469d, 0xde6d4a90db3ecab, 0xdb15b840d918018, 0xd55e0c90cbe6541, 0xc8878670c7b8ac9, 0xc7b72080c798e99], fw [0x16f7e97a16f1d405, 0x16ee2c9016abcd40, 0x168eb62516868858, 0x1685e99916699bd8, 0x165fc27216538ebb, 0x1640cadb160d967a, 0x160b6f7a1608e423, 0x16028f2c1601e429, 0x15ea41a515e71a36, 0x15c5ce9f15b2977b, 0x15b1c25615a0c627, 0x159daf00159c3440, 0x1570eced15531961, 0x1546b20e153d2d38, 0x1538c97f15350e7e, 0x1519541a14fe742e, 0x14f5919a14dcd8fd, 0x14cededb14b9f75c, 0x14a67cd814655280, 0x1458054514513500, 0x144a0a38141adbd1, 0x1410dca213da6c0d, 0x13d6156c13d3a3c1, 0x13b071aa139cb596, 0x139b4519139b241d, 0x13982847137493ed, 0x135f39a81331daaf, 0x132b64081329ac22, 0x1322eb1f12f825d9, 0x12dc5dd712cfad07, 0x12c41662128c851b, 0x128a4a9e1282cb20], fw [0x1c3b15671c27b6a6, 0x1bde38691bc6d534, 0x1bb8a5691b963429, 0x1b86d03d1b6fbde6, 0x1b61d63c1b5af3ca, 0x1b52afc71b5174dc, 0x1b482dcb1b3961c1, 0x1b30d7341b2705e9, 0x1b234f091b123c0e, 0x1b10a3e21afa7b0f, 0x1af6f7c61adcfdb8, 0x1ac251fa1aa0f9a1, 0x1a9d0a681a6cce1e, 0x1a6bf6ad1a2bce3b, 0x1a24ed3619f6f3d3, 0x19c7c51a19bdb55b, 0x19bc373d198f5668, 0x196689ff1959b3fc, 0x193af52f192af778, 0x192a43081920716f, 0x18fecbfe18fe54fe, 0x18e2baf818e12f51, 0x18d175f418c3165f, 0x18a9b64d1886cb26, 0x1883d71b1882bc43, 0x1833c76118286ce8, 0x17f811ae17f0a1af, 0x17cb550517c6da3e, 0x17c006b817b7dac0, 0x178523d9175a5983, 0x173af45b17322a48, 0x17151e6d17044884], fw [0x21ec00b721e2f0c7, 0x21816436217f490f, 0x2177194f21736480, 0x2151e25721442472, 0x213ba50d2138c340, 0x20f0274920ebfe72, 0x20e7b50420d52716, 0x20c41e0d20b5c348, 0x207f672320779299, 0x206fbcd4206e4d39, 0x2060fa9a202feadd, 0x201def58201c6fad, 0x200bf0c32006a54e, 0x1ffd17531fe2100b, 0x1fe19d871fc7f88a, 0x1fbc1c451fb311c2, 0x1facb4aa1f9629a2, 0x1f688f061f664500, 0x1f5597e41f52dddc, 0x1f3ee6621f1aa7fe, 0x1f16bc041f0cddcc, 0x1f04134e1eff35aa, 0x1ef92d181ee9907b, 0x1eb93ac71e7117b4, 0x1e6a8d8c1df84626, 0x1db5be311d9cc5cf, 0x1d9007ca1d7bb13d, 0x1d489dc41d3dfac6, 0x1d2d62bb1d1ce6e8, 0x1d11b5781d11b4c5, 0x1cc3fe3e1cb1faa5, 0x1ca67efe1c45b86a], fw [0x2705ec4926f7a2fb, 0x26f0e3ea26f0bdfd, 0x26ecb19c26cad34a, 0x26c12ce426af34fc, 0x26ab5e2f2697024c, 0x2686e7eb2672047e, 0x266ac02126533fd5, 0x2607344825f53089, 0x25f3916925ee520b, 0x25c2047e25a091d9, 0x2588fef6254f8eda, 0x2527a2e925220ab5, 0x25197ee925110316, 0x24e8a90e24e83a30, 0x24daa6f124d9b9a8, 0x247a2397245cc166, 0x244d246324322dc2, 0x242b8b272417e11e, 0x24127b3d23ff4029, 0x23fc5fec23f99d65, 0x23b6bff323b2b80e, 0x23addd3623ab4d34, 0x23a686b823883892, 0x23651abe234902c5, 0x2318762523044f99, 0x22f9ff1e22e6f451, 0x22b7fd1222b1a56f, 0x229b416c2295a5c9, 0x22711d522241a400, 0x223585f12220c54f, 0x221af7f621fd0496, 0x21f8000721f17ab0], fw [0x2cab590d2ca7ee07, 0x2c9289ab2c7b98e9, 0x2c73fe4e2c642ed9, 0x2c56d8a52c30f5ae, 0x2c2c64d52c2920a1, 0x2c1a74552c126282, 0x2bf60ba62bdf18ba, 0x2bde28072bdab7cf, 0x2b8da09b2b817f05, 0x2b7aad1e2b3a89b9, 0x2b3127912afe1af4, 0x2af402e52ad631d3, 0x2acccfcf2ab582aa, 0x2a8de6622a67b4f0, 0x2a2cac562a24c071, 0x2a1e8c0729e27657, 0x29e0006529d83678, 0x29aa47d02982e2b7, 0x294ae1fb2949931d, 0x2937c82c293405d4, 0x2926937e29243492, 0x2910389528f40951, 0x28f1ba2f28ec5b67, 0x28b8013428a8c200, 0x2888249a285a7ff7, 0x283b915b282c182d, 0x281056cd28046d92, 0x27f9f21127edffb7, 0x27d40a8927b722b4, 0x27b44acc27966a6c, 0x27919e8c276396a0, 0x2759165d274d6496], fw [0x330226a332ee90ce, 0x32ede28432ec272b, 0x32e4c1c532ac1aee, 0x329a172f328d778c, 0x326715ae3252e318, 0x32434b2b321463ee, 0x31eb192431afb847, 0x31969e70319054a2, 0x3183a1b5316749a8, 0x31631f48315fe8b9, 0x315d55353149b309, 0x313717bc3123e0a1, 0x311e0dd230d86db3, 0x30c3c7a430955d6d, 0x306f884a3059f59d, 0x303cfeef30293cd6, 0x302372572ffc34ab, 0x2ffbc2da2fd6938f, 0x2fd2c7492fc96112, 0x2fc020b82fb15ad6, 0x2fab6eef2f970677, 0x2f7acf2c2f6c3f59, 0x2f66ccd92f62b268, 0x2f3469522f0aa081, 0x2ef0a08c2ec33178, 0x2e92568f2e90e75d, 0x2e8aebd42e49c7f2, 0x2e142f412dc25c89, 0x2dbeef792d66158c, 0x2d5411cd2d502af0, 0x2ce3a2662ccf5bbd, 0x2cc292ba2cb58666], fw [0x39dfdd5c39c50577, 0x39c353d93991ab4c, 0x398ccd8a3970cd33, 0x395329f938f3d31e, 0x38e1308a389f4de2, 0x3887da0d387f6418, 0x387ba3b638743c64, 0x384e7295384aeca9, 0x383ff6c73818e220, 0x37aa188e37866b34, 0x3786461437731668, 0x375a69503743bedb, 0x37284256371082ab, 0x37075abc36f556fd, 0x36e6227b36deab52, 0x36c9a71736c5917b, 0x36b1e3a636ad8219, 0x36a85ae7367d1d1e, 0x364daa2c361f58bc, 0x35e737913564f731, 0x3561da503553a20f, 0x35526562354da3cd, 0x35271ef234f3b71e, 0x34deea0b349a10c0, 0x3492c95f347ff621, 0x34635c5d3453f32c, 0x34520a37343da66c, 0x34247d24341860db, 0x340a2db733d8e21b, 0x33c32d6b33b9dedf, 0x33233f53331f7f8a, 0x330f70ab330cdbed], fw [0x3f3bfc623f3240e5, 0x3f106a963f0050a2, 0x3edd69f73ecc13bf, 0x3ebd48893ea6031f, 0x3e97c37b3e8d12a3, 0x3e15db553de7f957, 0x3ddd228c3ddc3b8c, 0x3dae57233d9fa610, 0x3d6ee9d23d6b4a20, 0x3d642ecb3d3bf2f7, 0x3d0c65d33cf75d51, 0x3cccd92f3c83aace, 0x3c72983a3c6e47b8, 0x3c6ddae13c529862, 0x3c43220a3c3d5a35, 0x3c25a3a63c13b1b0, 0x3bdc75243bc78a84, 0x3bbdcef23bb5a91e, 0x3ba3905d3b9a3922, 0x3b8c0ae63b77902b, 0x3b417c523b334101, 0x3b2bc5ba3b24e6e5, 0x3b1f50c83b145174, 0x3afb88a33af36434, 0x3ae121653ad85cec, 0x3ad52ef33aab93d0, 0x3aa6b6233a8f5034, 0x3a7fab153a6e51ef, 0x3a686ae63a5da697, 0x3a5b80f63a485519, 0x3a395fd63a23b3e2, 0x3a22aa293a21022a], fw [0x445282e1443afa05, 0x4435d585441b0395, 0x440f971f43dfd092, 0x43c5401243ae8725, 0x4381882443795cc7, 0x43745d9843572979, 0x43062b9242f91a66, 0x42e44c9842e0099b, 0x42691637424810a2, 0x4244d153421aacda, 0x4209f69842070df7, 0x4205567541fc4367, 0x41cb8e6241c6adab, 0x41c2db2241a8e085, 0x41a581dd41989dc4, 0x41818b6d417d34cc, 0x41474c1d4143effd, 0x41426479413d7c0f, 0x4122351d410b61a7, 0x40d6da8d40d28368, 0x40c9878640acccdf, 0x40a4f86540871449, 0x4083f1d540837d37, 0x40590cf640415bfe, 0x4039bc49402d889e, 0x40247984401c9461, 0x400546f83fe6bb51, 0x3fde02fd3fd5a712, 0x3fcb2aa83fc77581, 0x3fb457513f858601, 0x3f759eb73f6852e1, 0x3f528fb03f435358], fw [0x4b0728f34ae18530, 0x4ad0cb444ac37a4d, 0x4abb092c4a8bf11e, 0x4a816eb54a370a79, 0x4a31be614a3090c9, 0x4a2ab6334a053fb5, 0x4a03fa5f49ee480e, 0x49e234c749b337b5, 0x498800814968ec4c, 0x4951269249482048, 0x493ec3c1493a1d3b, 0x48fb91e948efbeee, 0x48c4a2f448b53c5a, 0x489e17264879bb1c, 0x4876b48d483f1fc8, 0x47a500954793cec1, 0x477d9f69477626f2, 0x475ddd15475382a5, 0x47376a654725c746, 0x46ef8c6b46dfd275, 0x46c790cf46ac2f9c, 0x4698e7e346795240, 0x46781afd4670727b, 0x46683a7f4658666a, 0x463ec35b45f3dd92, 0x45e9851545c5dc0d, 0x458ac5e24581fbf8, 0x455d5725452cc0b3, 0x452c7585451eab53, 0x4511033144ed82a9, 0x44c9405b44b91b8c, 0x44b341bc44aaaf49], fw [0x52abd5e952a1b41d, 0x527883295219ea70, 0x51fdd9fe51f9dfe6, 0x51d4243951a3cefa, 0x519d6f065179fe5e, 0x516487bc5142812c, 0x5133919650c14926, 0x5093ca855087d697, 0x5082208a5058c4cf, 0x504c36de504be2da, 0x5042988e503cc529, 0x50240b76500fb921, 0x4f7da4444f54a01b, 0x4f2c0b124f23ae82, 0x4efca04a4ef32e8e, 0x4ec152504eb96347, 0x4ea6fdf14e99b226, 0x4e73976e4e6b1b89, 0x4e66162d4e65a9fe, 0x4e4561e04e3a30d3, 0x4e1eb1f94e112812, 0x4dd1d4724d9ae34e, 0x4d46468f4d10eb2e, 0x4d006a2e4ce8c552, 0x4ccee6f34ca60528, 0x4c9a5f964c8ceb51, 0x4c5539934c308305, 0x4c0ec5804bee16ce, 0x4bde197e4ba56ae7, 0x4b893d384b870587, 0x4b7e7d744b3c33e4, 0x4b29d1c44b22d09d], fw [0x57fce6ab57fc0986, 0x57f9b6fb57ee4839, 0x57cb484557b5512e, 0x57af311e57a963c5, 0x57a80257579940e5, 0x577a6c86576b6787, 0x575fefd257573114, 0x5749c435573eb787, 0x572c763957299509, 0x56d9e48256937ac7, 0x5663711656506610, 0x56192ac95603adfa, 0x55f295a555ef6669, 0x55ecd7b855b85261, 0x55b3d79a55ab8cf2, 0x557b29e9555bcebb, 0x5556aa67553548c1, 0x552facb755062c67, 0x5500c1ef54f5e08f, 0x54dc2e2754c9b905, 0x54a4912a5472a8a6, 0x546e37fb545f4b72, 0x5441fd13542dc837, 0x53fedf7053eee185, 0x53a6d9d153a2ece1, 0x538a6784538156bf, 0x53764749536f89c2, 0x536923de534978dc, 0x5345c22c533643a8, 0x5312362152eae3de, 0x52ea8e1f52dfe145, 0x52d49fa352c9d659], fw [0x5df23d645df021f9, 0x5deb9c505dcfaa68, 0x5dcf0d675dcd1581, 0x5dc824255db82f61, 0x5db7723f5db38930, 0x5d9838bb5d7a423c, 0x5d3145325d0dec39, 0x5cf9db285cec3306, 0x5cc4ff395cb58bab, 0x5cae45e15c6c3aa2, 0x5c4152fb5c343abc, 0x5c1a558b5bf90518, 0x5be93a9b5bbb2fa0, 0x5ba964815b9b6efd, 0x5b95a0175b64000c, 0x5b42ed565b359b20, 0x5b0a15b75ad958c3, 0x5ab966eb5ab1cff1, 0x5a8ac1c65a2a07dc, 0x59fa8b0a59d38435, 0x59c85cb659bb926a, 0x59b1a78259a550d4, 0x59a3ee13599d2b06, 0x5973cd9959713b4b, 0x596557f5595cbb42, 0x59558ce2594d3aa5, 0x59350cda592d3660, 0x591d4eb8590f3f53, 0x590c283658d8b972, 0x58cc431158a53a54, 0x587fbebb58254c8d, 0x580ed450580838f3], fw [0x639aca5b6393935c, 0x63621a02635ae34c, 0x634d5b486318ea41, 0x6317ffe76316fff6, 0x62fe007262e31799, 0x62dfbacb62d5378c, 0x62c1eb5962bf0f54, 0x62b2b2d96291548b, 0x628a54f4626d3a5a, 0x626720f36254ef91, 0x623b802e6228ce33, 0x61fb910d61fa11d7, 0x61f9299761c3584b, 0x619cfaa0618f0137, 0x6166bf5c613fcb68, 0x612c5baa61177a37, 0x610bf0ff60e6fc7a, 0x60cfdc8460c318fe, 0x60ba465d60ac1be9, 0x60a94603608a5487, 0x604dc5eb6043ee79, 0x5fe770775fbbeb30, 0x5fb32c405fb033a1, 0x5fa98e9d5f9c91a1, 0x5f386ed05f1f472d, 0x5f156edc5f12a3a4, 0x5f017f665eff7c84, 0x5edf638f5ea7250e, 0x5ea2c0a45e79f7d4, 0x5e534ad25e224dbb, 0x5e18a9d95e0bd6d7, 0x5e0090a25df5b7fe], fw [0x695178d169485ef5, 0x69307db46927db32, 0x690cbff568fc1e2a, 0x68f95e3368c32f2f, 0x68b3e8d4689ddc7a, 0x68861b45687c629a, 0x687c4e536856c1f4, 0x684fc3b66845f22e, 0x681ed06668107709, 0x680b896367f1987c, 0x67e29dab67c533d4, 0x67b784aa67a3ac5d, 0x6744401467435bf1, 0x67243e01671e2f74, 0x66ee123666e30002, 0x668c371d6681bfc0, 0x66637a1f665e681a, 0x6656d0db66466d42, 0x6636470b6634d9c8, 0x6634d29d66201ea5, 0x65f2214b65ed6daf, 0x65dc5b2065b22c16, 0x65a8ef29656bb064, 0x6557cce16543f031, 0x64faab2864f63903, 0x64e0f06664dcf2ce, 0x64d54d7f64d06be2, 0x64cdc1fc64b5868a, 0x64a86da9647ee751, 0x6477f3d66458a906, 0x644b144a640d2725, 0x63f9c6de63e60bcf], fw [0x6dd476746dc3b3c1, 0x6dbf99c46db52dc6, 0x6dae6c556d58d2b5, 0x6d39084e6d2c0697, 0x6d18c50d6d17273b, 0x6cfeb5376cf854f5, 0x6cee2df46ce5a26e, 0x6cc9d4766c998551, 0x6c8f79086c848957, 0x6c838aeb6c7a6c62, 0x6c73331f6c6d7da7, 0x6c61dd776c5ad49d, 0x6c4d227f6c3bd412, 0x6c3983116c26b37a, 0x6c234c716bf5aa0c, 0x6be34bc76be0fcc5, 0x6bce44796bc5cb34, 0x6bc45ab36b9f4992, 0x6b8483bb6b616304, 0x6b4283bf6b422fbb, 0x6b3e3fd06b1da9fb, 0x6b1add356b0b4e2b, 0x6b0935b46af83178, 0x6ae1428c6ad19e84, 0x6aa13e006a9566a9, 0x6a8222ed6a4ee0da, 0x6a4d61196a4cc78c, 0x6a18e42c69e47995, 0x69be8b1269b965e4, 0x699119ac69867577, 0x6985f90c696a86b8, 0x695cc3a369532c87], fw [0x733691517308ad73, 0x7287125b727c26b4, 0x727a2d06724e15e4, 0x723cb118722f1fbe, 0x7224cb55721c66bf, 0x7202391b71f9a241, 0x71f447ed71b5613b, 0x7190759c7181d974, 0x7160bfa67128a4f1, 0x71103caf710fefd0, 0x70cc877d70c2177e, 0x70b376c670ac7d0d, 0x70a68d4b70a53e40, 0x708d78247039ff9f, 0x7029efb970103597, 0x6ffe25946fe4f96b, 0x6fd816806fd6c0e8, 0x6fd06c006fc8ad5b, 0x6fc17bc96fb115f8, 0x6fb0e46c6fafa4f4, 0x6f9d5e016f9ade0b, 0x6f8ca5006f7dadbf, 0x6f7ab9d36f670a54, 0x6f6484dc6f635b91, 0x6f5974fe6f537146, 0x6f2415186f06e1d2, 0x6f046fa56ef71325, 0x6eca80f66e7e3f07, 0x6e6c942a6e3bb300, 0x6e2b11356e2a8120, 0x6e1645dc6dfa284d, 0x6dec597a6dd62e26], fw [0x79aaa8c87987a9e5, 0x7961ec01795e2324, 0x78c55a4878c3b92c, 0x7899aead7899a381, 0x788b8c257865845c, 0x77f0280977e8548e, 0x77e5f1c077c03268, 0x77bea6c177b9fa94, 0x77afdc2b77ae56c8, 0x77ab19bf779b01b0, 0x773a4d4f77397ea5, 0x771f2a4676f845f2, 0x76e3565376e0c742, 0x76ddd65376da66a2, 0x76d5aebc76bd4380, 0x76baef9676b27564, 0x76aaf91c7697a05b, 0x7682fb36765a33ed, 0x765772687629623a, 0x76130fa375dd1942, 0x75d12b2175cba400, 0x75af91d0759bb159, 0x7592a21475529f38, 0x754713487534bb14, 0x7532968574cb30ce, 0x746f2671746a1a7a, 0x740ec64b73f9e69e, 0x73f6a9c973e51b33, 0x73d434ed73ba506d, 0x73b1efa773581416, 0x7351f48d7342c9f0, 0x73421c7773410197], fw [0x7fcaa76a7fc975e2, 0x7fbc9fe77fb7edb5, 0x7f933ab87f7b33a7, 0x7f6f98a07f63f5af, 0x7f53386a7f448e66, 0x7f3d90eb7f20f45b, 0x7f1fe2807eeaa0ea, 0x7ee968337e903222, 0x7e8c73c47e786128, 0x7e43a8297e314937, 0x7e30ad057e307eb6, 0x7e1176e07df3023a, 0x7dea4d8a7dbb314c, 0x7d8c3a0d7d76b1c0, 0x7ca5f48c7c986d8e, 0x7c87775d7c7d1792, 0x7c6871b07c670dda, 0x7c4e1d517c29e2e5, 0x7c1b72367c0dc718, 0x7be054a17bd6169e, 0x7bb965df7bb3fa17, 0x7ba4dba07b958d1d, 0x7b94e01f7b6f679c, 0x7b4202ae7b2bf591, 0x7b1931b17b17c388, 0x7acaa4647abcf1ed, 0x7ab238117ab102c1, 0x7aa1ab347a8a4a72, 0x7a7606537a72a5f9, 0x7a60a23a7a5b87ea, 0x7a4d35567a301f66, 0x7a159b5b7a00c679], fw [0x85645f5b85508eed, 0x8540604585298cce, 0x85282de88516aabd, 0x85153001851286e7, 0x8507060784e3d80e, 0x84d57e2984d39599, 0x84ba76e184a3bbff, 0x849a62d1847c274f, 0x84733e5e8442f064, 0x8434d2c384185b3e, 0x840981ce83f26b0b, 0x83ee7a8683c1f751, 0x83afa94583adc775, 0x8393d559835f71c1, 0x8357582483347c8b, 0x831940958317e8a0, 0x83047f0382f5faf6, 0x82f250c582b14e2f, 0x828ed5fd828778e2, 0x826115ae825d52c2, 0x82597a9c82489179, 0x823a8cf58227f761, 0x82147c558210f5c6, 0x8209ea988207cee4, 0x81ff5e0481ebf9ee, 0x81d4e797819600e5, 0x819569df81742fe2, 0x81395fef811c7464, 0x8117a90780f90fea, 0x80d2a80180d149f4, 0x8092033e805f3713, 0x8048d37d7fe7b096], fw [0x8b8e4ed98b879bd2, 0x8b773c828b762cc7, 0x8b70011b8b699a68, 0x8b6863128b64c726, 0x8b5f4ec18b4dd2bf, 0x8b4d63e18b3343eb, 0x8b3341b38b2eb8a1, 0x8b0180968af56322, 0x8ae516368adf4d48, 0x8ad5c2ae8abb9f77, 0x8ab9bafc8aa0fa88, 0x8a9352668a5ec716, 0x8a54dc3a89c7c1f3, 0x899d7cc1895f28cf, 0x88ee494888dcba80, 0x88ce828c887cde42, 0x886399d2884a4806, 0x88027e0d880010d5, 0x87f85cbf87d1273c, 0x87955725878c45cd, 0x877ae25c8755e9a8, 0x87556d40875550fa, 0x8748eddb871aecf9, 0x86ff7b8186fa315a, 0x86d749a686cb7727, 0x86c9e18686b65eb3, 0x86ac4192867ad09c, 0x86768d718655bc00, 0x86484977864739bc, 0x864591c38641f06c, 0x85d78f6d857fd1af, 0x857341218572077d], fw [0x92f9966092d488e6, 0x92cee25f9297564f, 0x927a9ed59235a3e4, 0x922fcb869225fdd7, 0x921a80bb920c5f49, 0x91f233aa91a05d23, 0x9185edbc9168b475, 0x913b5b8491210df5, 0x90bd41e490ae6874, 0x9083b5b8907c56ec, 0x90761f6090541bd8, 0x905313f4903d6029, 0x900e40539005aad3, 0x8fe98ea78fcc852b, 0x8fc121958f9ae19c, 0x8f91bc078f7ff7bd, 0x8f7bb6658f4f66de, 0x8edba6748ed93a4a, 0x8ec875e98e8e1bda, 0x8e8da5398e76f97a, 0x8e6f1de68e669209, 0x8e2ec58a8dfc9b68, 0x8ddfbe2c8dcaa355, 0x8dc306998dbd0bea, 0x8da737668da0fbc5, 0x8d422e2f8d20a7a4, 0x8cf34bbe8cdf8e30, 0x8cc6668d8cbc8e3c, 0x8ca660a38c9d4e92, 0x8c7294a48c024698, 0x8bfe256e8bfa6a32, 0x8bdb08938baee686], fw [0x984d13259814e7c1, 0x980a445997ff7998, 0x97fba62997c2a5b8, 0x97c1ab9897a05aa5, 0x979c416d978efb6c, 0x97707ed89760861d, 0x975d5abb974e2bf9, 0x973f7c849738390c, 0x9732a1849724e0b7, 0x96f8768596b88dac, 0x968b204896881f1d, 0x967fb8c4966f0546, 0x966a4e8f964fb5a6, 0x964bcd26963db4f5, 0x96381b8e960ede3f, 0x9605a63295eb8f4c, 0x95e88e6f95bc22c2, 0x95b2627495a308eb, 0x959c2e7a95966121, 0x958794c1957c4dc3, 0x9575fac6956c5334, 0x956769e2956654ba, 0x95638d2f953c099d, 0x95288213951881b2, 0x9509a84294f2827a, 0x94eb2307945b81f3, 0x941b143d941421e3, 0x94130003940cd028, 0x940a997f93f6216a, 0x93a50ae59367e15d, 0x93594b76931b1ddc, 0x93149e3093001dd6], fw [0x9e0ace699deb94e5, 0x9de697f09dc1db1b, 0x9dae96ea9dadbe14, 0x9da9f4d09da046eb, 0x9da0299c9d7f35e0, 0x9d6fb0389d539fa3, 0x9d4c31209d1b0406, 0x9d185d9d9d076859, 0x9cfa90a69ce246cf, 0x9cd1c7c09ccb3478, 0x9c8bce939c7d1d80, 0x9c70278f9c6451f6, 0x9c5eacea9c4c6142, 0x9c256b989c229ac5, 0x9bca20e29bbbc5eb, 0x9bb6cbd99b9378da, 0x9b8cd3029b85e8ef, 0x9b7e20f09b6aaff4, 0x9b66b9249b438cff, 0x9ab9ec949a89a6d5, 0x9a6b5e9d9a36033c, 0x9a065fa599fd0629, 0x99d8ebfb99a82cfc, 0x9988690499829d73, 0x9974bc2e997099b4, 0x994de67d9926cb97, 0x990a27b599090c37, 0x98e94f1b98c4c95b, 0x98c17e2a98b3f21b, 0x98af7a0898ade17a, 0x989f50d8986a44fa, 0x985fb643985042d5], fw [0xa3eaafd7a3cf3c36, 0xa369fd04a362671a, 0xa3414fc6a339c174, 0xa31a87f0a3134cf5, 0xa2f49c4ca2f1d4f9, 0xa2ee422ba2d69c4b, 0xa2ab3c45a2a84bbb, 0xa291de3fa2610968, 0xa22245d0a218cdd8, 0xa21139daa1fe39e0, 0xa1c1c408a1a54005, 0xa17b544da16bdbdf, 0xa1590f07a13d869d, 0xa13a58a4a124a908, 0xa0fa95d2a0f913ed, 0xa0ddb0b1a0b1cf09, 0xa0856473a0761e90, 0xa068545ea05f02dd, 0xa05aac3ca023d278, 0xa01fdbe9a0170c3a, 0x9fef67799fdd4ca9, 0x9fd960be9fcbeab5, 0x9fc4fe5d9fbf2e6c, 0x9f971a279f757976, 0x9f60f4a79f267add, 0x9f11c6ac9ef02014, 0x9eb9f94c9eb75c0f, 0x9ea8a2189e835263, 0x9e7e0bd19e4c5da0, 0x9e45ca519e30ebd5, 0x9e1e6d8a9e117af6, 0x9e1069c19e0f423f], fw [0xaa149e9aaa10ba39, 0xaa01a338aa00480d, 0xa9c21c18a9ae0856, 0xa9a27de0a98ba892, 0xa9872bd6a9812714, 0xa97c1613a96b5543, 0xa930b539a8d135bf, 0xa8c90954a8bfac37, 0xa879b26aa86f2049, 0xa86a8026a83169d2, 0xa803904da7d73ec6, 0xa7cb1ce7a77b8e96, 0xa75ed33aa7544b46, 0xa74fdc1aa729768e, 0xa71d3829a6f6eee8, 0xa6d1129ea6bc4936, 0xa6981809a68ad9d6, 0xa689a335a6709a6f, 0xa66c79a8a6694baf, 0xa65b4282a60ca3bc, 0xa5d59a29a5cf643e, 0xa5be09f6a5b66a6f, 0xa5a5083fa588e214, 0xa58005c5a569b89e, 0xa54fe798a546c8d0, 0xa5289bcfa51edc6a, 0xa51c695ea51a8c37, 0xa4ebaa4ca4ce4b8e, 0xa4c51c34a492db74, 0xa458ecc5a44e45e0, 0xa44d2308a430e3ff, 0xa42a1a96a3f41843], fw [0xb0f6a71eb0a57e50, 0xb08bb0a8b084c7cf, 0xb068170eb0669d9d, 0xb0047222b002389a, 0xafcf16c1afce15fd, 0xafafa974af246de7, 0xaf1a3c99af15a24d, 0xaf046c93aee1fc5d, 0xaec762f2aec72c76, 0xaebce57daea98b0d, 0xae8902f2ae7930a8, 0xae3f18b0ae26fcfb, 0xae25d8c1ae20871e, 0xaded4418adeceb93, 0xadd0c521adc825c4, 0xadc3be44adb8ac56, 0xad9e1354ad93edc0, 0xad8bf507ad3ebd04, 0xad046578acfc2969, 0xacbcc40eac9f1ed8, 0xac69ad55ac5d6a6d, 0xac2ea5a3ac1f3411, 0xac18189eac034338, 0xabf4b459abde8408, 0xabd7cc65abba1308, 0xabb89640ab9a7c93, 0xab7985b4ab5a0fcf, 0xab48d951ab406d90, 0xab0bb13eaaec3cf0, 0xaad57f17aaa023b6, 0xaa80059caa7cdcf6, 0xaa350910aa2e96bd], fw [0xb7bb2270b7b8481b, 0xb782b1c4b77feb51, 0xb7455028b742ae23, 0xb72dc2ccb721c39c, 0xb705d18eb6f36c67, 0xb6ec4bc0b6e66c10, 0xb6e2d3d4b6b96463, 0xb6951d83b675a1ec, 0xb674e2d2b63cee92, 0xb6350492b63398c1, 0xb62ece23b5f16766, 0xb5de52b2b5c58277, 0xb570f237b54c11bb, 0xb5497e0fb548c080, 0xb5249db4b52449b0, 0xb51e8cf8b4fd0908, 0xb4ef5e3fb4b617bf, 0xb4ab457ab4890462, 0xb47eb5e5b477d402, 0xb47651c3b458a159, 0xb4027d74b3f18bb3, 0xb3ab7040b353fbb6, 0xb34def03b3468fb6, 0xb336c8edb3226c44, 0xb31297a9b2bebc83, 0xb2a9e8bab25a4a6f, 0xb250c393b2469b4e, 0xb1dbbe3ab1cdb569, 0xb1a74dc9b18a7158, 0xb157a4b7b146aee1, 0xb125d382b11a1139, 0xb119b792b0ffd937], fw [0xbe0e8d76bdff6e9b, 0xbdee271bbddf9637, 0xbdb5f328bdadf311, 0xbd9e989cbd803814, 0xbd6840f5bd5f5135, 0xbd485e74bd151648, 0xbc922aadbc34c499, 0xbc30a585bc11c6df, 0xbbf54493bbeb63a9, 0xbbe7537fbbdb22e5, 0xbbd3fd92bb994435, 0xbb93c714bb7d036a, 0xbb7783b2bb4e56c6, 0xbb37c19cbb32bfd6, 0xbabf1dd1ba980db7, 0xba910b62ba8bdf23, 0xba7a7701ba4d8003, 0xba26757eba0daf97, 0xba0a931eba086f92, 0xb9f38428b9bd10b6, 0xb9a6c70db9a544ce, 0xb997ed9db97cf800, 0xb948647fb9469ed1, 0xb9062f0db9011b4a, 0xb8e1e1c6b8d8ef94, 0xb8b0fba5b8a899b1, 0xb88c6c5cb88466c5, 0xb882b4aeb87ce20e, 0xb87aa276b861c599, 0xb84eae1fb84e7f37, 0xb83a32b2b8394dea, 0xb7e6b6f4b7cb816a], fw [0xc59b7fd4c5967097, 0xc5212a13c4f17d7a, 0xc4ed8df9c4cf8379, 0xc4aefac1c4945206, 0xc4928531c4710088, 0xc467a619c43cb251, 0xc42997cdc426d824, 0xc41c9bf0c3c855ab, 0xc3555a0bc33d8081, 0xc335f2a7c329d44a, 0xc2ab0edfc2a7743d, 0xc299a1dac28b7abd, 0xc2380ab9c1fac9c8, 0xc1e8c609c1e726e9, 0xc1db77e2c1d667a5, 0xc1d241fec1c6ee77, 0xc17ff016c16fb11c, 0xc10645a3c0fe6cea, 0xc0e1ac98c0d6a107, 0xc0c36006c0ba19b4, 0xc07d2c24c07bd359, 0xc03662b3c030ed70, 0xc021be35c0182d2c, 0xbfabec30bf86bd73, 0xbf436fe9bf343e1e, 0xbf20d412bf1e4b5e, 0xbf0c0ba5bf04a663, 0xbf00d85abe94d3c4, 0xbe8fad8ebe7c54e9, 0xbe79336bbe6d62a4, 0xbe54c639be4c346f, 0xbe45674fbe367257], fw [0xcbed7cb1cbeb75d5, 0xcbde2175cbccbb88, 0xcbbcf692cba0b5b8, 0xcb632112cb6200c7, 0xcb61b51fcb50aa8f, 0xcb4748fccb3174ba, 0xcb30ae5dcb2a99ef, 0xcb2736efcb16dae0, 0xcb13c502cafabf03, 0xcac462decab4c609, 0xcab4c1f6caa4a8fb, 0xca7a7494ca708cb8, 0xc9e8c59bc9bea0e9, 0xc9b284f9c980e8aa, 0xc929fb5ec9221a65, 0xc915a576c903cc0c, 0xc9020e7bc8ec38ab, 0xc8dece7fc8d21392, 0xc8cf3f9cc8c3a903, 0xc8c1f105c8b4d824, 0xc854792ec825c21e, 0xc7f9fb1ec7ae8daa, 0xc7ae3ba1c759c5c3, 0xc729bcd3c7268376, 0xc717b914c716500f, 0xc70250f4c6ea1ed5, 0xc6e598d8c6a9182a, 0xc6a79a77c6359fff, 0xc61855f1c61640a9, 0xc60e1282c5efe10d, 0xc5ef1a30c5cfc2c6, 0xc5cbcbf8c59c3c40], fw [0xd0ebe99dd0e74c9e, 0xd0d8fcdfd0d719b1, 0xd0d6b85bd0bd384e, 0xd0b9639bd07e421a, 0xd07b3b34d06d3c51, 0xd05cea91d04b6d15, 0xd0485863d029af0c, 0xd0232254d020d249, 0xd01d25b7d014d9d9, 0xd0050211cffd7c3f, 0xcfed6740cfd98b7f, 0xcfb9a962cf980a36, 0xcf97adb7cf90ee36, 0xcf5f8457cf53c05c, 0xcf4812ffcf03062b, 0xcefeda38cefaf402, 0xceedad07cee6f7d8, 0xcee30346cee17804, 0xcec1f53ccebf9f20, 0xceafdbb5ceada87b, 0xcea1bd21ce8e8d68, 0xce67a96fce5157ba, 0xce446821ce3fb9b7, 0xcde1bb0ccddcea6e, 0xcdd48500cdb98287, 0xcd9686d9cd833dbe, 0xcd2676e4cd192a70, 0xcd0888a5ccfa4cf6, 0xccdf4603ccc8a3d0, 0xcca12b31cc82c5f6, 0xcc2e64bdcc1ca6ea, 0xcc102187cbf6964a], fw [0xd7f35d01d7e7637f, 0xd7dabddcd7b0b19f, 0xd7957406d78dcea2, 0xd7616ca7d760776b, 0xd70d393bd6f5b2c3, 0xd6efcf7ad6d64c77, 0xd6b78199d69f2950, 0xd688912fd63bea99, 0xd6240b26d6163fa9, 0xd5f741b5d5ed6eac, 0xd5e8a385d5d5bd62, 0xd5cfa9edd5b6e959, 0xd5a39d9dd58e0637, 0xd589854ad57c91cd, 0xd566d7abd52630e5, 0xd4fb6aa6d4c87c1f, 0xd4c579c9d4b3e875, 0xd48a0ec8d47b6f8d, 0xd44c62f0d4429ae1, 0xd435af88d431f936, 0xd417cd4bd3d43620, 0xd362d9a2d354d9e4, 0xd33637a6d32f9acb, 0xd2df9613d2af8bd3, 0xd28ea968d26c3b94, 0xd24d7ce4d21a3a62, 0xd20692c8d1fc1e6f, 0xd1dacd11d1d949e6, 0xd1c8cb58d1c4b22f, 0xd1c1ed5cd1941304, 0xd1746a1fd16bdd56, 0xd1508a86d12ef25b], fw [0xdde77273ddd45a14, 0xddca4a05ddc8835d, 0xdd98e175dd5bbb40, 0xdd5b5f27dd23dc8c, 0xdd132e98dce5efe3, 0xdcdf12eadcd82cce, 0xdcd079aadcbcc1ad, 0xdc99371ddc7d22f4, 0xdc78aadadc74c75e, 0xdc6404dddc50d103, 0xdc35d4dcdc17ebdc, 0xdc11e57bdbff5759, 0xdbf7cbc5dbce1c5b, 0xdb9a3991db6adda4, 0xdb693437db45e920, 0xdb42e35ddb33740e, 0xdb2b94c1daea40ce, 0xdae5dc64dabec51c, 0xda87f8a6da7f6518, 0xda1f7a1eda0e3797, 0xda025886d9e3edfe, 0xd9e1de6ed9c21779, 0xd9b4abc8d9b03bc8, 0xd9aa6298d965740c, 0xd9608fabd904da57, 0xd8e79900d8d5e318, 0xd8ae5d64d889df34, 0xd8840624d883ccef, 0xd87a59a4d8766093, 0xd874f37fd866ea09, 0xd86567c6d84bd50d, 0xd81221e0d7f59135], fw [0xe3211464e308e58c, 0xe306b93ce2cb6910, 0xe2a4ca64e29d0e61, 0xe28aae4be28a9538, 0xe28a7605e2872d2c, 0xe27fd8d0e256bf6b, 0xe24b8f53e245ea21, 0xe22a573be1ee5bfa, 0xe1c82a28e1a99cd4, 0xe1a6287fe19f650b, 0xe17e5b62e13f74b0, 0xe1369fa8e0fd57fa, 0xe0e8e48fe0dba1db, 0xe0d3d27fe0b25f07, 0xe0913006e09114aa, 0xe08ca776e088fc06, 0xe076b47ae0737855, 0xe065dbe3e058b94f, 0xe03fed7ee0151bce, 0xe00b48c5dff3d2d6, 0xdfdb72ccdfa9bb24, 0xdf9bcbb9df8eb3dc, 0xdf8d39eddf6f7aae, 0xdf6a47bddf4e6d29, 0xdf2df3c5df287e74, 0xdf271128df264aed, 0xdefec417def58059, 0xdee76e44deab796e, 0xde96344cde5a2b05, 0xde4e1806de4d07af, 0xde4a8cd9de3689fa, 0xde2205d6de1e7b51], fw [0xe960e282e9470d2b, 0xe94058fae8f3ffae, 0xe8e03b6be8c27c73, 0xe8b5b7aee8761f77, 0xe7eb4939e7eacfc6, 0xe7dd89dbe7d5071d, 0xe7d25999e7d07b67, 0xe7ba31f0e79aa388, 0xe788b7a3e77cd2b8, 0xe76de0cce7580dee, 0xe74ab860e735b998, 0xe6f5fb42e6c460c4, 0xe6b34373e6ae9eac, 0xe6ad4e6de6843d1e, 0xe67843e3e677c50f, 0xe669bd3de65bd8cd, 0xe658bf06e647b32b, 0xe6338bbce62e1f7d, 0xe5f86469e5f59631, 0xe5e15212e5b81a43, 0xe593d623e580e71a, 0xe5525cd4e53e1543, 0xe528858ae50a5702, 0xe4c4a80ee4bf47d0, 0xe4ace5ace4a8d1da, 0xe492203ce47cbbb2, 0xe46c70c7e41dd7b5, 0xe41a1c96e3effe57, 0xe3ebcff2e3b10d09, 0xe3ae4382e3798ebf, 0xe36e682fe344abfb, 0xe33ce4f4e32d77d5], fw [0xeee10d23eec1a922, 0xee8f21b7ee7fbd20, 0xee3f6774ee347527, 0xee22f2b9ee090e45, 0xedf16f7eede3862d, 0xedc89e81ed8a8f7e, 0xed7c2fa4ed6b934a, 0xed530b90ed4f62f2, 0xed185efbed111d93, 0xecebfd82ece1eeb9, 0xecc7f372ecabc5c3, 0xec8d5ed4ec7ab78f, 0xec46ac33ec460f94, 0xec3b9b3cec2bbb35, 0xec18ec35ec1517d8, 0xec116fb5ebf353cf, 0xebdd91b7ebbd05a0, 0xeba3ddfdeb9a05ac, 0xeb7d6d88eb7139c4, 0xeb3b9b93eb3a0fec, 0xeb275774eb1fa092, 0xeaff5e06eac6ec7c, 0xeabb2757ea6da57a, 0xea53a437ea4a6e53, 0xea3cc631ea279473, 0xea1a92d0e9e70d28, 0xe9df25d4e9dd6ed8, 0xe9d7c4e5e9d128a2, 0xe9c11347e99bca75, 0xe99ae0a3e98b48dd, 0xe9884669e97e71f8, 0xe973ac40e96dff08], fw [0xf540d025f5404237, 0xf4f71b6ef4c61ebd, 0xf4902033f45f1896, 0xf444e7ddf4423cae, 0xf429f472f3f0c4e3, 0xf3a757e0f363a87e, 0xf3636832f34f774d, 0xf344df0df33d0fa5, 0xf323a054f30ea3e3, 0xf30dfe30f30d432a, 0xf2fb959ff2e810ef, 0xf2d6ca43f293983d, 0xf291774ff27fa221, 0xf271b205f264d15e, 0xf2561a21f2409e85, 0xf236c2e6f1e3d1b1, 0xf1d70dd0f1bbce5c, 0xf1aa8653f1957631, 0xf1739ec9f15c5c18, 0xf1582f26f1508eee, 0xf14a3fe7f1434241, 0xf132377af0fe2fe7, 0xf0f74044f0cfab1a, 0xf0cab1a3f0ad363a, 0xf089ab42f0819a1d, 0xf0663621f0512d23, 0xf04e939df01692ec, 0xefbd2279efb7b41e, 0xef96db61ef829742, 0xef59ce5cef255e45, 0xef222c4aef191334, 0xef0c6b5feee1cfd7], fw [0xfb60a1e7fb4af0cf, 0xfb467226fab2ac1f, 0xfab25081fa9aba8e, 0xfa70f04afa6fc330, 0xfa5def48fa57e48e, 0xfa46f233fa46e052, 0xfa443094fa190c1f, 0xfa147073fa0c3f59, 0xf9e603a7f9e5352c, 0xf9c0faeef973dae8, 0xf956c17af947d518, 0xf8dfc886f8d64aeb, 0xf8ba5864f8a1db61, 0xf89a52cef8653b93, 0xf8340740f802de1c, 0xf7f7907af7ec9a98, 0xf7decc0af7c6c68b, 0xf7a7cbaef7a240cb, 0xf793c469f784eaf9, 0xf77cc848f769e3b1, 0xf710d3c0f70812a7, 0xf6b8afa0f69adc3e, 0xf694b172f68db781, 0xf67f4601f67ed2fd, 0xf67932f2f6716421, 0xf66ccc55f662f0e4, 0xf65a42d2f65a25ea, 0xf64a9907f647e884, 0xf631aedcf615b07c, 0xf5bb3566f5b79dc8, 0xf5a4050cf59c1caa, 0xf5511f92f547c5ff], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffebde37ffd68b5d, 0xffbb2821ff8cf795, 0xff77316aff75d35d, 0xff5765e1ff22c110, 0xfeeb6a46fee84ea7, 0xfedd2addfed81091, 0xfed611bbfea96225, 0xfe60cfdafe505cd4, 0xfe3708a2fe20c81d, 0xfe0ebb91fdd71c81, 0xfdd0ce6cfdc27f26, 0xfdb80142fda639a6, 0xfd94d37ffd77ab08, 0xfd51256bfd29d510, 0xfd28a9abfcf15ee7, 0xfca6a743fca5f4b3, 0xfc9f5a3ffc5cad50, 0xfc52b90efc1e4406, 0xfc178c25fc0e9865, 0xfbfeb502fbfb4e93, 0xfbef0177fbdb05f7, 0xfbd80816fbd7ef00, 0xfbb43c57fbb2d1b7, 0xfbb14610fba8abe8, 0xfb99f35efb909e69]]
def HTl7 : List ℕ := [fw [0x97366b70952f3b7, 0x952f18b08a76a5c, 0x827dfaa07fbb7ea, 0x7fa064c07e22620, 0x7bb14fe07a0feb5, 0x760f5d2075e5719, 0x75ccb72074bb169, 0x6a933de06a11f30, 0x68aa3dc0688fc2e, 0x662f2710642765f, 0x61fc4e406073925, 0x5d5c6a105b5719d, 0x59b58d00590ba8e, 0x53bd581050a5246, 0x501496f04bc66fc, 0x47d804a046ff81f, 0x468774c0465ddc6, 0x42d5e7704167757, 0x3b8c95903a0781c, 0x37982a3034a7afc, 0x33052e2031907b7, 0x2cf4b6502b3f4c6, 0x28354a0026dcb4a, 0x22f640e022dd867, 0x21851b70216e13a, 0x2004a3c019f839b, 0x1696e99010a50a2, 0x10212e901001925, 0xda819f00d08853, 0xa3922b009fa769, 0x8fc13f006b895b, 0x61c783000a9df8], fw [0x1320ba7312e4fecc, 0x129a36d2124be815, 0x121d8b2011bf3985, 0x117febba113aa8cd, 0x111141ea10beb1cb, 0x106a171610311a7c, 0x10297b1510064ba0, 0xff2b5700fef61a2, 0xfef00a10fd39101, 0xfc70d950fb13d87, 0xfade5f20fa40da1, 0xf9382710f883908, 0xf679a930f605e88, 0xf365f750efe2e9c, 0xef730ea0ee1e997, 0xec2422a0e5edcba, 0xe5dac2c0e46ce26, 0xe30469d0e2dce67, 0xdfeeb130dd13405, 0xd844eed0d7ad1cb, 0xd7a86bb0d0887e9, 0xcc6b69b0c623ddb, 0xc0ba3eb0bd89050, 0xbbf15d70bb996e7, 0xbb5114e0b3dea55, 0xafa952d0af8052a, 0xaf276830abe167b, 0xab8a6a10aa95c40, 0xaa604db0a834b40, 0xa7b544b0a38a788, 0xa31066f0a026c5e, 0x9a292ef099dde18], fw [0x1de268fa1d8a4f82, 0x1d33c83d1d25b0ef, 0x1d2425481d22ae96, 0x1d185e211c979c16, 0x1c8fcb621c56b23b, 0x1c1d58791bd0ce80, 0x1bbb96ca1bac48c0, 0x1b86d03d1b5f3e87, 0x1b585cc61b581464, 0x1b0dc0121af2ef2d, 0x1aef9a6f1adcfdb8, 0x1a7d16dd1a59d389, 0x1a1fb8711a093c18, 0x19d2bd5719cbd324, 0x19a790d018deccfe, 0x18d9757a18bccb39, 0x1893acf5188959ed, 0x186517b8184e872c, 0x1837d2d61800db58, 0x17ffcc5017dfab8d, 0x176530a6175196b4, 0x16d8f3a916bd00ad, 0x168009b316699bd8, 0x164e73cd1640cadb, 0x16145c7a157dd643, 0x1563a41b154c5102, 0x1542163a150fe511, 0x1502840c14d9b30f, 0x14841066144aa170, 0x1449f2d31445e3bc, 0x13dd9f5313be2788, 0x13369f231320f1ee], fw [0x28f4232128e8457c, 0x28d71d1728819483, 0x287ae3fa284cf9b8, 0x283eeffa27fce71c, 0x27edffb727c3cbba, 0x27948115276396a0, 0x274924d32720c271, 0x271199fb2704e58c, 0x26ec4f2626d70c2e, 0x26af34fc26981ae0, 0x2686e7eb25eeb289, 0x2598a5682571a12c, 0x254941da25481d30, 0x253b00c6250808b3, 0x24a6683824408e6c, 0x23fb78bd23c53016, 0x23b5937f23aaeef6, 0x23a82a0c2359c6b6, 0x23207a9722ebb5db, 0x22d976a022cd7e2a, 0x22b36a1a2280122e, 0x2256888522547e3c, 0x224e7bb3220d58c4, 0x2180f0bd217dc2c4, 0x2133dd0520f2dbe4, 0x206fbcd42064c914, 0x202e844820269c34, 0x200bf0c31ffd1753, 0x1ff192de1fe2100b, 0x1fb787811fa6d55a, 0x1ee9907b1e7af83f, 0x1e4e38891e24d260], fw [0x32b171a632a219e4, 0x325ac2a932434b2b, 0x31afb84731969e70, 0x315fe8b930f07901, 0x30ca742830984a7f, 0x3048a07b30247ca6, 0x2fbe009a2fafab9f, 0x2f9dd13e2f346952, 0x2ef964e22ebf4bca, 0x2ea413772ea015a5, 0x2e9830822e96be64, 0x2e8aebd42e841842, 0x2e8113832e5cbec0, 0x2e46c6c92e39ad31, 0x2e0bd3d32de1d8ca, 0x2dcce2852dbeef79, 0x2d93b64d2d92d12a, 0x2d827e9b2d7becc3, 0x2d5906182d56d8af, 0x2d1616222c9b213f, 0x2c89fd452c30f5ae, 0x2c1b42312befc0e3, 0x2beb3fd82bca1aeb, 0x2b6107ac2b18e937, 0x2acccfcf2ac9dde2, 0x2aaa1cfd2aa055e4, 0x2a8f0d8f2a807215, 0x29d0264d29b35f80, 0x2995ac83298b502a, 0x29482a4429423856, 0x294220692917d3be, 0x290aec5528fb98e1], fw [0x3ec77efb3eb8614a, 0x3e8e97243e51f796, 0x3e35d62b3e2d7f59, 0x3e15db553d8bb702, 0x3d8459a63ce1461f, 0x3cc9634c3c836a15, 0x3c5298623c426f85, 0x3c34146e3ba8e8b0, 0x3b781b813b5b15f5, 0x3aed03633ae41f33, 0x3adc88673aadd462, 0x3aac1f263a8a61a1, 0x3a894ea23a395fd6, 0x3a2107083a02a1a8, 0x39fec5e939b1d43d, 0x39a2975739896e3f, 0x393f166e3936a54d, 0x3926cfa738d8e6cb, 0x387f6418387cb80a, 0x3869e42f38672cf6, 0x384723f7383ff6c7, 0x37da424437d30f94, 0x37ccc2b337835dea, 0x3735dda63733bae1, 0x36cf473636ad8219, 0x35d8db1c35b5db28, 0x3598ae5a356d325e, 0x3561f718355b6e96, 0x352a263f34f3b71e, 0x34e3d6a03483d040, 0x343a12353354a4b0, 0x32ebf18732ce1f02], fw [0x482177db47d12903, 0x479a2917478adb74, 0x476ce509475105cc, 0x474f426f4745aa8c, 0x470e5789470e0efb, 0x46f48cc246c5edae, 0x46b64e9b46b482cb, 0x46a0e8ae469bc68b, 0x4670727b465a954f, 0x46332eec462acd3f, 0x4614dd0645f3dd92, 0x45ee9fdd45e703a8, 0x45db8bf345a8125a, 0x45855a704581213f, 0x457e9139457cc64f, 0x45616795455b357c, 0x44f8512344b341bc, 0x446b028a4462689f, 0x44272913440e209f, 0x43d76adc43093d9a, 0x42a235f8420b006a, 0x41eb25e341e29c07, 0x41be164741989dc4, 0x417fe84c4176397f, 0x41667fff4124a31a, 0x411d503e40958691, 0x407b2a124053a732, 0x4010e2e74008e1a2, 0x3ff59a7f3faf2db7, 0x3f98c9293f4a1695, 0x3f3ce5473efdbcab, 0x3ef902363ef83608], fw [0x529bfacd529bcacc, 0x527a8bf451c8f769, 0x518318aa51751803, 0x516487bc512e4efa, 0x512ab6be50c30937, 0x50b71c4f50af542b, 0x507e063e504cf05e, 0x504c36de503d0bbb, 0x5001ded94faae927, 0x4f7a1d214f798124, 0x4f368d3f4f35e27e, 0x4f24e2244f05f0a8, 0x4ea517c14e3a30d3, 0x4e182dc24dffc9f2, 0x4dfd5c864db40af1, 0x4d9c51ac4d9ae34e, 0x4d910afd4d236782, 0x4cfb21ac4ccee6f3, 0x4c54145d4c349bcb, 0x4c2f25514be2fdeb, 0x4be1cbed4bac459a, 0x4b89885a4b670327, 0x4b45d2ad4b29d1c4, 0x4b212d7c4ae2331a, 0x4ad9cd7b4ab09561, 0x4aaa8e674a36cbc1, 0x4a2ca0214a1636bf, 0x49f5ef1949d6fd9d, 0x4973c9614955b906, 0x494d0a8e49065de7, 0x48efbeee48d21837, 0x48a5a3fd4878cb7c], fw [0x5da9b2865d5c02f5, 0x5d3a8cd85d2f4bc5, 0x5d12dc0d5cf9db28, 0x5cef55305c3f4fe2, 0x5c0ec1be5bdac924, 0x5b9971ff5b6a0c45, 0x5b464b575b165d33, 0x5b0025785af1249e, 0x5a5d8df659ee82e9, 0x59bdcbdc5999461c, 0x5973cd99594dd99d, 0x58fdbf0e58f6762a, 0x58d40bf758a45c1f, 0x5840f6af5815fd93, 0x57f6fc0157e2ea0b, 0x57d85fc457b5ecad, 0x57a10f225774fa54, 0x576668e257105cd7, 0x56faa88256e29370, 0x56bb1d65569a6c87, 0x5694c3c2567f54b9, 0x5614d66655d1326d, 0x558580e95553baf9, 0x54a4912a547fbb20, 0x546e37fb5465d262, 0x542dc83754280f67, 0x541ef54853c07c44, 0x538e0695538a7f6a, 0x537647495369d9d4, 0x535d79d75345cf54, 0x52ffa22d52dfe145, 0x52c3aad452bec78b], fw [0x671e2f746707cae4, 0x67063f3d66ec549a, 0x66e1207d668d0848, 0x663c1f8e663bce89, 0x663a42e2660e5195, 0x65eb5d6b65dc5b20, 0x65d8a2f965b2e875, 0x6573e21365597274, 0x653a2e5964fe9757, 0x64ec3bfa64b5868a, 0x64911c39647d466a, 0x645e27216447a3b2, 0x64457f086419e0fa, 0x63b12fa1634d5b48, 0x633f532d63154347, 0x6260b754624423b0, 0x62374a2c62214c00, 0x621fec5e61e6437c, 0x61c1c58261b742c3, 0x61b22d726150e230, 0x61177a3760f5c927, 0x60d59dc060c318fe, 0x60753e626044ef08, 0x603608f260298c26, 0x5fed3b875fbbeb30, 0x5f4b84425f48de6f, 0x5f45be105f374108, 0x5f20da615eeab452, 0x5ed3db985e98b8d9, 0x5e87e9785e79c1b5, 0x5df94dcb5dcf0d67, 0x5dcd5bc95db54eb3], fw [0x7206a9b871f5ef9b, 0x716c38e9711dd052, 0x711318a470e2003b, 0x70d8eee370c77f4e, 0x70c223ec708384c6, 0x703a8af5700307c9, 0x6faf72d76f79e829, 0x6f66bedc6f5b0c20, 0x6f5a377a6f49bb2d, 0x6f0d9f5f6ed3225e, 0x6ec5111c6ec46f9e, 0x6e8d095b6e5f2ffd, 0x6e4bd8bf6e203eaf, 0x6dfa284d6db92d0c, 0x6d9aafcd6d992426, 0x6d2025106cac4926, 0x6c9f659b6c6e9e5b, 0x6be0fcc56bcd1342, 0x6b92eec66b8483bb, 0x6b630ab26b1ea85b, 0x6ae1428c6aa8688e, 0x6a970e576a8222ed, 0x6a0421dc69f398f2, 0x69deac54699d256b, 0x69957c93693ba1a6, 0x69353119691b0b21, 0x6905e69368fc1e2a, 0x68d88638687520c8, 0x686dc6d46854aa6b, 0x67c03cd867be4a6d, 0x679a92fb67444014, 0x673fab506723cbfa], fw [0x7df4b7927d9b3e72, 0x7d6899237cf8da48, 0x7cdc91c37cd6c63f, 0x7cb5b7547caa61ab, 0x7ca5f48c7c670dda, 0x7c2f547d7c22d387, 0x7c10711f7bcecece, 0x7b9734cb7b5b2a51, 0x7b4a83787b4202ae, 0x7b3edcc07b3b3be9, 0x7b382a5d7a9c6ee9, 0x7a7fe7a67a784f44, 0x7a7606537a159b5b, 0x79f9c01e795b9dec, 0x7935571d791a59e0, 0x789afc5077f6eb91, 0x773bf4fd773a6956, 0x77397ea5771f2a46, 0x76c5e42776bfefed, 0x768fd3c57674bf57, 0x76605926764cc35d, 0x763c9838762c3746, 0x76130fa37610f346, 0x7609375275d266d9, 0x757b17a2756e5872, 0x75471348753d9986, 0x7531fad475143c3d, 0x74cb511674abf7d7, 0x7438c55e73dffb7c, 0x73bbfc66738e2308, 0x734f31ba72e0b52f, 0x72df2988727c26b4], fw [0x88da73d288484dae, 0x8843a82f87b265b1, 0x87a88a2e879906b6, 0x8764eb3c8740657c, 0x871aecf986cb7727, 0x86a54315869e5c7f, 0x8685e07a864d9031, 0x864739bc8645881e, 0x8609cfa385c9c81a, 0x8572077d85645f5b, 0x8557eeb085360c04, 0x84fb54e584f6f49b, 0x84e021f084d4f935, 0x84c44e4d84b3623a, 0x84aa96fb848fee57, 0x848bc974844b9431, 0x8435169083df2950, 0x83d7293983bff23a, 0x83b548f183adc775, 0x8394cade836e1e9b, 0x825d52c28235f831, 0x821645ac82117271, 0x81ebf9ee81d4e797, 0x81be70ba81bd9120, 0x80f63af680f5bf4f, 0x80d1d25280bea8c9, 0x80af1f8080aef376, 0x809ad50f8084e222, 0x806426a980089d34, 0x7feacf737fbd2c0f, 0x7fa4a28e7ea439fa, 0x7e307eb67dfb93de], fw [0x926fb464925ae571, 0x92579ae59235bd3a, 0x9202a3a0918ee916, 0x917e12e8913b5b84, 0x912fe1de91228427, 0x90ff843390d7ed55, 0x90a64c859083b5b8, 0x903d60299011b3f7, 0x8fd21b668f677465, 0x8f594cd28f37d8c4, 0x8f1790d78edba674, 0x8eba0f1f8e9b780a, 0x8e8c78b98e84669b, 0x8e73b0b88e6b039a, 0x8e57019a8df03a94, 0x8ddc90c88da9166b, 0x8da216fe8d79786b, 0x8d76c3ac8d748ea8, 0x8d66cb938d622e3d, 0x8d5baa2b8d243e39, 0x8d196b328d036623, 0x8d003d2d8cc7f9c1, 0x8c28d8568c141d33, 0x8bf87b698bc4b5fc, 0x8b9908648b910da7, 0x8b762cc78b4d63e1, 0x8b3b6f458af954aa, 0x8af8b9a18adf4d48, 0x8adb278e8ad8e3a9, 0x8a3eda8d8a2a59c7, 0x8983563c895f28cf, 0x89557cde89168b90], fw [0x9b405eb09b0c5a5f, 0x9afb71379ae045b2, 0x9add1e9d9acfa648, 0x9acf5e029a70507a, 0x9a6734f69a536886, 0x99fc9dcd99f19da8, 0x99c924df99aab572, 0x998869049967d911, 0x995f6dce995c3716, 0x9952195299511b38, 0x9930fcb298fba1bd, 0x98edca5a98ecc84d, 0x98903abb987d855c, 0x98592acd985042d5, 0x981e1a0197fbf6f5, 0x97db645b97d94175, 0x979da047979c416d, 0x96cc536b96ad05f3, 0x968434f696811d4b, 0x964c587c96315961, 0x95fa594e95eb45ea, 0x95e504c095cfe767, 0x95c1405e95bf5ff0, 0x958580559547ee64, 0x9524757b9501cd4f, 0x94d6dea394883fdd, 0x94831f7d947c9dd5, 0x941a9f68940b17d7, 0x94082d8493e224ed, 0x93a856f8937b3fd3, 0x92ef26f692dd11b7, 0x92a5b6b7927313c5], fw [0xa689a335a636be91, 0xa5b67015a5352161, 0xa5228e00a520a6a8, 0xa4f4b9fea49affdc, 0xa46d0387a44d2308, 0xa448d795a3d5bba0, 0xa3d37dd2a3d09cde, 0xa3a1542fa39fe5d1, 0xa332f445a304a083, 0xa2a84bbba28f5397, 0xa28f0f8aa2763a1e, 0xa2412204a1b6811a, 0xa13d869da13a58a4, 0xa107cb86a0ddb0b1, 0xa09a9702a033cce6, 0xa0257a26a020f3f7, 0x9fef1bff9f9b9e7e, 0x9f7698e59f3e107c, 0x9edfdedd9e81a870, 0x9e800e439e61d515, 0x9e33cfbc9e2464ad, 0x9e0ace699deb94e5, 0x9db538dd9d95d8ba, 0x9d6721d19d5ec2ce, 0x9d38819e9d2c4512, 0x9d07bf529ce246cf, 0x9ca3b69d9c6639df, 0x9c4c61429c1c0d16, 0x9bf8e0159bca3a58, 0x9bca20e29bc8aeb1, 0x9bba59259b6037ff, 0x9b5d86229b4f670d], fw [0xb34def03b32a96e2, 0xb31533aab2e53366, 0xb2b84e72b2a27445, 0xb23aa5ddb2219a5a, 0xb1eaf340b1da088b, 0xb1c5e10eb186fa5c, 0xb146aee1b1153dfb, 0xb0047222afeb4d3d, 0xafce15fdafa98729, 0xaf77d36daf5d48b9, 0xaf12d480aece55ef, 0xae9d5a56ae95ff2e, 0xae488b13ae278851, 0xae025994ade573d7, 0xad9c7033ad73813a, 0xacb20e78aca0fb37, 0xac745fc9ac5755a5, 0xac446c71ac43d175, 0xac3f16c8abe64af0, 0xabe06c05abc5f8b0, 0xab32fc25ab1d9d8c, 0xab0cf949ab05de38, 0xaad61bd4aad57f17, 0xaaac85d3aaa023b6, 0xaa66ffcaaa6381c7, 0xaa5c6eecaa4f99b3, 0xaa3abf60a9c9f2e7, 0xa9a4994da990612f, 0xa96e674ba8a6bca9, 0xa86f2049a86d108d, 0xa7cf5ea7a7772824, 0xa7716671a72cff99], fw [0xbce05378bcbb55d8, 0xbc96027dbc744cea, 0xbc4bf62fbc135418, 0xbc1222fabbe8c3ad, 0xbbb8e4aabb67263e, 0xbb654ba6bb1cc752, 0xbb1740d8baba890d, 0xbaa99943baa7403a, 0xbaa5b493ba7cc9f1, 0xba345d5dba1c51d9, 0xba19fb0bb9dd9ce8, 0xb9bbb5aeb963fb21, 0xb95b5c00b8f2f836, 0xb8d9a3afb8ce2e49, 0xb89cda83b88360e2, 0xb86d9ceeb84a47bb, 0xb8394deab7ea36a3, 0xb72525ccb71ead73, 0xb70be670b705d18e, 0xb7058c4fb6e68b3f, 0xb6e32fefb6d0154f, 0xb6384e69b62f2c66, 0xb5f24175b5c5f329, 0xb5a9c8b4b59eb9c2, 0xb5613ad8b51e8cf8, 0xb513b23eb5084913, 0xb4e7ea89b47651c3, 0xb4476819b404c6f7, 0xb4010e9fb3d5f42b, 0xb3b0f312b3ab7040, 0xb394d5c6b38cc39a, 0xb378991ab35e8885], fw [0xc7c1adf8c730a5da, 0xc71d54e5c6e7f984, 0xc6dc97d1c6dafe11, 0xc6b19716c6a9182a, 0xc64e7eb8c63747ad, 0xc61855f1c5cbcbf8, 0xc5b0adf3c565da72, 0xc54d1507c51d55de, 0xc4f6abd7c48f8c73, 0xc464b42cc4515983, 0xc4486928c432857a, 0xc42a8563c429e3d9, 0xc3ff2ad0c37706c7, 0xc36afc97c300e250, 0xc2b2aa08c2b14ba9, 0xc27bef36c27ba896, 0xc25662d4c24701d3, 0xc21a71b1c1fac9c8, 0xc1e8c609c1dc07df, 0xc1da7c38c1882fad, 0xc132cf5fc0faa1bc, 0xc0872570c081ae3d, 0xc01eb22dc00e6b54, 0xbff610b3bff5ce2c, 0xbfaa8e7cbf914cbd, 0xbf602375bf57b7b4, 0xbf52b5d2bf028008, 0xbecf66d3be69dac5, 0xbe66ce26be4813bc, 0xbe0e8d76be0db6ff, 0xbddf9637bdd0ee02, 0xbd919feabd793ac6], fw [0xd2aaf70fd29973d6, 0xd26b9a78d243f738, 0xd22ca92ad1f52ae0, 0xd1d97cd0d1a7f1d7, 0xd19cb085d17e916b, 0xd1470531d0f64029, 0xd0e74c9ed0c7b397, 0xd08fa0f9d052dc46, 0xd01a9ddecff3460e, 0xcf8034d2cf4a09fa, 0xcf402642cf1760e7, 0xcf03062bcee17804, 0xceb7132ace7d9aee, 0xce6de369ce1ea68a, 0xce003291cdeb16cf, 0xcdbff11fcda98fe6, 0xcda1e70ecd242cc9, 0xcd1f3b08cd02a56b, 0xccd30880ccbdbfe8, 0xcc441f7ecc1cedc6, 0xcc181226cbf79c78, 0xcbdaf3cdcbbcf692, 0xcbb03ac7cb859686, 0xcb5c909ccb53c8ef, 0xcb4c15cbcaf8bf15, 0xcaf645eacaf0637f, 0xca15d5b2c9be7f7e, 0xc9b284f9c965dcef, 0xc9617885c9332909, 0xc8a84d22c8812937, 0xc86a199dc869ce1b, 0xc84b6d2dc7f19710], fw [0xda8ffd75da592dd8, 0xda46cdb4da38a1c1, 0xda1f7a1eda15a1cd, 0xd9f8551ad9d7f4b9, 0xd9ca7bbcd9baff1b, 0xd9b737b4d9b5ac0d, 0xd9b2c9f8d98b8a6e, 0xd93e609dd8b8b9d1, 0xd8ab9c2ad8930c52, 0xd889d116d87879a2, 0xd8637992d80f61cc, 0xd8026ebcd7f0fc71, 0xd7e99b29d78dcea2, 0xd785b096d73e129d, 0xd713b42bd69fb4a6, 0xd69f2950d672cee9, 0xd63bea99d6271079, 0xd6163fa9d6149c88, 0xd5f63728d5b6e959, 0xd5517ff7d549f813, 0xd530eaf5d52a3acd, 0xd500c852d4e7fb45, 0xd4e501f9d4e3cdfa, 0xd4db6e9fd4d774ae, 0xd4b1a216d48bdf33, 0xd47b6f8dd4713252, 0xd44fd18dd40f7244, 0xd3b9b164d3657031, 0xd340949cd33796d3, 0xd3244489d3243f95, 0xd3234b60d2f8a585, 0xd2d1afb5d2b6a96b], fw [0xe5f86469e5d5c36c, 0xe5c58d5ee567d4aa, 0xe54786e0e533822d, 0xe50f98b8e4ee027f, 0xe4e68988e4e0a8f7, 0xe4a8d1dae39a2183, 0xe3999a4ae390c563, 0xe36bc0ece365b535, 0xe352f058e32ccf9e, 0xe306e9bbe2dc1a33, 0xe2947e2ee1fb6ef3, 0xe1f90530e1d4239b, 0xe1cf2173e19a87e2, 0xe1978305e18fafea, 0xe17e5b62e1748311, 0xe1526664e0d1b642, 0xe0b458eae0b25f07, 0xe05f6dd2dff56b99, 0xdff5429fdf642b52, 0xdf53792bdf3e5a7c, 0xdf28d25bdf10811e, 0xdeeb3d43ded18fd0, 0xdea20d82de13a63b, 0xde127782dddebb63, 0xdd3d4543dc891c11, 0xdc5682e1dc4c3c3f, 0xdc4a8a73dc409155, 0xdbcea7b1dba2c337, 0xdb936f2edb6e5388, 0xdb438f93db307ac7, 0xdb161498db049e1c, 0xdae19e28dad0cb45], fw [0xef3f9d83ef3f6bcc, 0xef02c09dee36c442, 0xedf16f7eedd1a657, 0xeda143f0ed7cbe30, 0xed51addced2f226c, 0xecfbac6cecf587c8, 0xecf45761ecc8a279, 0xecaab1cfec716d8c, 0xec2466e0ebb42396, 0xebaad24aeba57131, 0xeb38c835eb38bf4a, 0xeb2977feeb24aca7, 0xeb1fa092eb15c841, 0xeb150c91ead2824c, 0xeac274cdeaa66877, 0xea8f4f2dea53a437, 0xea3bb160e93f8845, 0xe8f433cfe8f3ffae, 0xe8c4778fe8c27c73, 0xe894a840e8382f8b, 0xe822bad1e7c37139, 0xe790d949e77cd2b8, 0xe761998fe75b64a7, 0xe7405e07e71ba5de, 0xe70e5f07e6f66107, 0xe6e9d947e6dd8867, 0xe6c460c4e6ba8873, 0xe6b5cf37e6ae9eac, 0xe698f2f7e688b83b, 0xe64262ace62a6141, 0xe61fc53be61ddcec, 0xe609cc3fe5fa5ac7], fw [0xf8a1db61f89782df, 0xf8734df1f86d3bfb, 0xf84a57d7f7c78dcc, 0xf7bcf512f7701234, 0xf7428920f73ac395, 0xf71e0360f6fb9171, 0xf6991018f668158d, 0xf65679bef636b909, 0xf631aedcf626c7a8, 0xf595a586f58a7d63, 0xf563bcb5f540d025, 0xf4e121a1f4bc4bd3, 0xf4ba4bb1f444e7dd, 0xf431b3a8f4307411, 0xf3fd466df3cbf544, 0xf3a757e0f3688fd4, 0xf365b74df3045275, 0xf2f149d9f2e74952, 0xf2c2c392f2b3d6f0, 0xf2b10228f28e0207, 0xf24f2a82f2014a6b, 0xf1eba438f1d9a4da, 0xf1cf2365f1960187, 0xf1832e27f164467c, 0xf14a3fe7f10ae969, 0xf0febaf0f0b9ee55, 0xf0ad1a0ef0ab3321, 0xf0586b09f028956b, 0xf02087aef01eadf9, 0xf003ba80efafb7f5, 0xef6d64c3ef6c08b7, 0xef5ab27fef41889b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe9f12effc53314, 0xff9c4a40ff9bf341, 0xff69f09dff36eab6, 0xfed8c8c6fed2717b, 0xfea4d9d9fe7422cc, 0xfe6eaf0efe60cfda, 0xfe5c0216fe5a72b5, 0xfe29820efe2814cd, 0xfd8acb0ffd5d85b3, 0xfd57654efd50391e, 0xfcf3708bfce95ea7, 0xfce0d15bfca597a5, 0xfc2f88c7fb7e586e, 0xfaf52ab5fadbaae8, 0xfac49891fabafe23, 0xfa6d5735fa46e052, 0xfa3d2a39f9dfc552, 0xf9bff329f9361210, 0xf930dff6f91bb79e, 0xf8fae84ff8e20f6b, 0xf8dfc886f8cd79fc]]
def HTl8 : List ℕ := [fw [0xdba2c337db307ac7, 0xd69fb4a6d6149c88, 0xd52a3acdd0e74c9e, 0xcc181226c9b284f9, 0xc432857abe4813bc, 0xb84a47bbb6e32fef, 0xad73813aabe64af0, 0xaad57f17a96e674b, 0xa49affdc9f3e107c, 0x99511b389524757b, 0x92ef26f6917e12e8, 0x8f594cd28d76c3ac, 0x8a2a59c7879906b6, 0x864739bc8235f831, 0x8211727181ebf9ee, 0x7ca5f48c762c3746, 0x76130fa376093752, 0x75471348711dd052, 0x700307c96e8d095b, 0x6e5f2ffd6e203eaf, 0x69deac5469957c93, 0x673fab506044ef08, 0x5b464b5757105cd7, 0x55d1326d49f5ef19, 0x465a954f3ef83608, 0x39896e3f3483d040, 0x2d827e9b2c30f5ae, 0x2a8f0d8f2917d3be, 0x26ec4f2616699bd8, 0x113aa8cd0fd39101, 0x68aa3dc022f640e, 0x22dd8670061c783], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffce95ea7, 0xfa6d5735f3cbf544, 0xf3688fd4f28e0207, 0xecaab1cfeb2977fe, 0xe8c27c73e822bad1, 0xe609cc3fe2947e2e]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 4
  | 5 => 18
  | 6 => 43
  | 7 => 25
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x2b9d7f8
  | 4 => fw [0xccad5f6883f25275, 0x43ba782700628157]
  | 5 => fw [0xfbcd0196ede17ec1, 0xdddc9c7ecec499a5, 0xbe7b4240aea1faa6, 0x9ea106ef92ad274e, 0x80d068b97434706f, 0x652d575a570f29c1, 0x4a6594693dfffcc8, 0x2f6c3f591eeef646, 0xf19376300042104]
  | 6 => fw [0xfb909e69, 0xf547c5ffeee1cfd7, 0xe96dff08e32d77d5, 0xde1e7b51d7f59135, 0xd12ef25bcbf6964a, 0xc59c3c40be367257, 0xb7cb816ab0ffd937, 0xaa2e96bda3f41843, 0x9e0f423f985042d5, 0x93001dd68baee686, 0x8572077d7fe7b096, 0x7a00c67973410197, 0x6dd62e2669532c87, 0x63e60bcf5df5b7fe, 0x580838f352c9d659, 0x4b22d09d44aaaf49, 0x3f4353583a21022a, 0x330cdbed2cb58666, 0x274d649621f17ab0, 0x1c45b86a17044884, 0x1282cb200c798e99, 0x688fc2e000e118a]
  | 7 => fw [0xf8cd79fc, 0xef41889be5fa5ac7, 0xdad0cb45d2b6a96b, 0xc7f19710bd793ac6, 0xb35e8885a72cff99, 0x9b4f670d927313c5, 0x89168b907dfb93de, 0x727c26b46723cbfa, 0x5db54eb352bec78b, 0x4878cb7c3ef83608, 0x32ce1f0228fb98e1, 0x1e24d2601320f1ee, 0x99dde18000a9df8]
  | 8 => 0xe2947e2e0061c783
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
def PTl3 : List ℕ := [fw [0xa, 0xa22300bd310006e3, 0x400018202006a202, 0x9122400d520300, 0x3d3230047313004f, 0x30100a2313005431, 0xbb202006a2030, 0x8b3200018203007, 0xe31300e331300bb2, 0x3000f31300d5204]]
def PTl4 : List ℕ := [fw [0x40e313000031204, 0x35320035a33002f3, 0x31302a9302039864, 0x3044c23502403200, 0x3e63140440205019, 0xe350031f33401293, 0x2500fa303031e334, 0x398b03033535101, 0x17325034335102d5, 0x32000d5314041a74, 0x32c64302a22030, 0x40723503f8350039, 0x630202aa32000b5b, 0x1400e22030117323, 0x2f33510428a1403, 0x4f30203773030009, 0x31003ca205026c32, 0x3fb73003c12040, 0x3ba22403b5205014, 0x5203038630103a52, 0x3500c4313039e205, 0x42232002da74001, 0xd3314038c205032f, 0x303040db43032cb1, 0x20324303031d3310, 0x20b303031e332021, 0x4225022332002123, 0x130146321030e314], fw [0x13220501d332001, 0xc204006a74002c9, 0x303012a224017b30, 0x300ba30304053030, 0x1192040435334032, 0xcb13038a31300f43, 0x300097313023db24, 0x22a303001524003, 0x2c64203e02250126, 0x303011f730043533, 0x31f33000773310, 0x3ad303023131503d, 0x4320003a30202233, 0x25026c324041aa14, 0x3c834003b422004, 0x1f303038b35000b0, 0x23503ac331041e35, 0x1040532003fbb430, 0x3ae32000a223401f, 0xc25200a1225009a2, 0x3503fb6320095205, 0x86224001d30200, 0x1a303007e2340428, 0xb04040d63200e220, 0x4035a35000de3100, 0x5c235025731402d, 0xe3130335313032f3, 0x200416302002a235], fw [0x21d313027d20503, 0xc925201d6b04040d, 0x730038a31403aa30, 0x300f830303fbb420, 0xc630303e631300d, 0xe320033534101d23, 0x2011fb4300f4334, 0x23d740018630201, 0xb6303021932001ae, 0x3030086303019b30, 0x2019a30300a63200, 0x1f8245006f313011, 0xfb42023da14026c3, 0x10017230301d9204, 0xcc351031831503, 0x98b04015330302de, 0x3140110303005934, 0x1b022404503300, 0x429201019d205004, 0x33200304203006c3, 0x5100863500253213, 0x43320303af33001, 0x1732400233200279, 0x240017020500b5b0, 0x4016c20501562130, 0x453312015a20501e, 0x7314034820304513, 0x2000de3240134205], fw [0x450350011, 0xf6320398b0201e63, 0x20040db420023325, 0x32e224029a30303, 0x2124501a93020195, 0x31502ad302042231, 0x40311225020b3500, 0x41ab24032c740040, 0x23030197340001e3, 0x14027b3030257313, 0x278303035d30204, 0x1231501d6a140080, 0x350032cb14015332, 0x16e32001953140, 0xd53130151320014, 0xb32001a935002972, 0x501293200304204]]
def PTl5 : List ℕ := [fw [0xa1d205034a25005, 0x8235005473160543, 0x316058c206068a36, 0x62432406a16430, 0x52525107e131301c, 0x8b1505b033008c62, 0x25070230408c2235, 0x2e1202006930308, 0xbe204060d33409e1, 0x301065f36007d9a2, 0x407c62500aaca050, 0x7d531409ed305051, 0x33360896235054f3, 0x3005ef34204e6305, 0x8902250a25b5001, 0x322530886225081d, 0x320012c26306ec64, 0x301e831401242610, 0x2f024009b9221087, 0x723609cf330086c2, 0x50230b05086a232, 0xa46330053620602, 0x8120304e73030746, 0x206058830300f026, 0x200de32604fd3600, 0x1a731400d5315046, 0x8220005930405063, 0x300848203078ea01], fw [0x89b334089631404, 0x9060406da313039b, 0x36006d6315008a20, 0x3020320604ad3400, 0x87d32501c8b14087, 0x431405d83160071b, 0x50098a3040972750, 0x4177500705b2508, 0xab32008617200203, 0x2610944204085b34, 0x20a2162305d52040, 0x43b330078e654069, 0x7314093620506953, 0x35019136005a9316, 0x85232401c120603, 0x38b0508433150598, 0x3160609750092024, 0x606f730306d1b150, 0x6cf2150835314026, 0xd3310a96304012f6, 0x309dda2505be330, 0x57b33604b836004, 0xeb3001a431608bc, 0x260082233404c8b2, 0x11731506a1b540, 0x81c3420317204024, 0x932308ec22608033, 0x3035a22502e4360], fw [0x9b0a0202eb31607, 0xd9a05047935005de, 0x35002e72630a2a20, 0x507cc360068f3030, 0x76f3150705320055, 0xd20209ed3030a162, 0x503603140653261, 0x6f633006eb60403, 0x533130904303068a, 0x303035031309ff23, 0x5074a33507453140, 0x9f223608fc31400d, 0xd3600069304065f3, 0x408ec3150471b14, 0x3b9361072933505, 0x78314012fa250203, 0x205092033002a920, 0x409e833006a17400, 0x31f31402c0b25064, 0xe20608c130209b82, 0x6039b303070f315, 0x8bb303056130401, 0x43b530338b020706, 0x34208cc324080021, 0x5047165304682300, 0x794250063c330061, 0xf314089130306513, 0x1200593600976240], fw [0x76132409fb31409, 0xd821600a42030a53, 0x32002ae203098a30, 0x505a764209e83340, 0x56135009cf3040aa, 0xd20406b920504ce6, 0x302cf204044a340, 0xaae206034f31503, 0x13b1501cb31209cc, 0x315085e203071a31, 0x604da20309c43140, 0x143b5403e3313011, 0xd34009b4345051a7, 0x2006fa336022d351, 0x417b02032e26301, 0x3130600eb20607bd, 0x3150a7520606e933, 0x604e630408143600, 0x3c03230117320071, 0x2150a8760300dd3, 0x4008f73030318261, 0x6d6316096a30308, 0x6175009727200978, 0x313089821601c8a0, 0x5090430507f43600, 0x17c2040a4a23509f, 0xc313095620209593, 0x240a3f205099b330], fw [0x7bd31608f036003, 0xb63040a963600769, 0x34003a3b0204fa36, 0x88631503db2060, 0x9d225009c225045, 0x4b150a5d303044fb, 0x250a6b31307cc303, 0x4ac331087431507, 0x9736000892320672, 0x330048d313008223, 0x507d1330085b3450, 0x47720207c533003c, 0xd26107fb33005883, 0x504763140852325, 0xa253020a1e30307, 0x7931604b83030a25, 0x70200562050405b2, 0x500717400a0d3030, 0x83531507db330045, 0x131309b925103a02, 0x61015b33007a0206, 0x20f3120a0d32502, 0x30b20045a74009a6, 0x251037b315082233, 0x5082033500423300, 0x787330068f350002, 0xa2360029206081c3, 0x450364304091e225], fw [0x4962610a25b5309, 0x72a150898330049d, 0x203003d314085635, 0x93c36002923020, 0x867220012d225082, 0x3316096336004702, 0x53002c32404ceb25, 0x8ec316011823609, 0x44a0404c8b2503db, 0x205040eb3503b630, 0x602eeb5102cb3120, 0x405b24011d350082, 0x9216000731408143, 0x30a092020434316, 0x74031306e331600, 0x4130608cd31508cc, 0x3250492b25091ca2, 0x509df21500343400, 0xaad33100d82050a8, 0x321504282630aa23, 0x1300d422604f1314, 0x8b3324047936007, 0xf43030a8130300c7, 0x23600c222504e431, 0x4083a32009f36020, 0x94c2500896315080, 0x233005f334001313, 0x5057f604097f330], fw [0x468250013933009, 0xb4342019130400ca, 0x30306ecb5001e523, 0x6053626109a13140, 0x52b2530669360065, 0xb361046e31600c03, 0x1406c630401ab204, 0x64d250050f25301, 0x1d36001bd2050506, 0x33601ba2050a3524, 0xa631507023050, 0x904306097831501a, 0xb22508cb34002ee6, 0x30a74653059b313, 0x9231303e121405, 0x40b15011921504f3, 0x25304f2263058731, 0x3076d215018d2460, 0x4da3160417b500a5, 0x96540143b50097f3, 0x4004962600945325, 0x466b0505a7b5302, 0xcf205093d315032b, 0x3120171225044730, 0x4085232602a92050, 0x899226087d320092, 0x336061a20407fa2, 0x150972b250a21654], fw [0x9dd75001a13130a, 0xaca1404283120198, 0x33106a1b53017d30, 0x2018d33505b73150, 0xa9e3600916203077, 0xc361091e20600c12, 0x40263215093d316, 0x963303017533109, 0x1e2510a2e3250602, 0xb25091e205059831, 0x509b13300338b030, 0x252225024b2050a7, 0x4a040313a0500af3, 0x207d962405ac320, 0x2eeb50045ab5309, 0xfb315011421608e8, 0x25109f531505ceb1, 0x509b434009ee3150, 0x97232009e833509e, 0x73310561261055e2, 0x6206af603026a330, 0xa25b54091933001, 0x931309cc3160a31, 0x206012f604012426, 0x1ff22408f03030, 0xdb303051f206007, 0xda0200f53140417b, 0x5301ef23508cd316], fw [0x9f53160a5c25003, 0x1322409b52040609, 0xb2509ee3160071b5, 0x409fd30303492050, 0x5bd3060a61330060, 0x2b2407fb21603052, 0x3504c9b2009d7316, 0x9b9252000731506, 0x3a20405652300a0d, 0x320057c250085b34, 0x24a3060683b350, 0x1086540aad33506d, 0xa31402eb23502593, 0x200123b0502e2225, 0xaa23150417b540a, 0x2574001e831505ce, 0xb1401e134502ad22, 0x409a131606d1b050, 0x1c33030999316013, 0x130303f833003203, 0x6005bd3040468240, 0x1cd3340643b1505, 0x78315075f2030068, 0x250069731302a420, 0x502b230309732130, 0x96e36009d3303047, 0x1b0205d831502a33, 0x3009aa3300286224], fw [0xe7334056136007, 0x63b2503bf2350714, 0x2530944604091e22, 0x1070b25306adb050, 0xd1331002e20606a, 0xdb2507573030123b, 0x150466a2500a6313, 0xa9e30306e126102, 0x2030306da2630092, 0x31402db2310471b1, 0x50552b50092d2150, 0xa583160a5332606e, 0xa204007e34209982, 0x2026a3400540602, 0xc52150a4630402, 0x6d334039b3040745, 0x3120a2e326051ab5, 0x405a140471b100, 0x2ff2600479304033, 0xa204072933102353, 0x20249324093c330, 0x7a236000343450a, 0x6316002f3140783, 0x2050a3b3200a7732, 0x143643002c3250, 0x31c2060233342070, 0xf313045ab5406afb, 0x2509f731604f9224], fw [0x787336043036000, 0x7831603603130175, 0x33504412250763b2, 0xa59b3007023030, 0xe46040643a05077, 0x9315034a26000963, 0x3003533140350314, 0x42c225091d21507, 0x7625202ee604041a, 0x206041e24605e520, 0x3086620504182310, 0x5de3600323303021, 0x5750032e314038a3, 0x50013933504b4250, 0x4b63030a21a0207, 0x5b150588306015d, 0x202007a206031f31, 0x50746261078eb350, 0x60d3300313a2404c, 0x9a150a5f2050602a, 0x507d53130017336, 0x109314004e34001, 0x742160a963050048, 0x3300214654094c32, 0x1016036102fe3130, 0x3cc22500f5315039, 0xb305003a33007e13, 0x12035a221038f250], fw [0x1383160338b0104, 0x6f36005cea040402, 0x33107d9b15076936, 0x46f33003e33140, 0xa25643089b331007, 0xd602041774004d32, 0x3078c30400a2204, 0x40833006a1b0201, 0xe8316087d32403c0, 0x324066031206ecb5, 0x30874313033c2020, 0x233340078eb0200d, 0x531605de34001312, 0x26067320306afa15, 0x4c9750011733003, 0x38b04022d36104b7, 0x3030490204098735, 0x101493300215b150, 0x349206048d225048, 0xa23502c065404822, 0x50683a050740314, 0x7d7320045520300, 0x9231601a1314092e, 0x3500198335004320, 0x200fc331045f2050, 0x8353130457226018, 0xd336045b20508ee2, 0x2090231309ddb30], fw [0x11731404ad33104, 0xe636006ecb54049a, 0x3030592206046f34, 0x4ac334015b3400, 0x8963160417730058, 0x8304049d31305bd3, 0x503a365400dd350, 0x893263048d31404, 0x8c324047130202a3, 0x3350471b13047170, 0x2047631501a63160, 0x474314028d315087, 0xf253057f60501e13, 0x4003136530450303, 0x72920404de33004, 0xad35002d2215026d, 0x33506c6305019020, 0x40705b2008fc3130, 0x1703160602a14043, 0xb33404f42600454a, 0x208ec31409ed360, 0x24932506a1b5005, 0x242150520235097c, 0x360017b206029d36, 0x3b6305040c3030, 0x160314094a20405a, 0x774003f830403386, 0x540233345050e205], fw [0x93c340028d31606, 0x7235003683340904, 0x3040a0d324036031, 0x5029d30309512530, 0x7eb202045a643045, 0x4654028432409fb3, 0x1303503150531206, 0x8f3330044f65405, 0x43314061d205057b, 0x3300259326037c23, 0x107bf20600593500, 0x51e303033e32503e, 0x6202032e31309cc3, 0x140540603023d316, 0x5fa204037436004, 0x17643095db350901, 0x2520960221012425, 0x5e422504056530, 0x5ef34000832050a7, 0xc203022d31402fe3, 0x1405f336004f1315, 0x255226092e36008, 0x1c34002f333104e4, 0x315027032004de34, 0x202eb31505b62030, 0x6ea205003c23002c, 0x420404c9720093c3, 0x5009783140858304], fw [0x63d2320a0d32609, 0x2e30405f73030007, 0x31308902040a0531, 0x6064230607057500, 0x3193600a59b35098, 0x835009b0b1503543, 0x3005ef3450aa2314, 0x93025006dc22608, 0x6d20400fc3600a1d, 0x20405b7205047165, 0x403e3315033d3500, 0x349226018d330018, 0x2205011d3300a482, 0x3007e34003cc315, 0x6aa2250a21b150a, 0x6b31403c032506af, 0x60402d4360011320, 0x3041735009aa3360, 0x9b326304b834009a, 0x1315040ea25030b3, 0x30030a320082db50, 0x405a04059b31403, 0x2031309f3b150a85, 0x2030578302058731, 0x4066520304926540, 0x65f23502c071309f, 0xc3040653235027d2, 0x510069350091cb05], fw [0x9ed3040a74b1404, 0xe4313079422406a1, 0x30204de34500a631, 0x4045623003ce3160, 0x6a170205ce65303c, 0x431606c6360082db, 0x10702306095da05, 0x4fd34004ac33502, 0x9720506953340a5c, 0x260076022605a7b5, 0x2048d315040e7500, 0x87d31003db226094, 0x7230047631307e93, 0x409f36030131304, 0x35a206037b31602, 0x1b33004c9b2504de, 0x3400a5c2620aacb2, 0x5035a205068f3600, 0x3e03300451314072, 0xe225034a25103743, 0x3002f3130468260, 0x46f350043b33506, 0x7234007192350a5b, 0x3200a87b25089331, 0x2071324605de3030, 0x490a040a2d25209d, 0xdb350746205098a3, 0x60a74b150687301], fw [0x28b351047331605, 0xd9306081a205027d, 0x205017a206048530, 0x3081723507453130, 0x812235060d250008, 0x2316081e35003136, 0x2405a7b54046c250, 0x495330007f26100, 0xff304050423005ce, 0x6420543315072933, 0x404c9320087e3040, 0x4373160989312071, 0x5315042a33600592, 0x61070f31405f3330, 0x5a7643070572002, 0xbc360049625007d8, 0x20507d9224057e20, 0x606723600aacb240, 0x4025207cb23500f, 0x531307c42350972b, 0x20040731600e7331, 0x2e261047175004, 0x1730207a9235018e, 0x360018436106d631, 0x406bb30207133300, 0x4b83500599250041, 0x770206b53030a142, 0x50006936004c4204], fw [0x44, 0xa350065136008462, 0x15084323607fe221, 0x59b315059831401, 0x2fb1507192610a25, 0xb020552b01058731, 0x5070634008312060, 0xb22610750303044, 0xa360068f304057b3, 0x3500923150108b25]]
def PTl6 : List ℕ := [fw [0x4023050378b6204, 0xc9b60043936001ad, 0x35003e66650006b2, 0x4033f33503e46610, 0x2b640372b6502b, 0x526205a0b160120b, 0x1403b1b600433605, 0x37240006271403, 0x74305035336002f7, 0xb60024837000c6b2, 0x6059ab1601893030, 0x35e351061eb62033, 0x335036aa050336e, 0x32006bb2605b0307, 0x3b307034864003, 0x6120603402700166, 0x70301a6270049126, 0xa62600062b250, 0x5ac3050378624027, 0x460300f750500743, 0x402ab3270161330, 0x235240037265405, 0x3ba26019c271057f, 0xb360282b01011d34, 0x32f305027fb610, 0xc366004c9702034, 0xcb16002d20400e23, 0x12045d307004af54], fw [0x9071500b227000, 0xf7b150617203047c, 0x324002eb62011d36, 0x2cb1503ff6640, 0x56c3710314250047, 0x531201b830502203, 0x304f32040336105, 0xb020703ffb0200, 0xebb1603ffb06035b, 0x315050e31500ff22, 0x105b2232013cb640, 0x4ec2600020b1501f, 0x1b60033225004ed2, 0x505de3050378b60, 0x35332504cc30400, 0x552610508306013a, 0xb6304eb2210336e1, 0x3036927005bbb160, 0x1c3751056c361033, 0x610203af36004fe3, 0x50035305013e350, 0x21d30200b227203, 0xed65404f43020392, 0x3060074360034531, 0x600b027104b92600, 0x336404009c20400e, 0x92700130b62055e6, 0x24060ae1501ae340], fw [0x49120401a330504, 0xa3314032db01045e, 0x37002fa26100e320, 0x403ff75101582070, 0x3c570305eb340031, 0x8227031370200b17, 0x35012825000f7e04, 0x32e227007800005, 0xefb26038734601aa, 0x6040336f04004fb2, 0x503c5b6200656500, 0x2dcb6101da314053, 0x7320005a370052b3, 0x600409304004cb62, 0x15bb2400a625006, 0x636004953150147, 0x3700421226008a30, 0x5053930603893040, 0x412664041066405e, 0x6b2605e03050412b, 0x12021330505e1b65, 0x5fb303034e30406, 0xa10001cf31500e8, 0x3700252350026826, 0x588a0500f03030, 0x24d20602e7316059, 0x830600e63700146b, 0x1404d62600017340], fw [0x2f8203050130400, 0x7ab6401c360304bd, 0x3140280306048831, 0x60078b63025c3400, 0x17530302f7b6104e, 0x337003a934004093, 0x602d520202f6b01, 0xff326033437002, 0x8030705783610336, 0xf05004af0101a625, 0x4d24002123400, 0x1837003ba370031, 0x7316013e36000f93, 0x2603702600558304, 0x7b26000ff27100, 0x626130083314042f, 0x65205fe30503bd26, 0x10211751044d3400, 0x4992060062b14017, 0x3b64030f317011f2, 0x601b7370039b316, 0x4a8313061eb6105, 0xffb26020c260005d, 0xb6400f326100b020, 0x600633600192b600, 0x61230504a533405a, 0x2260033820701736, 0x2303d33600202b60], fw [0x2db360052323004, 0x5a6640006b260235, 0x230012c316041265, 0x30090b150002b650, 0x5013600162340041, 0x65305f2260042f7, 0x4100f7e01056d303, 0xf7b14021830304, 0xa1261057837104d2, 0x314036d207016b35, 0x20b26000e43600, 0x1282610156703058, 0x8b41004ab50044e6, 0x54061e6040502220, 0xebb1500f030403, 0x2ca020573306055a, 0x226044eb63055922, 0x50192b6101192710, 0x37730403c634603c, 0x4346037275005fd3, 0x7003ad20601e8203, 0x118271037160502, 0x4e643034e36003de, 0x2020451360003723, 0x26433000662600, 0x444b2303f3207043, 0xfb6203ff653013e3, 0x7003b53240215260], fw [0x1835004c036001, 0x4b261002eb650336, 0xf52060af0503b330, 0x20148273002d2050, 0x2cb16033f37003f, 0x333102e320703472, 0x60012430400b1b35, 0x42f64301c3b6204, 0xf3a040006650057f, 0x730048e202052160, 0x403472510092a060, 0xaf2040102340041, 0x2b15039e60604d53, 0x600282653051f750, 0x410b25048424002, 0x4e7510020b160608, 0x230050435001cd36, 0x57620603a93600, 0x241206009d350019, 0x832301f6350033a3, 0x6043f75102dcb60, 0xe131701afb2405, 0x1da02031d206060a, 0x1030405b16029462, 0x50431715026c6530, 0x51020602ca370022, 0x5370005d20300483, 0x700405a06021e360], fw [0x5b6236024e65002, 0x82761045320300ac, 0x230027f75105b030, 0x502a6220004fb260, 0x8f2070407325016, 0x7262040b3020433b, 0x26049cb6205ac304, 0x38350004cb6501, 0xe6b6405153040123, 0x360037f31703cc60, 0x600e924001c3b600, 0x431b150119305006, 0xbb30042fb6400633, 0x500348b610444654, 0x590260033223005, 0x5920603c5b02059f, 0x205043f65300ec25, 0x33f36001783050, 0x5952030577260012, 0x2350039230405eb3, 0x3003112600550360, 0x1d207033650302, 0x9466305a7606014f, 0x2710249305059b20, 0x5050531502433040, 0x583204018c203053, 0xb73005a060400ed7, 0x60007037005a4260], fw [0x559204050e31600, 0xf4b6404c822601f3, 0x313017a35005fc25, 0x78b650211b630, 0x1cd3700500314045, 0xab250534227014f2, 0x7002c32300080340, 0x399262050830305, 0xcb37003ffb040121, 0x2500207b02016726, 0x378b6102a62700, 0x4fe3060439370020, 0x2b630065b26053b7, 0x4017b27200ea370, 0xaf2050062b1605, 0x31503e76060048, 0x36000af203041837, 0x374370005db650, 0x623304005e320045, 0xb30203db33102426, 0x40444b250124307, 0x200370043fb6502, 0x5c32000a732004d4, 0xb60052e313016134, 0x41231401f1b640, 0x45a6530453270036, 0x2302017026305222, 0x60049b760054d305], fw [0x57234501d620201, 0x20b150483b2501c3, 0x723049c65305fb30, 0x4027536005cb3040, 0x48570301ae262053, 0x930702b526005e03, 0x3010235000f7a05, 0x563703001f26005, 0x1f7400092b1603c8, 0x26102123310090b1, 0x6002c714028e3500, 0x54a26003f034004d, 0x4653004d23005d63, 0x2045237000eba06, 0x309340020b20402, 0xc327000cdb6001e3, 0x22004d4b62019927, 0x300f030500833150, 0x2dc65305ea205057, 0xf330055c315005a3, 0x400522251059d260, 0x27fb60046335102, 0xe3206007036004c9, 0x65405662610336e0, 0x4000d36004c9b610, 0x49c751008a30303b, 0x8317060af0302052, 0x7007d360007ab65], fw [0xc3b2601dc31500, 0x6271304d5304047c, 0x32502f6b04000a23, 0x38430404f73400, 0x1ab30505ac37005d, 0x8370062120503ef2, 0x5101c42070620226, 0x51620604a520602, 0x1236000cf3050445, 0x2600039230055830, 0x7024eb6204d47410, 0x392305049cb65061, 0x2303028030305fe3, 0x3058b704013ab64, 0x1c530505d834000, 0xec23000b1b360196, 0x230024c2500062a0, 0x505e927001783060, 0x80350032e340040, 0xa207047735004f3b, 0x6202f66530190340, 0x521b6001cb36001, 0x30b6400af260060a, 0xf1500f7e15047c26, 0x4f736001bf2610, 0x22231404d2360012, 0x9b61027237001992, 0x704e9b630606225], fw [0x58030201ad36002, 0x3525000f7500060a, 0x1040282b0204c030, 0x4027fb6303d73020, 0x13cb0202a6250003, 0xb3050121240057b2, 0x61015bb250495316, 0x53e226029db6002, 0x74b6102ca36004dd, 0x250052a350015233, 0x5136101a33040, 0x400251008036002f, 0x77510090624026cb, 0x62034262502f6761, 0x14eb24039635004, 0xea25005733070199, 0x206021e37002e836, 0x105216520336f120, 0x48425004be37004b, 0x5b6500cb350051f6, 0x5405c326000c8b65, 0x7430500c6b1602, 0x64b340521b6302e8, 0x340051a664050137, 0x4e9751014e6500, 0x31d20400f7e03051, 0xfb61041a2060282b, 0x40146b15025d350], fw [0x60af4304bd33004, 0xbd315029a65004e9, 0xb6500ea3300129b6, 0x4d937005ff7500, 0x4123603eda4105a, 0x3251011937002473, 0x70043131605e1702, 0x297b24004a74003, 0x22303009c2500294, 0xb140453240036a60, 0x5008037000513710, 0x4c326100fe320033, 0x6e53034023004f36, 0x530173b650429317, 0x29760401f160304, 0xa831501182700090, 0x714013e340006c25, 0x1c420604d4b640, 0x1b3204014a360033, 0x6e1401ab30704a53, 0x3501553510319271, 0xcd715026236003, 0xffb01060ae430348, 0xb6005de370041b20, 0x301f637004a33150, 0x44336004e9654027, 0x4b60003836004322, 0x2702062610588251], fw [0x49c604015c37005, 0x7f66502413260336, 0x4000348751024626, 0x1051f36001f16040, 0x4f73500130b65059, 0x4b2002c0b61051aa, 0x5019eb250378623, 0x612370042fb6106, 0x833402a7304043f, 0xb6003f5360023b26, 0x3010b25005333600, 0x120b1604d2315044, 0xeb60002ea5202663, 0x70002d206052c250, 0x13cb60004626005, 0xba3600264b26026c, 0x60405da350007a60, 0x305887040192b650, 0x378605017966001a, 0x3306029431305d83, 0x50051a651028a605, 0x2ddb0604f3b6504, 0x4a7030074370055e, 0x665022c27305b226, 0x205fb370004b2060, 0x31e207028c324050, 0x4360004b216042d2, 0x1303dc36000af270], fw [0x384360001734200, 0xca360009071301dc, 0xb14045e360035636, 0x14eb2603293700, 0x60ae020331603029, 0xda020336e520336f, 0x53031aa5104e3340, 0x264730035430501, 0x60360060a4050020, 0x604050531605b435, 0x33f30400383700, 0x4a104053bb36060, 0xf20601c5370047a3, 0x1201ab304044eb61, 0x2dcb64015731505, 0xb43040418330061e, 0x713060af0204fc36, 0x3f825001c3b640, 0x4b460501cd350059, 0xa66404bd35004bc3, 0x51059cb23043fb61, 0x2cdb13013bb2605, 0x26b26013ab650502, 0x2700588b3100f7f0, 0x2029335005f52020, 0x33650404fb260058, 0x866403cf20601433, 0x60033a304051db16], fw [0x399260057d34000, 0xcd7500202a510202, 0xa4100e9260006b73, 0xc660403bd2710, 0x317616015c350003, 0x9331058865301542, 0x60053837104d2370, 0x3731404be30404, 0x2306034d6040189, 0x30500ea340040230, 0x7037430405da3040, 0xb1730029326101a, 0x6240002c314052e3, 0x1501f1b65051a704, 0x5cfb6103b160504, 0xbb2270370205004a, 0xe5001de304009d36, 0x31ab5105e22500, 0x543261001020603a, 0x9370008226002f7b, 0x63049e2600021315, 0x4a500026920303, 0x19251052a3040313, 0xb60033650001e6b6, 0x2014c30404b22600, 0x156b260482251060, 0xae5404f737002f76, 0x205b4370027b271], fw [0x9a37104a920601, 0xd8371044d350059a, 0xb15025e26003a624, 0x6016640294b060, 0x336f5401b830605f, 0xf6640531202055c3, 0x13059aa050058314, 0xf0306007226000, 0x1830402b626104c7, 0x317025d340004833, 0x146a0602653060, 0x2ab32604e130401c, 0x2260049cb6100152, 0x6102af2610405625, 0x5ef664020035004, 0xe1305021636000f7, 0xf030049334032f30, 0x40211b6400c72250, 0xc31601e6604059, 0xc66405cb36000332, 0x270313b610178370, 0x20b250020db1502, 0x6473505eab130350, 0x36001e6b60022530, 0x5004031503402600, 0x49831605eb350020, 0x7b1505e16530336f, 0x420202b64047c270], fw [0x2f936000a734002, 0x5462502e77160412, 0x6520103235004626, 0x100e636005bbb150, 0xa836003edb6001e, 0xb30044c20500fe2, 0x1505ca3400002a30, 0x52c313053b76003, 0x48b6201736240336, 0x40205bba2505cf65, 0x4042fb6000f7f150, 0x3f4340004830501b, 0x320501afb2603a62, 0x7001cf31602a9304, 0x5743710342b6404, 0x8d27000ef2050336, 0x5050173b60057234, 0x6029471505e12400, 0x3b30604c8207018, 0x340005e30302473, 0x5019eb2602cc340, 0x6d345060a65300, 0x6a345019622103ff, 0x65204cd37000f226, 0x4c8261022bb150, 0xa83040062313049, 0xf34004c8206033f3, 0x50059cb260532220], fw [0x5e6b25002066501, 0xe6b6504893400148, 0x20602a9307006261, 0x40378b6405e1b640, 0x4e9b610289202002, 0xb130264b3504e13, 0x702f6262006c251, 0x2ab221012422603, 0x72b64004af030123, 0x22501dcb1602f226, 0x3004a50501803700, 0x53b330045e304045, 0x725005b030300703, 0x5024f35000be307, 0x317b26036924005, 0xcfb6502c530503ff, 0x761051f303034531, 0x401d2b2605ea6640, 0x13070302a8350009, 0x3140006664044d3, 0x7004d4b610002654, 0xb1330026630605, 0xeb3700006b23033d, 0x3700336e12051f70, 0x30180360027c2600, 0xc4206012072304e, 0xa251008832500483, 0x4012430501c3b65], fw [0x39d32003e4a5106, 0xaf1400f637105ff, 0xb25028a604053e31, 0x7004ae0200872510, 0x601a0500c4204004, 0xaf020575606015b6, 0x500313500237250, 0x36926000f710402, 0xee603021237005c1, 0x3150170361021635, 0x1f9b26027fb640, 0x3a935002f226105e, 0x83700444653050d6, 0x6009a3510522252, 0x23d204043f65201, 0x30b6000a320202a6, 0x240002e65201f1b6, 0x2031771605efb250, 0x51ab41002c665027, 0x4b64057d350051a2, 0x5105d83600336b15, 0x137225002eb6304, 0xf3b61002cb0205ea, 0xb1605b6340061eb6, 0x26cb6402203700, 0x355360050b261013, 0x220605eaa05032cb, 0x16035b3130070304], fw [0x60a403005d65403, 0x726130314260039b, 0x31402af204005db6, 0x10156b0100d73150, 0x16136004d464003e, 0x4b51002e74101703, 0x7104e9b60054a261, 0x4d9340035637003, 0xf0370029db6401a9, 0x304037737002c325, 0x31d20502582040, 0x317615004f665052, 0x1b610254b600297b, 0x250588b5102af250, 0x3a4b62001726000, 0x4c65202e6b60004f, 0xb230294b15026736, 0x14d225044e6030, 0x211b65014c232041, 0x4304042f75104262, 0x600bb22700e9250, 0x484260031731502, 0xdb1603773050582, 0x2600035304014622, 0x5060aa040207b160, 0x16820602c5307039, 0x636000cf37003142, 0x62030f3160202b65], fw [0x1f636005f035003, 0xd126006233050242, 0xb160161350032cb1, 0x5052324000ed7500, 0x317714023ab26016, 0x7203043d3700336e, 0x420588b610511302, 0x328250009c26002, 0xc0b6202af2600569, 0x25102a930301ae36, 0x6083350274a030, 0x4193030588703028, 0x304026cb60009d3, 0x4000ea3500439304, 0x1b8330007a65405, 0x1aa4101742250220, 0x3600173205007865, 0x30006b2502352600, 0x57f70402a737000a, 0xa7030317b2503a47, 0x30078b61049cb60, 0x578351044e75103, 0x34350022bb160225, 0x3060166b6004b320, 0x6060ae0301dca250, 0x6266400e231305b, 0x63600140270021e3, 0x5004f603000a270], fw [0x4ab540336f1303, 0xffb0504c82210062, 0x65304f7330037736, 0x384271034cb060, 0x2e6b61060af0400f, 0x307052160303c82, 0x6005df2070129704, 0x3b737103c970302, 0x64b36033b260060a, 0x10502a6230012c31, 0x400f740500442070, 0x1aa6050248360037, 0x204007874002c72, 0x60060ae130574361, 0x2c530401ae37002, 0xdcb62034e3500062, 0x7150343304046425, 0x47734001942260, 0x23f260008a304002, 0xeb64019323201922, 0x2502d3b61058bb02, 0x90665024733000, 0xc97030240232024e, 0xb6504a9204024730, 0x6060a40402cdb140, 0x49c6520189304049, 0x12700090b1303edb, 0x6104223600336b14], fw [0x40732303b027104, 0x3161601cf314054d, 0x30404c327102f935, 0x3933505e1b600, 0x3e4b2603a8261003, 0x7315006bb3605b43, 0x6001f97030146a25, 0x2e93500065b2504, 0xd464202e7a0600c8, 0xb6203433070062b1, 0x505b0304013c3020, 0x4f360400ec22002c, 0x3240011420202a5b, 0x6000672070112205, 0x5da36005ac30600, 0x6337001cd34004bd, 0x370044c206027023, 0x20412b1304bc3710, 0x13c70205c1317041, 0xb23027fb6503d5b, 0x1605b226300a8370, 0x45e350007864202, 0xf7b6402f6b0201b8, 0x304008a306017622, 0x1004ae5400372600, 0x3192410274b6505b, 0xb31600f7e5400b16, 0x6500173450266304], fw [0x207050224003, 0x12a060092b1500f4, 0xb6104d475100c874, 0x104ee37103dd2710, 0x38430502d3b60044, 0x4b2404e9621004a1, 0x4a4040193230, 0x17b270018033004, 0x3fb6304fb23002e3, 0x31204c7226005831, 0x505bf36005de3060, 0x62230202f6b0604f, 0x365205a3250031ab, 0x6102db370009d370, 0x3f6a06024122104, 0x5f605000b25001b3, 0x206004933500f7e0, 0x50317b1404e96530, 0x42fb63019536005b, 0xf37002c72200313b, 0x64006d34001de232, 0x29db65041231201, 0xee2600040316023a, 0x703034025000ee23, 0x124306060d2070, 0x78b6405df327055, 0xea020297b2601d32, 0x6049f36004aa206], fw [0x168207004a40501, 0x9626001206650198, 0x324017a360034330, 0x301da37105322300, 0x409370008832603e, 0xda51055920500a62, 0x4002b43600192a25, 0x337a0600c864303, 0xf8262034cb0201a3, 0x370009a361021337, 0x2cdb160348b630, 0x419370001e227015, 0xc30404cc36005fb3, 0x6004ae400336100, 0x51f76001a734004, 0x12b0604fb2700484, 0x2300342b65045ab2, 0x301c530601823250, 0x1212200264734026, 0x5304035630401482, 0x7057d370004d250, 0x17b345004d26002, 0xb5221044c2040189, 0x370006d34603e426, 0x1006a342044eb620, 0x19623201fe214052, 0x4340001b60500623, 0x140173a050206350], fw [0x25475000f465205, 0x723400096203006b, 0x7600543271039230, 0x7050135002f7b650, 0x489350059c605055, 0x4240002131700eba, 0x2021330400a7346, 0x5fd30603f230200, 0x9b250004c703044a, 0x7600225304060a50, 0x3013a6540378b650, 0x13cb630521751018, 0x431505322700282b, 0x301af66000c8b60, 0x103260021e30403, 0xd5603013ab6201e0, 0x730015f20303a4b6, 0xcdb6503e6b030, 0x2e7b1602db350013, 0x6360029471406233, 0x700202a30034da26, 0xc8b64051ab6101, 0xfb20016b36003ca, 0x35000ca30503e4b2, 0x501306540431b260, 0x6123060319231034, 0x725000903150336e, 0x15031ab6004e3360], fw [0x412b05033a30500, 0x5a36001692060435, 0x2630496207045a76, 0x2fb34001e07040, 0x3a4b640434273031, 0x7b16033227002473, 0x401642270365204, 0x4313150313b6500, 0x6b3300312b160218, 0x370049531400f4b6, 0x5024f360009e2600, 0x2cda05045a750044, 0xc2070233260056e2, 0x30042f2520429316, 0x13b750014e66405, 0x54270005e34000f7, 0xf1403b7315021834, 0xd926004bd3400, 0x4bc341025c303005, 0xda0305e834004213, 0x1604d7360049cb63, 0x4ae03024930405, 0x1020503402400246, 0x2600130620043171, 0x600b234202482360, 0x59830701c2250018, 0x431400b1335047c3, 0x2304c32510522250], fw [0x24337000ce20203, 0xd3350000a25000b9, 0x3510431b25035430, 0x604bd313013c6540, 0x28c236050223001d, 0x8315041834002f76, 0x3012a3700266305, 0x4fb250024335003, 0x37b1602742030062, 0x316056372002e7a2, 0x5059c66300e23140, 0x331b1604c9b63020, 0x340028021603c5b, 0x610412714020da02, 0x161370027920603, 0x2db260173b630058, 0x317002eb6104a831, 0x400f636101f33140, 0x264b30056e27000d, 0x7316032f36002f6b, 0x5051d2020442261, 0x4a5331058865100, 0x762260063304025d, 0x36003b1b6104a331, 0x30282b0501092060, 0x431615007120701a, 0xb306026823201a22, 0x51049d3120477360], fw [0x336103022630305, 0xcb3050146b1605cf, 0x65100e3260011732, 0x4019e66500842310, 0x53226002c5306038, 0x4370015b66403563, 0x5047f2620018360, 0x17830404f3b6305, 0xea60500f740401d6, 0x20403edb64060836, 0x4d2313007b2610, 0x222315013cb65012, 0x12700129b0202a12, 0x21004f604013bb25, 0x4d233004e9b6401, 0x23700162360034d, 0xb1603e6b15029471, 0x300f74000348b650, 0x54d3060372b60002, 0xe640014666403a62, 0x30020fb60029b225, 0x4bd36001d831402, 0xfb370045f6040578, 0x34104bc361049f35, 0xb24002123340, 0xb22600294225040, 0x930502a93050336e, 0x100f1342006a340], fw [0x54d30705cfb6004, 0x7030302e83700569, 0x25002d92050412b1, 0x405b03060410b240, 0x1ae3300278340032, 0xd703050531404cc3, 0x70052325002c0703, 0xf4b60055426002, 0x4d3310220304013a, 0x603024026102a561, 0x30521b6404ee3610, 0x504304057d360051, 0x2040336a0401c36, 0x54051fb6205ea663, 0x405b15032f37001, 0x5bb26060a40004d9, 0x36001c3b63041930, 0x403c5b60032ca050, 0x3cd204045c260020, 0x8251043820402493, 0x7000f13400490261, 0xf7105014eb2501, 0x2c3150085316051f, 0xb0300a7303048d27, 0x1048c23105432510, 0x336f030078b60011, 0xd33003e4a0602183, 0x50005a3500119331], fw [0xf7f04020265405, 0x7fb3004002500491, 0x20303c9b26040230, 0x401af65405d83030, 0x353070202b6101d, 0x6203030936003fe2, 0x705de3040433b25, 0x5bf30405a760503, 0xb731603cd2020101, 0x340015c325024830, 0x5035e37101cc2030, 0x1553710147360051, 0xd60201f1625060ae, 0x530180350042fb62, 0x3b160401e670305, 0xd9260052e31403b1, 0xb6200ff207011660, 0x501f1b63060ae140, 0x43d305011d350039, 0x9221045726003a4b, 0x65035e361056e260, 0x1e6652026433403, 0xca3700207604005a, 0x33001e6b61024336, 0x2e020401dc6640, 0x3e5207025c34503d, 0xc37005ff760044d3, 0x60022030504a9205], fw [0x33160402a570302, 0x7026203dc350031e, 0x236031d22503edb6, 0x500f926105fe3600, 0x3ffb03013434004c, 0x522104d9350045ab, 0x2403e6b16032e360, 0x20f703055c31402, 0x3020605fb30500ff, 0x32705ba350055320, 0x201afb2503a62600, 0x17b342031a75004e, 0xc262038037104693, 0x15013c7500147340, 0x2a7350044eb6402, 0x11b32061e6050294, 0xa2501dc715029431, 0x4051ab260431a060, 0x40c20300c8b61021, 0x16540006653027d2, 0x26020d66503d5b26, 0x3d4b26048831702, 0x11b6205e1640028c, 0x32500cf30600ca37, 0x43fb6402772270, 0x202b310207665024, 0x8304055eb1405e03, 0x60052326002ff203], fw [0x13cb010410b2605, 0x98304045325002c0, 0xb600349226051aa6, 0x1052f26102f93700, 0x5bf3500037270060, 0xaf53051020301b73, 0x310020762024eb63, 0x484270034d60503, 0x422250374360006b, 0xb2001e0b3601a434, 0x6004af4002b62500, 0x102360033a30303f, 0x435001dcb150264b, 0x2001e0a2600b1b20, 0x12c317060a50001, 0xdca0502b527000f7, 0x1000336f15049f37, 0xa627005b63500, 0x59cb240612304020, 0x8250019832503427, 0x302b53420588a51, 0x343305033436006, 0xa50404d234003e0, 0x20701a6260002e64, 0x30235270012a3040, 0x21336001f220500d, 0x927002f6a62022b6, 0x65024f34002ab324], fw [0x170351002c60405, 0x5c27304cc3050102, 0x330051ab5104be36, 0x33610405b63700, 0x5c131402ee723013, 0xab6101e5316027fb, 0x62024e74102fc360, 0x4f92020431b1604, 0x2fb650588b260274, 0x6540193260021637, 0x2a132004fd3600, 0x2483300078641030, 0x9350013120301c53, 0x4036a2050266303, 0x44c203051ab2505, 0x2327005cfb6402b5, 0x26102fb330026cb6, 0x304ce2600336e050, 0x26466505da370035, 0xc206041930602ab2, 0x61049cb640164340, 0x354304050e31404, 0x2734004e972401c7, 0x37102a930602dca0, 0x2002e75102d37020, 0x2803050168227050, 0x83050342b6000383, 0x400412b1603a6250], fw [0x4d4b63007875002, 0xa3120336f430578, 0x2630155361029d65, 0x4036923004273500, 0x24e642050226000a, 0xab01035334002db3, 0x30399235026c751, 0x52a370044eb6502, 0x4f37004c03700169, 0x26303ab360029766, 0x5004a50401573160, 0x4fb24005f225001f, 0x6340043d33004862, 0x60000b260050e317, 0x218360048e20404, 0x3d30604c9b640212, 0x35000ea360032e35, 0x38d2360444b260, 0x294b130568250005, 0x4260002eb60060ae, 0x5056926300c7360, 0x50830702db30401, 0xf3315056626302f6, 0xb0303b020604fe30, 0x704382050282b060, 0x5eab140336e43053, 0x9305037d20602826, 0x6402b6260027f654], fw [0x2b63000a26004, 0x9831500372500427, 0x36005e0370018930, 0x601ff20601d52070, 0x307360053225005b, 0xb71605cc22001ae3, 0x500582270028f250, 0x57330504f3b6403, 0x333150173b6101e0, 0x76006083310254b6, 0x50412713052a3600, 0x24a203046931605e, 0x8360026c65203c02, 0x250222313024eb64, 0x1ad340053333101, 0xc4227033a37004d5, 0x30500e9230060a50, 0x504e9b6201623700, 0x1a4207017620701b, 0xe207004a400045fb, 0x2604773700282751, 0x119304021233505, 0x1fb6003533700582, 0x272045ab2602ab20, 0x600c420505583060, 0x1742610491250017, 0x6206039f22601927, 0x3057c261060af54], fw [0x5b826005d523100, 0x2cb140601a020335, 0x31400fa370016235, 0x42737004be3500, 0x601b16049bb26035, 0xb314033640505fe3, 0x7003093700336e02, 0x9a314031761402, 0x4d33505c13160554, 0x23003e9236050830, 0x404662600020b140, 0x521b620353324051, 0xfb6403f436004fe3, 0x400f7e020294664, 0x2dcb630336f0202, 0x4132501e03300504, 0x370057434102cd66, 0x4048936004732070, 0x588b250616370026, 0xcb65033e30303453, 0x15035437005b8262, 0x4633410485b2603, 0x42a250483b2603b7, 0x31400b9371048366, 0x4e8a0605432410, 0x52f26000c8642060, 0xae0104e9750033f3, 0x3105b82300282652], fw [0x1b7230050225002, 0xa5b6503e4a610539, 0x304004af50011c37, 0x1c3b6102dc7510, 0xf4703004cb6101c, 0x7361041b37104052, 0x2501cf31704c0305, 0x32e37000f7e1402, 0x54725034330602f7, 0x65402f6662013d36, 0x2de20204633710, 0x410650036e30302f, 0x7b6205e1a40056e2, 0x5003972030372703, 0x1c302002131402, 0x6433502f93400539, 0x30302a7360035335, 0x5cf70300f46510, 0xc87510453260029, 0x4b16004a1050336e, 0x54042f64005df271, 0x336e0300a835000, 0xec2400588a31025c, 0x346005db6004d537, 0x5db26301b83070, 0x463361015c360060, 0xab1500a531402653, 0x50079370025d370], fw [0x6f207022b72304, 0x89370011d37005f8, 0x3020078b62039923, 0x3cb317060f3160, 0x5583050430360017, 0xb26002f675102dc6, 0x5401466250294315, 0x2c0b6502a626004, 0xb1360019e60402ca, 0x3400317664034e37, 0x31365404d4b650, 0x4127120563b6102a, 0x2203021630400cd6, 0x150062b130121230, 0x4d2350012826002, 0x8c326041e22502cd, 0x653039b315055eb1, 0x5005db6300403140, 0xa236000ca30403c, 0x6340036925005e83, 0x5000cf3040500371, 0x41321504c9b6502, 0xba30705fd305009b, 0x2600062616024eb6, 0x33650202e83300, 0x373130444660038, 0x734500f837100ec2, 0x70004fb2402c0651], fw [0x399261060ae0402, 0x2a25103e6a020211, 0xb6100aab06059cb2, 0x503c4207059ab140, 0x3a82600090b14025, 0x7a06060ab140342b, 0x6102b53450441205, 0x2f665400b1b3003, 0x1aa61026823000f7, 0x50402c3260004cb6, 0x9062301193600, 0x57330400f631402d, 0xcb6505743510601b, 0x150439236058bb61, 0x2ab3250588a6103, 0x366530588a4100a6, 0x23003f4370051aa5, 0x103c4345057fb350, 0x2d3b6500c660300c, 0x360013c653013ab, 0x6002cdb150101227, 0x32c664041930505, 0xd220201f1b61047f, 0x26003d560404e8b1, 0x6055422002d23070, 0x53224000e3205021, 0x1b60059830500f92, 0x604e972303b5323], fw [0x4f3b6005fd30401, 0x1326005eb360003c, 0x273019262505e030, 0x403ca36004883150, 0x46b2360522221043, 0x820600c9b0600453, 0x70060af13056e240, 0x332240024126100, 0x72230020036003a0, 0x2700062b26027234, 0x2cf31600273120, 0x426203002e252027, 0xb20702cc34605203, 0x15009031303e4b61, 0x3b0207042fa5204, 0xb57500521b650021, 0x316043d30401d836, 0x1000a24003f82600, 0x13a751051fb65016, 0x9203041437000883, 0x2400fe3500241327, 0x30165000ee32000, 0x21273001f26102ee, 0xb1603ca340013b76, 0x34865303177150, 0x2e7b15053bb30041, 0x435002e6b6501736, 0x504823500554250], fw [0x5efb2400b936103, 0x3226004d3320003b, 0x3040270263005831, 0x605eab1504952260, 0x2ca3500090b06041, 0x23130336f1400f7f, 0x502653700270206, 0x29b206049221402, 0x7b32705fe304024e, 0xb6102f5346040732, 0x405e1b63031ab650, 0x3dc303026b370055, 0x8303005d60304693, 0x140405a25038d207, 0x439330006271600, 0x512630336f3205bb, 0xa0600c8b63033664, 0x20317b1506233060, 0x353060563b6004e, 0x13060317a0500ec2, 0x6004e335005e6650, 0x5cfb62024930604, 0x7d20601263500243, 0x3300439350034874, 0x102a575003dc3040, 0x32c6530510270026, 0xa303037e30201152, 0x203042070378b63], fw [0x348b64048b270, 0x33640300b1b2600, 0x39360031731401cb, 0x35004a420400f4b6, 0x2041436001473500, 0x26330200f7f5400d, 0x731402d3750026cb, 0x6101a62300176226, 0x30f31504da22105, 0xffb2401212600334, 0x34005cd206013437, 0x8a37001ad3700, 0x6261503a4654031, 0x9261054636000c86, 0x50041730303a4b61, 0x4a1225004d27000, 0x20603000c317058b, 0xb6005ef650007226, 0x2027020700623150, 0x157314029d703049, 0xa2360499225055eb, 0x16006c2630348642]]
def PTl7 : List ℕ := [fw [0x2f662000c10600, 0x34a60002fb710031, 0xe16002bb64003150, 0x3001de0200315010, 0x45b760001a70000, 0x2b750001b75002eb, 0x700044a40000ae04, 0x5f64000f34000, 0x3af050038b600044, 0xb71000f761002210, 0x50037606003cb700, 0xb63000b770000, 0xbb240033b5000214, 0x6000fb700021b60, 0x10b500029b2600, 0x1df06002e6750043, 0xb1600192510031e6, 0x5001de130031e320, 0x42b720007603002, 0x2f020028b7500384, 0x5e420005f51, 0x4ab750009b7200, 0x19a60001ab050048, 0xb30000e100003cb2, 0xa10100314060, 0xb340001bb30000, 0x8b73002110500387, 0x200051010022f64], fw [0x34a10004164000, 0x33a4000336610046, 0xb400022702001d50, 0x40005000000db740, 0x326250025f03002, 0x8a7000036070021f, 0x42001df630022e61, 0x43f06000540000, 0x31e62000fb300031, 0x6640031e420036b6, 0x106250006f020, 0x391000047305002, 0x5f060038e300031b, 0x120048b760047b27, 0x25401003067500, 0x1435000356400044, 0xb600014a700046b2, 0x70030b230040b600, 0x25e050034650000, 0x16040043104001eb, 0x60000f7500006f15, 0xb3600025f0400, 0x81000023250003a, 0xf60003a204003140, 0x20021e63000a5000, 0xbb300024606003, 0x6b70002510600224, 0x6003ae52001bb71], fw [0xfb74003060700, 0x20b600002b760001, 0xb720035653000b74, 0x22f51001de050, 0x35b610039703003, 0x1f1600346640031f, 0x4300316530043f04, 0x18b500000b6500, 0x22e40003af540034, 0xb720029207004010, 0x10a7000306640, 0xb1000046770003, 0x9b60002fb7500215, 0x4001fe500014651, 0x3da50001ff0300, 0x38e020009b400028, 0x70400467400008b6, 0x4ab760048a600, 0x21f53002b105003, 0xae54000eb720005b, 0x6300337600021b61, 0x25f05003a10500, 0x49b76002f6540038, 0x1000021e600004b7, 0x40021f6100097230, 0x2eb260026b05001, 0xb400047b0300107, 0x25003a100001fe02], fw [0x31f14003a50000, 0x6e040016a60001b, 0x6230029100001df1, 0x3000b76000313140, 0x467500034653003, 0xd2600048b42000db, 0x400031e430038e65, 0x5f50003850300, 0x1822000385060030, 0x3250019a700018b2, 0xae050014a500, 0x18a20004aa60003, 0x6a600036b5000311, 0x1ab060031404, 0x34351000010300, 0x296050002b600036, 0x662004a604003010, 0x1e100000db700, 0x33b750010a62003, 0x6b73003475100166, 0x510003b270010b74, 0x31e150032b7600, 0x3aa0400246070009, 0x1000002a700006a0, 0x60008340003a5020, 0x31b150038405004, 0x8b6000263060030b, 0x260031f050022504], fw [0xbb250048a7000, 0x14a60000f2620047, 0x30300083500006b1, 0x6001f400003a4020, 0x131000047703001, 0xde640009b74001b7, 0x610021f63003d251, 0x36654003110600, 0x38e510008b700043, 0xe540016650003865, 0x40034b40001e6510, 0x481000008b74000, 0x7a72003a5030019a, 0x30003a5060038b61, 0x16b600047b7000, 0x5e6000065000043, 0x1050035b640031e0, 0x4000bb5000311030, 0x5b650007b75003, 0x4b75000db300014b, 0x60004a1000031405, 0x182700004b7600, 0x2cb1000111060005, 0xf200026b700048b7, 0x36751001c6500, 0x76260019b20002, 0x3604003ae320005e, 0x1000376750035642], fw [0x43406000db7500, 0x21e0200036050031, 0xf420019a20001825, 0x49a700022e500, 0x43f030022e54003, 0xae0300217510010b, 0x600035105000f740, 0x3d664000ae0600, 0x1f5050028b600023, 0x1000038f65003db7, 0x10006f030038f430, 0x32206001d505003, 0xb6750035102000fa, 0x70003ca700005e50, 0x37b26001d40000, 0x38f020031e130046, 0x3700047b600037a0, 0x60032b700026b030, 0x3b2060008740002, 0xfb500014b730021e, 0x5400486500014b20, 0x2eb50004634000, 0x7623003ae420048, 0xa400013603000eb5, 0x2fb70000ea400, 0x3ab620022f61000, 0x5103003ca200036b, 0x7500314010043f54], fw [0x4a6050038f6400, 0x16a40001bb740040, 0x665003d652002fa6, 0x3ae6500315040, 0x21e530018a40000, 0x2102004ab600025e, 0x3001df530021f54, 0x463500005e3000, 0x3d603001ff600043, 0xe16003ab650038e4, 0x30019b71003b6640, 0x435010009b76003, 0x1f630040a7000366, 0x30001a06002ca40, 0x104002e36000, 0x22f600018660000e, 0xb740008b760023b7, 0x3140000384040, 0x21f32001d500000, 0x7b72003af43003a6, 0x53004a102003ca40, 0x43e650039b7600, 0x16b720021f62003f, 0x62500416300010a7, 0x2003e6210043e030, 0x1de63001a706002, 0xe770001df640038f, 0x60000bb700005e20], fw [0x23b60003a10300, 0x1eb5000384060045, 0x6640021106002560, 0x30012b70003a4050, 0xda70001d403003, 0xfb760034b710019b, 0x60000d360003eb76, 0x39102001ff0400, 0xcb650009a600012, 0x705001d5060010b7, 0x5003af64003cb300, 0x2f250003fb70004, 0xa72400385000020b, 0x7400381050043664, 0x1eb74003ae4300, 0x39726001db130022, 0xe510046760001df6, 0x5002e7500022f540, 0x3db75000fb72003, 0x81030007b7000263, 0x4003cb71001f106, 0x267700013b6000, 0x8a60003bb26002f, 0x100001d1010005e4, 0x1003a40400087500, 0xdb500013a70000, 0x6f0400092500034b, 0x30001cb73000bb27], fw [0xd100004565000, 0x147500042b71002f, 0x6510043a05003ca6, 0x12b710034a300, 0x225050047100002, 0x46040005f4300251, 0x10006105003db60, 0x35650000eb7600, 0x43f160023b710022, 0xb610048b32003a40, 0x600346600002b620, 0x48664001fe61002, 0x140300027040036b, 0x710048b720038e63, 0x40b72001de1400, 0x466750005e430011, 0xa20000fb50002210, 0x6003ba2100215050, 0x16a50002e704000, 0x5104001fe040031e, 0x20048250000db72, 0x1206003976000, 0x21b6300477040048, 0xb400033b70004ab6, 0x2003d6210022b600, 0x14a40000af04004, 0x621004162000216, 0x2003b6070008a30], fw [0x34250000266500, 0x1625003b6040043, 0xf140012703000af0, 0x2001de530001b710, 0x2cb600038504001, 0x9350004a7230031e, 0x640014b74003db70, 0x6530028b7100, 0x10b76000e3600031, 0xe0500486530038f5, 0x3003af4200016030, 0x22e64001fe60003, 0x1652004666400321, 0x43e040009650, 0xb600019b4000, 0x1ba700030663004a, 0x6650045b75004340, 0x4000fb76001a3040, 0x4ab730012100000, 0x72050013b7100055, 0x100255060013605, 0x8a50000e34000, 0x31f030034a200049, 0x66500487510043e1, 0x5003ae630021e640, 0x2b500017706004, 0x9b710021e620043b, 0x150031f13003d650], fw [0x12b76004ab7200, 0x40a6000054010000, 0x6420029607004340, 0x10011b6500356410, 0x16b400031f32000, 0x5e4000315050049b, 0x72003f1000034652, 0x3db40002550000, 0x6e6500496050031, 0xf120016b740005e6, 0x50005502001ea600, 0x55060023262004, 0x3f05004a6240021f, 0x52003a5040043106, 0x49100000640600, 0x3d25200211020007, 0x7240018240001ff6, 0x5004962400463600, 0x16b50001df15003, 0xab610019a40002c1, 0x60005e54003b605, 0x5e21000710000, 0x42604003af610043, 0x405001a3070048b7, 0x50047b2600376040, 0x214000018a60002, 0xb1060046b26000e3, 0x700005405003ae60], fw [0x36761003e60500, 0x3da600033a500009, 0x6210007604000ea6, 0x38f6300057400, 0xf3700031f53002, 0xfb74003666000236, 0x5000254000020b75, 0x9b50001fb6100, 0x47500014b76001e, 0xb720035b60001610, 0x36621001db140, 0x333600025100002, 0x67050034b70000c1, 0x4000d7600034361, 0x2b720001b7600, 0x1a303000f3600037, 0xa210036653003476, 0x10007a05000ae030, 0x1cb740013b76000, 0x5e5100056530006e, 0x60005e31001a703, 0x20b700000b6400, 0x5b610031e63001b, 0xb75000ea500031f6, 0x40004664001f5000, 0x4b720006e16001, 0x9b74000650100224, 0x16640023260], fw [0x31e03000fa6200, 0x36030018670003c, 0xb500005e640006f1, 0x60023b720022b640, 0x31312002eb03002, 0xf6030010b7000261, 0x5b640031403, 0x36a700006e0200, 0x3720600303230011, 0xb600025e06004350, 0x40019b300004b750, 0x17b720031506004, 0xab70002f6600038e, 0x540016b760000105, 0x2eb04003af6300, 0x3af0300426060017, 0x703003a604001862, 0x32b710031b130, 0x5f650000102000, 0x5f3200056420021b, 0x64003da400031f65, 0x30b24001ff0200, 0x18a700011b100044, 0xb200010703002960, 0x3000465300406030, 0x21000033a60001, 0xa7050031101001ff, 0x500018230001d100], fw [0x1eb70000b67500, 0x21f51001e7030002, 0x703000bb23000540, 0x4001b360002fa700, 0x20b72001eb76002, 0x2e600021e50002f2, 0x62001db160021f04, 0x35b62000966400, 0x5f630017b70003d, 0x6510031b06000f10, 0x9b7300101020, 0x46b700014b50003, 0x4b730021e0300086, 0x64001df020040605, 0x38f61000e74000, 0x5e320030b070048, 0xb710048b500038e4, 0x8b7200351060, 0x31e140033a30000, 0x6e150031e12001cb, 0x76000bb600007625, 0x19a500020a7000, 0x6b15001fb600023, 0xa50001bb760007b7, 0x3000e330001eb400, 0x37605001bb70000, 0x54030024a21003a6, 0x520019b76000a501], fw [0x9652001072400, 0x1865000281000007, 0x7250024603004960, 0x40028b7000477600, 0x61060031102004, 0x2b700008653000a1, 0x39360001df04, 0x3ae04003326100, 0x2fb6000054060049, 0x6030029a070021e6, 0x10008b40001d1040, 0x1a1000046b03003, 0xd250002bb6300036, 0x6003fb600026706, 0x76640021b6500, 0x215000006405004a, 0xb710042100003af3, 0x20040b7000097510, 0x3d1000033b20003, 0x6b74003a5050032a, 0x7000101000026b06, 0x5105000e77000, 0x3af6200064000008, 0x75100201000038e5, 0x30022f500031f520, 0x287030038f54003, 0x605000510200136, 0x40028b72000e760], fw [0x83700006f0500, 0x3a10600221040038, 0x4030027b760021e5, 0x10005f31002eb250, 0x1a3050036100003, 0xb6030031f04000e6, 0x6400385050043e64, 0x36604000eb7300, 0x216030026b27000b, 0xb260020703003af5, 0x3003cb400025b160, 0x38b630013b70003, 0x17140010b62001ba, 0x600031f150001b70, 0x211040009b7500, 0x307250005e620009, 0x6030038106000640, 0x1000d625000b6640, 0x8b750031b05002, 0x63050014a20000db, 0x730023b50000c750, 0x43f02000a40000, 0x23b760022b650030, 0xb060008a40001da0, 0x50020b400007b760, 0x31e530013260003, 0x1f6200434000044a, 0x500049b700007624], fw [0x34260003fb7100, 0x3ae6400496210043, 0xf640033b71003ae6, 0x20021f500013b620, 0x8b50000f751000, 0xf770002e3700032b, 0x750031b140043500, 0xf330000e65200, 0x3da510006100003e, 0x60600106650030b2, 0x5000db76000fa600, 0x3db720010b71002, 0xbb65004350500055, 0x3003bb24003ae05, 0x2ab76003a40300, 0x44a600048652000f, 0x7600005f520038e6, 0x40048621000f6620, 0x211000026704003, 0x8e6100071020005b, 0x600001605000b330, 0xfb73000e75100, 0x28a500029b27000d, 0x664002fb72004aa7, 0xcb640005f600, 0x3cb60003ab63002, 0x8b7600077260007a, 0x7000351010008b30], fw [0x38f400043e0600, 0x4a76100315000041, 0x6500044b700034b7, 0x4001266100306030, 0xfb750019b70001, 0xde54000af03000eb, 0x60001f1050010624, 0x38f51003260600, 0x2eb270040b71003a, 0xf52001d105004777, 0x3e100001f1000, 0x34a400014251001, 0x6703000e730003b6, 0x6000c1050005100, 0x47360003da7000, 0x31e06003f704000f, 0x65400463030018a5, 0x38e5000055000, 0x1de06002b103003, 0x67240018b30000ae, 0x2003e6030046703, 0x4a623000e35000, 0xfa500018b70000a, 0xf06000a605000a40, 0x1000eb750012a600, 0x127040039704000, 0xb3500044a200021e, 0x400487610025e04], fw [0x26250022e0300, 0x30a21000b7300032, 0xb720028b50004a72, 0x5001a306001ab070, 0x3af65001f702003, 0x1b160009b70001bb, 0x5000326030014664, 0x2eb60002960400, 0x30b270014b710034, 0xb100005f620009b6, 0x9b710023a620, 0x36b720031f02001, 0x97500008b7100435, 0x6003ae02004a625, 0x236030044b4000, 0x14b7000083600026, 0x303003ae53000772, 0x30026b040011a300, 0x1a7040007b71002, 0x67030013661003a1, 0x20018b400009b42, 0x43f65002fb7600, 0x46b500020b50001d, 0xf540010b72000ea7, 0x1ab0400087700, 0x5f300025604004, 0x6100002e3500014a, 0x3000431010035b63], fw [0x21405001de1600, 0x1d5030001100001d, 0x5010049b740034b7, 0x600036040033a700, 0x426030039b71001, 0x46530005750002f6, 0x4000db600013b72, 0x33b60000b75000, 0x47600022f40003a, 0xf04003da21003626, 0x38b6400396260, 0x2fa500016664003, 0x11040008a70001de, 0x650042a70001de04, 0x16b71000fb6000, 0x33b4000177040002, 0xa600038f300043e0, 0x20012b720005e530, 0x2725003fa70000, 0x833000215020034a, 0x70003f7030048b73, 0x1d406001de0300, 0x306060043e140046, 0xb240006e03000564, 0x1001df030037b250, 0x9a500022f03002, 0x3a6000186400033b, 0x7600046520023a70], fw [0x2a62003bb2500, 0x166520020b71001d, 0x664001eb710021e6, 0x5000876000215030, 0x111050002b71000, 0x1b74000760500215, 0x60036b760036723, 0xeb40000eb7100, 0x1bb400048a300037, 0x1000016a700012b6, 0x224050000b620, 0x47370002b104003, 0xca30002e1000005f, 0x21000f3500047b04, 0x162500044b5000, 0x3ab640005504001c, 0x66400317130014b7, 0x5004aa6200001060, 0x5f610021e32004, 0x8a500032a06001ea, 0x50001b6650018b60, 0x1606001ab0300, 0x26370004ab740030, 0x724001bb730002b7, 0x39a720035b650, 0x19664000db71001, 0xfe03004a603001f5, 0x60038e60002e760], fw [0x1d653001366000, 0x22e020009a400030, 0x7230037607001bb7, 0x2000f730003db500, 0x31f060038b65000, 0x87300025e160031e, 0x520019b75003eb70, 0x23660002550100, 0x9653000e7500005, 0xf420040604000fb4, 0x33b30001c6530, 0x2f6500021e52000, 0x865200216540021e, 0x420039b70003fb75, 0x1b6240021b6200, 0x3eb71000fb71002b, 0xb600007663003af0, 0x20022e650037b270, 0x196510017b71002, 0x25060016b750018a, 0x300043f15003b100, 0x43e05002140200, 0x17a7000254060032, 0x604000bb40003db7, 0x40005e5200351030, 0x4a6210006505000, 0x5f53001863000206, 0x25001e662000cb60], fw [0x30604001710000, 0x27660001d4040043, 0xb140033a200021f6, 0x50021f430006f650, 0x3ae610038104001, 0xea700007606003d6, 0x600005402001fe65, 0x3da52003e60400, 0x24605001de150020, 0xb760006101000550, 0x50046b60001fb650, 0x1eb750036a50003, 0x9705000eb3000477, 0x50020624001db15, 0x9761001a70700, 0x44b30000b3700008, 0x7610005b620006f0, 0x6003ea700005f540, 0x40b75002b740001, 0x82600034a500004b, 0x73001bb600034b50, 0x39b720049a6000, 0x2366200206640022, 0x654001e6540021f0, 0x30031712003a4000, 0x2fa62001df16001, 0xcb750019b50001df, 0x430005106000b663], fw [0x2e3030029a2100, 0x12a700014b300002, 0xa72002b6530046b2, 0x5000e6530025f160, 0x2e7030023b75001, 0xd103003fb720034b, 0x20001f4050044a30, 0x2e304003eb7200, 0x21404001d4050044, 0xa70003ab600031f5, 0x400376030038f500, 0x47304001ff61003, 0xa1040049b600005f, 0x10003d2210005e63, 0x1df14004aa7200, 0x3ca500022f650023, 0x6510009a700014b4, 0x5e6100286620, 0xd663003fb50004, 0x5b740013a60003db, 0x76001de430047b05, 0x2f260003cb7600, 0x34b6000225000028, 0xa600031e54000650, 0x60032605003bb270, 0x21f60001b760002, 0x4100001b10000311, 0x5000eb700017705], fw [0x6e0, 0x500221000049b750, 0x41660001df05002, 0x7b750039a70000f6, 0x53000e7610007b74, 0x10a60001f75000, 0xaf050021103001f, 0x40600286510040b7, 0x6001d40100007400, 0x25e020043100000, 0x5f4000351040003a, 0x21003ba060041610, 0x16b70002240400, 0x21f6400296060005, 0xf410031313000310, 0x315020025f020, 0x7621001d106004, 0x26050048b740021e, 0x4300303240021f02]]
def PTl8 : List ℕ := [fw [0xe520000f5300, 0xf2100005040000, 0xf6100007500000e5, 0x300006410000f620, 0xf300000100000, 0x50000005030000f, 0x520000b600000f60, 0xf310000e6200, 0x40600001050000, 0x10200004040000f6, 0x30000e3200004030, 0xe640000b64000, 0xf650000f3200006, 0x4200007400000e51, 0x6530000e3100, 0xb6100004010000, 0xe400000e65000050, 0x200005060000e540, 0xe210000405000, 0x5010000f430000e, 0x4300001040000e41, 0xe300000e2000, 0xe5000001030000, 0xe600000b650000f2, 0xe100000f500, 0xb630000000000, 0x4000000f640000e, 0x420000f510000101], fw [0xf400000f4, 0x10000f100000e630, 0xe610000402000, 0x5050000b620000f, 0x5400001060000f42]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 2727 (Sgen 2727 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_9 : span (Z 3) 9 12 = true := by decide +kernel
theorem j_3_0_21 : span (Z 3) 21 0 = true := @span_join (Z 3) 12 0 9 h_3_0_12 h_3_12_9
theorem z_3 : span (Z 3) 21 0 = true := j_3_0_21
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
theorem h_4_228_2 : span (Z 4) 2 228 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_14 : span (Z 4) 14 216 = true := @span_join (Z 4) 12 216 2 h_4_216_12 h_4_228_2
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_38 : span (Z 4) 38 192 = true := @span_join (Z 4) 24 192 14 j_4_192_24 j_4_216_14
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_230 : span (Z 4) 230 0 = true := @span_join (Z 4) 192 0 38 j_4_0_192 j_4_192_38
theorem z_4 : span (Z 4) 230 0 = true := j_4_0_230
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
theorem h_5_1104_5 : span (Z 5) 5 1104 = true := by decide +kernel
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
theorem j_5_1056_53 : span (Z 5) 53 1056 = true := @span_join (Z 5) 48 1056 5 j_5_1056_48 h_5_1104_5
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_149 : span (Z 5) 149 960 = true := @span_join (Z 5) 96 960 53 j_5_960_96 j_5_1056_53
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_341 : span (Z 5) 341 768 = true := @span_join (Z 5) 192 768 149 j_5_768_192 j_5_960_149
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_1109 : span (Z 5) 1109 0 = true := @span_join (Z 5) 768 0 341 j_5_0_768 j_5_768_341
theorem z_5 : span (Z 5) 1109 0 = true := j_5_0_1109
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
theorem h_6_2448_12 : span (Z 6) 12 2448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2460_12 : span (Z 6) 12 2460 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2472_12 : span (Z 6) 12 2472 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2484_12 : span (Z 6) 12 2484 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2496_12 : span (Z 6) 12 2496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2508_12 : span (Z 6) 12 2508 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2520_12 : span (Z 6) 12 2520 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2532_12 : span (Z 6) 12 2532 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2544_12 : span (Z 6) 12 2544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2556_12 : span (Z 6) 12 2556 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2568_12 : span (Z 6) 12 2568 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2580_12 : span (Z 6) 12 2580 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2592_12 : span (Z 6) 12 2592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2604_12 : span (Z 6) 12 2604 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2616_12 : span (Z 6) 12 2616 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2628_12 : span (Z 6) 12 2628 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2640_12 : span (Z 6) 12 2640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2652_12 : span (Z 6) 12 2652 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2664_12 : span (Z 6) 12 2664 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2676_12 : span (Z 6) 12 2676 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2688_12 : span (Z 6) 12 2688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2700_12 : span (Z 6) 12 2700 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2712_12 : span (Z 6) 12 2712 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2724_12 : span (Z 6) 12 2724 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2736_2 : span (Z 6) 2 2736 = true := by decide +kernel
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
theorem j_6_2448_24 : span (Z 6) 24 2448 = true := @span_join (Z 6) 12 2448 12 h_6_2448_12 h_6_2460_12
theorem j_6_2472_24 : span (Z 6) 24 2472 = true := @span_join (Z 6) 12 2472 12 h_6_2472_12 h_6_2484_12
theorem j_6_2496_24 : span (Z 6) 24 2496 = true := @span_join (Z 6) 12 2496 12 h_6_2496_12 h_6_2508_12
theorem j_6_2520_24 : span (Z 6) 24 2520 = true := @span_join (Z 6) 12 2520 12 h_6_2520_12 h_6_2532_12
theorem j_6_2544_24 : span (Z 6) 24 2544 = true := @span_join (Z 6) 12 2544 12 h_6_2544_12 h_6_2556_12
theorem j_6_2568_24 : span (Z 6) 24 2568 = true := @span_join (Z 6) 12 2568 12 h_6_2568_12 h_6_2580_12
theorem j_6_2592_24 : span (Z 6) 24 2592 = true := @span_join (Z 6) 12 2592 12 h_6_2592_12 h_6_2604_12
theorem j_6_2616_24 : span (Z 6) 24 2616 = true := @span_join (Z 6) 12 2616 12 h_6_2616_12 h_6_2628_12
theorem j_6_2640_24 : span (Z 6) 24 2640 = true := @span_join (Z 6) 12 2640 12 h_6_2640_12 h_6_2652_12
theorem j_6_2664_24 : span (Z 6) 24 2664 = true := @span_join (Z 6) 12 2664 12 h_6_2664_12 h_6_2676_12
theorem j_6_2688_24 : span (Z 6) 24 2688 = true := @span_join (Z 6) 12 2688 12 h_6_2688_12 h_6_2700_12
theorem j_6_2712_24 : span (Z 6) 24 2712 = true := @span_join (Z 6) 12 2712 12 h_6_2712_12 h_6_2724_12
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
theorem j_6_2448_48 : span (Z 6) 48 2448 = true := @span_join (Z 6) 24 2448 24 j_6_2448_24 j_6_2472_24
theorem j_6_2496_48 : span (Z 6) 48 2496 = true := @span_join (Z 6) 24 2496 24 j_6_2496_24 j_6_2520_24
theorem j_6_2544_48 : span (Z 6) 48 2544 = true := @span_join (Z 6) 24 2544 24 j_6_2544_24 j_6_2568_24
theorem j_6_2592_48 : span (Z 6) 48 2592 = true := @span_join (Z 6) 24 2592 24 j_6_2592_24 j_6_2616_24
theorem j_6_2640_48 : span (Z 6) 48 2640 = true := @span_join (Z 6) 24 2640 24 j_6_2640_24 j_6_2664_24
theorem j_6_2688_48 : span (Z 6) 48 2688 = true := @span_join (Z 6) 24 2688 24 j_6_2688_24 j_6_2712_24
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
theorem j_6_2400_96 : span (Z 6) 96 2400 = true := @span_join (Z 6) 48 2400 48 j_6_2400_48 j_6_2448_48
theorem j_6_2496_96 : span (Z 6) 96 2496 = true := @span_join (Z 6) 48 2496 48 j_6_2496_48 j_6_2544_48
theorem j_6_2592_96 : span (Z 6) 96 2592 = true := @span_join (Z 6) 48 2592 48 j_6_2592_48 j_6_2640_48
theorem j_6_2688_50 : span (Z 6) 50 2688 = true := @span_join (Z 6) 48 2688 2 j_6_2688_48 h_6_2736_2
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
theorem j_6_2304_192 : span (Z 6) 192 2304 = true := @span_join (Z 6) 96 2304 96 j_6_2304_96 j_6_2400_96
theorem j_6_2496_192 : span (Z 6) 192 2496 = true := @span_join (Z 6) 96 2496 96 j_6_2496_96 j_6_2592_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_384 : span (Z 6) 384 1920 = true := @span_join (Z 6) 192 1920 192 j_6_1920_192 j_6_2112_192
theorem j_6_2304_384 : span (Z 6) 384 2304 = true := @span_join (Z 6) 192 2304 192 j_6_2304_192 j_6_2496_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_434 : span (Z 6) 434 2304 = true := @span_join (Z 6) 384 2304 50 j_6_2304_384 j_6_2688_50
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1202 : span (Z 6) 1202 1536 = true := @span_join (Z 6) 768 1536 434 j_6_1536_768 j_6_2304_434
theorem j_6_0_2738 : span (Z 6) 2738 0 = true := @span_join (Z 6) 1536 0 1202 j_6_0_1536 j_6_1536_1202
theorem z_6 : span (Z 6) 2738 0 = true := j_6_0_2738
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
theorem h_7_1332_12 : span (Z 7) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1344_12 : span (Z 7) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1356_12 : span (Z 7) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1368_12 : span (Z 7) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1380_12 : span (Z 7) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1392_12 : span (Z 7) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1404_12 : span (Z 7) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1416_12 : span (Z 7) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1428_12 : span (Z 7) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1440_12 : span (Z 7) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1452_12 : span (Z 7) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1464_12 : span (Z 7) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1476_12 : span (Z 7) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1488_12 : span (Z 7) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1500_12 : span (Z 7) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1512_12 : span (Z 7) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1524_12 : span (Z 7) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1536_12 : span (Z 7) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1548_12 : span (Z 7) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1560_12 : span (Z 7) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1572_6 : span (Z 7) 6 1572 = true := by decide +kernel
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
theorem j_7_1320_24 : span (Z 7) 24 1320 = true := @span_join (Z 7) 12 1320 12 h_7_1320_12 h_7_1332_12
theorem j_7_1344_24 : span (Z 7) 24 1344 = true := @span_join (Z 7) 12 1344 12 h_7_1344_12 h_7_1356_12
theorem j_7_1368_24 : span (Z 7) 24 1368 = true := @span_join (Z 7) 12 1368 12 h_7_1368_12 h_7_1380_12
theorem j_7_1392_24 : span (Z 7) 24 1392 = true := @span_join (Z 7) 12 1392 12 h_7_1392_12 h_7_1404_12
theorem j_7_1416_24 : span (Z 7) 24 1416 = true := @span_join (Z 7) 12 1416 12 h_7_1416_12 h_7_1428_12
theorem j_7_1440_24 : span (Z 7) 24 1440 = true := @span_join (Z 7) 12 1440 12 h_7_1440_12 h_7_1452_12
theorem j_7_1464_24 : span (Z 7) 24 1464 = true := @span_join (Z 7) 12 1464 12 h_7_1464_12 h_7_1476_12
theorem j_7_1488_24 : span (Z 7) 24 1488 = true := @span_join (Z 7) 12 1488 12 h_7_1488_12 h_7_1500_12
theorem j_7_1512_24 : span (Z 7) 24 1512 = true := @span_join (Z 7) 12 1512 12 h_7_1512_12 h_7_1524_12
theorem j_7_1536_24 : span (Z 7) 24 1536 = true := @span_join (Z 7) 12 1536 12 h_7_1536_12 h_7_1548_12
theorem j_7_1560_18 : span (Z 7) 18 1560 = true := @span_join (Z 7) 12 1560 6 h_7_1560_12 h_7_1572_6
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
theorem j_7_1296_48 : span (Z 7) 48 1296 = true := @span_join (Z 7) 24 1296 24 j_7_1296_24 j_7_1320_24
theorem j_7_1344_48 : span (Z 7) 48 1344 = true := @span_join (Z 7) 24 1344 24 j_7_1344_24 j_7_1368_24
theorem j_7_1392_48 : span (Z 7) 48 1392 = true := @span_join (Z 7) 24 1392 24 j_7_1392_24 j_7_1416_24
theorem j_7_1440_48 : span (Z 7) 48 1440 = true := @span_join (Z 7) 24 1440 24 j_7_1440_24 j_7_1464_24
theorem j_7_1488_48 : span (Z 7) 48 1488 = true := @span_join (Z 7) 24 1488 24 j_7_1488_24 j_7_1512_24
theorem j_7_1536_42 : span (Z 7) 42 1536 = true := @span_join (Z 7) 24 1536 18 j_7_1536_24 j_7_1560_18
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
theorem j_7_1248_96 : span (Z 7) 96 1248 = true := @span_join (Z 7) 48 1248 48 j_7_1248_48 j_7_1296_48
theorem j_7_1344_96 : span (Z 7) 96 1344 = true := @span_join (Z 7) 48 1344 48 j_7_1344_48 j_7_1392_48
theorem j_7_1440_96 : span (Z 7) 96 1440 = true := @span_join (Z 7) 48 1440 48 j_7_1440_48 j_7_1488_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_192 : span (Z 7) 192 1152 = true := @span_join (Z 7) 96 1152 96 j_7_1152_96 j_7_1248_96
theorem j_7_1344_192 : span (Z 7) 192 1344 = true := @span_join (Z 7) 96 1344 96 j_7_1344_96 j_7_1440_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_1152_384 : span (Z 7) 384 1152 = true := @span_join (Z 7) 192 1152 192 j_7_1152_192 j_7_1344_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_768 : span (Z 7) 768 768 = true := @span_join (Z 7) 384 768 384 j_7_768_384 j_7_1152_384
theorem j_7_0_1536 : span (Z 7) 1536 0 = true := @span_join (Z 7) 768 0 768 j_7_0_768 j_7_768_768
theorem j_7_0_1578 : span (Z 7) 1578 0 = true := @span_join (Z 7) 1536 0 42 j_7_0_1536 j_7_1536_42
theorem z_7 : span (Z 7) 1578 0 = true := j_7_0_1578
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
theorem h_8_72_3 : span (Z 8) 3 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_27 : span (Z 8) 27 48 = true := @span_join (Z 8) 24 48 3 j_8_48_24 h_8_72_3
theorem j_8_0_75 : span (Z 8) 75 0 = true := @span_join (Z 8) 48 0 27 j_8_0_48 j_8_48_27
theorem z_8 : span (Z 8) 75 0 = true := j_8_0_75
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 2727 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 6]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109351__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_109351__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463296074439738305192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109351__k10.upper, PEqualNP.Outside.V_meta_109351__k10.lower⟩
