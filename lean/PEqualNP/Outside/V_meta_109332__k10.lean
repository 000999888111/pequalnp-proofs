import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_109332__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffccc8ffffccc8) 64) 0xfcf8cc0000000000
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
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 42, 43, 46, 47, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2aaaaad55555, 0xaab5555556aaaaad, 0x55aaaaaab555556a, 0xad555555aaaaab55, 0x6aaaaaad55555aab, 0x5555556aaaaad55a, 0xaaaaab555556aad5, 0x55555aaaaab556aa, 0xaaaad55555aab555, 0x5556aaaaad55aaaa, 0xaab555556aad5555, 0x55aaaaab556aaaaa, 0xad55555aab555555, 0x6aaaaad55aaaaaab, 0x555556aad555555a, 0xaaaab556aaaaaad5, 0x5555aab5555556aa, 0xaaad55aaaaaab555, 0x556aad555555aaaa, 0xab556aaaaaad5555, 0x5aab5555556aaaaa, 0xd55aaaaaab555556, 0xaad555555aaaaab5, 0x56aaaaaad55555aa, 0xb5555556aaaaad55, 0xaaaaaab555556aad, 0x555555aaaaab556a, 0xaaaaad55555aab55, 0x55556aaaaad55aaa, 0xaaab555556aad555, 0x555aaaaab556aaaa, 0xaad55555aab55555, 0x56aaaaad55aaaaaa, 0xb555556aad555555, 0xaaaaab556aaaaaad, 0x55555aab5555556a, 0xaaaad55aaaaaab55, 0x5556aad555555aaa, 0xaab556aaaaaad555, 0x55aab5555556aaaa, 0xad55aaaaaab55555, 0x6aad555555aaaaab, 0x556aaaaaad55555a, 0xab5555556aaaaad5, 0x5aaaaaab555556aa, 0xd555555aaaaab556, 0xaaaaaad55555aab5, 0x555556aaaaad55aa, 0xaaaab555556aad55, 0x5555aaaaab556aaa, 0xaaad55555aab5555, 0x556aaaaad55aaaaa, 0xab555556aad55555, 0x5aaaaab556aaaaaa, 0xd55555aab5555556, 0xaaaaad55aaaaaab5, 0x55556aad555555aa, 0xaaab556aaaaaad55, 0x555aab5555556aaa, 0xaad55aaaaaab5555, 0x56aad555555aaaaa, 0xb556aaaaaad55555, 0xaab5555556aaaaad, 0x55aaaaaab555556a, 0xad7fffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff, 0x7, 0xffffffffffffffc0, 0x0, 0xfff, 0xffffffffffff8000, 0x3ffff, 0xffffffffffe00000, 0xffffff, 0xfffffffff8000000, 0x3fffffff, 0xfffffffe00000000, 0x0, 0x7fffffffff, 0xfffffc0000000000, 0x1fffffffffff, 0xffff000000000000, 0x0, 0x3fffffffffffff, 0xfe00000000000000, 0xfffffffffffffff, 0x8000000000000003, 0xffffffffffffffe0, 0xff, 0xfffffffffffff800, 0x3fff, 0xfffffffffffe0000, 0xfffff, 0xffffffffff800000, 0x3ffffff, 0xffffffffe0000000, 0xffffffff, 0xfffffff800000000, 0x3fffffffff, 0xfffffe0000000000, 0xfffffffffff, 0xffff800000000000, 0x3ffffffffffff, 0xffe0000000000000, 0xffffffffffffff, 0xf800000000000000, 0x3ffffffffffffffe, 0xf, 0xffffffffffffff80, 0x3ff, 0xffffffffffffe000, 0xffff, 0xfffffffffff80000, 0x3fffff, 0xfffffffffe000000, 0xfffffff, 0xffffffff80000000, 0x3ffffffff, 0xffffffe000000000, 0xffffffffff, 0xfffff80000000000, 0x3fffffffffff, 0xfffe000000000000, 0xfffffffffffff, 0xff80000000000000, 0x3ffffffffffffff, 0xe000000000000000], fw [0x33333fe6667f, 0xcf3f9999ff3333fe, 0x79fccccff9999ff3, 0xcfe6667fccccff9e, 0x7f3333fe6667fcf3, 0xf9999ff3333fe79f, 0xccccff9999ff3cfe, 0x6667fccccff9e7f3, 0x333fe6667fcf3f99, 0x99ff3333fe79fccc, 0xcff9999ff3cfe666, 0x7fccccff9e7f3333, 0xfe6667fcf3f9999f, 0xf3333fe79fccccff, 0x9999ff3cfe6667fc, 0xcccff9e7f3333fe6, 0x667fcf3f9999ff33, 0x33fe79fccccff999, 0x9ff3cfe6667fcccc, 0xff9e7f3333fe6667, 0xfcf3f9999ff3333f, 0xe79fccccff9999ff, 0x3cfe6667fccccff9, 0xe7f3333fe6667fcf, 0x3f9999ff3333fe79, 0xfccccff9999ff3cf, 0xe6667fccccff9e7f, 0x3333fe6667fcf3f9, 0x999ff3333fe79fcc, 0xccff9999ff3cfe66, 0x67fccccff9e7f333, 0x3fe6667fcf3f9999, 0xff3333fe79fccccf, 0xf9999ff3cfe6667f, 0xccccff9e7f3333fe, 0x6667fcf3f9999ff3, 0x333fe79fccccff99, 0x99ff3cfe6667fccc, 0xcff9e7f3333fe666, 0x7fcf3f9999ff3333, 0xfe79fccccff9999f, 0xf3cfe6667fccccff, 0x9e7f3333fe6667fc, 0xf3f9999ff3333fe7, 0x9fccccff9999ff3c, 0xfe6667fccccff9e7, 0xf3333fe6667fcf3f, 0x9999ff3333fe79fc, 0xcccff9999ff3cfe6, 0x667fccccff9e7f33, 0x33fe6667fcf3f999, 0x9ff3333fe79fcccc, 0xff9999ff3cfe6667, 0xfccccff9e7f3333f, 0xe6667fcf3f9999ff, 0x3333fe79fccccff9, 0x999ff3cfe6667fcc, 0xccff9e7f3333fe66, 0x67fcf3f9999ff333, 0x3fe79fccccff9999, 0xff3cfe6667fccccf, 0xf9e7f3333fe6667f, 0xcf3f9999ff3333fe, 0x79fccccff9999ff3, 0xcf80000000000000, 0x0, 0x0, 0x0, 0x0, 0x1ff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffff, 0xffffff8000000000, 0x0, 0x0, 0x0, 0x7ffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0xfffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0xf, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0], fw [0x3c3c33787866, 0xf3d9e1e19bc3c337, 0x9ecf0f0cde1e19bc, 0xf6787866f0f0cde7, 0xb3c3c33787866f3d, 0x9e1e19bc3c3379ec, 0xf0f0cde1e19bcf67, 0x87866f0f0cde7b3c, 0x3c33787866f3d9e1, 0xe19bc3c3379ecf0f, 0xcde1e19bcf67878, 0x66f0f0cde7b3c3c3, 0x3787866f3d9e1e19, 0xbc3c3379ecf0f0cd, 0xe1e19bcf6787866f, 0xf0cde7b3c3c3378, 0x7866f3d9e1e19bc3, 0xc3379ecf0f0cde1e, 0x19bcf6787866f0f0, 0xcde7b3c3c3378786, 0x6f3d9e1e19bc3c33, 0x79ecf0f0cde1e19b, 0xcf6787866f0f0cde, 0x7b3c3c33787866f3, 0xd9e1e19bc3c3379e, 0xcf0f0cde1e19bcf6, 0x787866f0f0cde7b3, 0xc3c33787866f3d9e, 0x1e19bc3c3379ecf0, 0xf0cde1e19bcf6787, 0x866f0f0cde7b3c3c, 0x33787866f3d9e1e1, 0x9bc3c3379ecf0f0c, 0xde1e19bcf6787866, 0xf0f0cde7b3c3c337, 0x87866f3d9e1e19bc, 0x3c3379ecf0f0cde1, 0xe19bcf6787866f0f, 0xcde7b3c3c337878, 0x66f3d9e1e19bc3c3, 0x379ecf0f0cde1e19, 0xbcf6787866f0f0cd, 0xe7b3c3c33787866f, 0x3d9e1e19bc3c3379, 0xecf0f0cde1e19bcf, 0x6787866f0f0cde7b, 0x3c3c33787866f3d9, 0xe1e19bc3c3379ecf, 0xf0cde1e19bcf678, 0x7866f0f0cde7b3c3, 0xc33787866f3d9e1e, 0x19bc3c3379ecf0f0, 0xcde1e19bcf678786, 0x6f0f0cde7b3c3c33, 0x787866f3d9e1e19b, 0xc3c3379ecf0f0cde, 0x1e19bcf6787866f0, 0xf0cde7b3c3c33787, 0x866f3d9e1e19bc3c, 0x3379ecf0f0cde1e1, 0x9bcf6787866f0f0c, 0xde7b3c3c33787866, 0xf3d9e1e19bc3c337, 0x9ecf0f0cde1e19bc, 0xf67fffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x7, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffff, 0xfffffffffffffffc, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0], fw [0x3fc03c7f8078, 0xfc1ffe01e3fc03c7, 0xe0fff00f1fe01e3f, 0x7ff8078ff00f1f8, 0x3ffc03c7f8078fc1, 0xffe01e3fc03c7e0f, 0xff00f1fe01e3f07f, 0xf8078ff00f1f83ff, 0xc03c7f8078fc1ffe, 0x1e3fc03c7e0fff0, 0xf1fe01e3f07ff80, 0x78ff00f1f83ffc03, 0xc7f8078fc1ffe01e, 0x3fc03c7e0fff00f1, 0xfe01e3f07ff8078f, 0xf00f1f83ffc03c7f, 0x8078fc1ffe01e3fc, 0x3c7e0fff00f1fe0, 0x1e3f07ff8078ff00, 0xf1f83ffc03c7f807, 0x8fc1ffe01e3fc03c, 0x7e0fff00f1fe01e3, 0xf07ff8078ff00f1f, 0x83ffc03c7f8078fc, 0x1ffe01e3fc03c7e0, 0xfff00f1fe01e3f07, 0xff8078ff00f1f83f, 0xfc03c7f8078fc1ff, 0xe01e3fc03c7e0fff, 0xf1fe01e3f07ff8, 0x78ff00f1f83ffc0, 0x3c7f8078fc1ffe01, 0xe3fc03c7e0fff00f, 0x1fe01e3f07ff8078, 0xff00f1f83ffc03c7, 0xf8078fc1ffe01e3f, 0xc03c7e0fff00f1fe, 0x1e3f07ff8078ff0, 0xf1f83ffc03c7f80, 0x78fc1ffe01e3fc03, 0xc7e0fff00f1fe01e, 0x3f07ff8078ff00f1, 0xf83ffc03c7f8078f, 0xc1ffe01e3fc03c7e, 0xfff00f1fe01e3f0, 0x7ff8078ff00f1f83, 0xffc03c7f8078fc1f, 0xfe01e3fc03c7e0ff, 0xf00f1fe01e3f07ff, 0x8078ff00f1f83ffc, 0x3c7f8078fc1ffe0, 0x1e3fc03c7e0fff00, 0xf1fe01e3f07ff807, 0x8ff00f1f83ffc03c, 0x7f8078fc1ffe01e3, 0xfc03c7e0fff00f1f, 0xe01e3f07ff8078ff, 0xf1f83ffc03c7f8, 0x78fc1ffe01e3fc0, 0x3c7e0fff00f1fe01, 0xe3f07ff8078ff00f, 0x1f83ffc03c7f8078, 0xfc1ffe01e3fc03c7, 0xe0fff00f1fe01e3f, 0x7ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff8, 0x0, 0x0, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffc07fff80, 0xffe1fffe03fffc07, 0xff0ffff01fffe03f, 0xf87fff80ffff01ff, 0xc3fffc07fff80ffe, 0x1fffe03fffc07ff0, 0xffff01fffe03ff87, 0xfff80ffff01ffc3f, 0xffc07fff80ffe1ff, 0xfe03fffc07ff0fff, 0xf01fffe03ff87fff, 0x80ffff01ffc3fffc, 0x7fff80ffe1fffe0, 0x3fffc07ff0ffff01, 0xfffe03ff87fff80f, 0xfff01ffc3fffc07f, 0xff80ffe1fffe03ff, 0xfc07ff0ffff01fff, 0xe03ff87fff80ffff, 0x1ffc3fffc07fff8, 0xffe1fffe03fffc0, 0x7ff0ffff01fffe03, 0xff87fff80ffff01f, 0xfc3fffc07fff80ff, 0xe1fffe03fffc07ff, 0xffff01fffe03ff8, 0x7fff80ffff01ffc3, 0xfffc07fff80ffe1f, 0xffe03fffc07ff0ff, 0xff01fffe03ff87ff, 0xf80ffff01ffc3fff, 0xc07fff80ffe1fffe, 0x3fffc07ff0ffff0, 0x1fffe03ff87fff80, 0xffff01ffc3fffc07, 0xfff80ffe1fffe03f, 0xffc07ff0ffff01ff, 0xfe03ff87fff80fff, 0xf01ffc3fffc07fff, 0x80ffe1fffe03fffc, 0x7ff0ffff01fffe0, 0x3ff87fff80ffff01, 0xffc3fffc07fff80f, 0xfe1fffe03fffc07f, 0xf0ffff01fffe03ff, 0x87fff80ffff01ffc, 0x3fffc07fff80ffe1, 0xfffe03fffc07ff0f, 0xfff01fffe03ff87f, 0xff80ffff01ffc3ff, 0xfc07fff80ffe1fff, 0xe03fffc07ff0ffff, 0x1fffe03ff87fff8, 0xffff01ffc3fffc0, 0x7fff80ffe1fffe03, 0xfffc07ff0ffff01f, 0xffe03ff87fff80ff, 0xff01ffc3fffc07ff, 0xf80ffe1fffe03fff, 0xc07ff0ffff01fffe, 0x3ff87fff80ffff0, 0x1ffc3fffc07fff80, 0xffe1fffe03fffc07, 0xff0ffff01fffe03f, 0xf800000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffff800000, 0xfffffffffc000007, 0xffffffffe000003f, 0xffffffff000001ff, 0xfffffff800000fff, 0xffffffc000007fff, 0xfffffe000003ffff, 0xfffff000001fffff, 0xffff800000ffffff, 0xfffc000007ffffff, 0xffe000003fffffff, 0xff000001ffffffff, 0xf800000fffffffff, 0xc000007ffffffffe, 0x3fffffffff0, 0x1fffffffff80, 0xfffffffffc00, 0x7ffffffffe000, 0x3fffffffff0000, 0x1fffffffff80000, 0xfffffffffc00000, 0x7ffffffffe000003, 0xfffffffff000001f, 0xffffffff800000ff, 0xfffffffc000007ff, 0xffffffe000003fff, 0xffffff000001ffff, 0xfffff800000fffff, 0xffffc000007fffff, 0xfffe000003ffffff, 0xfff000001fffffff, 0xff800000ffffffff, 0xfc000007ffffffff, 0xe000003fffffffff, 0x1fffffffff8, 0xfffffffffc0, 0x7ffffffffe00, 0x3fffffffff000, 0x1fffffffff8000, 0xfffffffffc0000, 0x7ffffffffe00000, 0x3fffffffff000001, 0xfffffffff800000f, 0xffffffffc000007f, 0xfffffffe000003ff, 0xfffffff000001fff, 0xffffff800000ffff, 0xfffffc000007ffff, 0xffffe000003fffff, 0xffff000001ffffff, 0xfff800000fffffff, 0xffc000007fffffff, 0xfe000003ffffffff, 0xf000001fffffffff, 0x800000fffffffffc, 0x7ffffffffe0, 0x3fffffffff00, 0x1fffffffff800, 0xfffffffffc000, 0x7ffffffffe0000, 0x3fffffffff00000, 0x1fffffffff800000, 0xfffffffffc000007, 0xffffffffe000003f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffffffff, 0x1fffffffffff8, 0xfffffffffffc0, 0x7ffffffffffe00, 0x3fffffffffff000, 0x1fffffffffff8000, 0xfffffffffffc0007, 0xffffffffffe0003f, 0xffffffffff0001ff, 0xfffffffff8000fff, 0xffffffffc0007fff, 0xfffffffe0003ffff, 0xfffffff0001fffff, 0xffffff8000ffffff, 0xfffffc0007ffffff, 0xffffe0003fffffff, 0xffff0001ffffffff, 0xfff8000fffffffff, 0xffc0007fffffffff, 0xfe0003ffffffffff, 0xf0001fffffffffff, 0x8000fffffffffffc, 0x7ffffffffffe0, 0x3fffffffffff00, 0x1fffffffffff800, 0xfffffffffffc000, 0x7ffffffffffe0003, 0xfffffffffff0001f, 0xffffffffff8000ff, 0xfffffffffc0007ff, 0xffffffffe0003fff, 0xffffffff0001ffff, 0xfffffff8000fffff, 0xffffffc0007fffff, 0xfffffe0003ffffff, 0xfffff0001fffffff, 0xffff8000ffffffff, 0xfffc0007ffffffff, 0xffe0003fffffffff, 0xff0001ffffffffff, 0xf8000fffffffffff, 0xc0007ffffffffffe, 0x3fffffffffff0, 0x1fffffffffff80, 0xfffffffffffc00, 0x7ffffffffffe000, 0x3fffffffffff0001, 0xfffffffffff8000f, 0xffffffffffc0007f, 0xfffffffffe0003ff, 0xfffffffff0001fff, 0xffffffff8000ffff, 0xfffffffc0007ffff, 0xffffffe0003fffff, 0xffffff0001ffffff, 0xfffff8000fffffff, 0xffffc0007fffffff, 0xfffe0003ffffffff, 0xfff0001fffffffff, 0xff8000ffffffffff, 0xfc0007ffffffffff, 0xe0003fffffffffff, 0x1fffffffffff8, 0xfffffffffffc0, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 26
  | 5 => 244
  | 6 => 1202
  | 7 => 1054
  | 8 => 69
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff9ff72bf3da0da5, 0xeeefb58cbc86ae21, 0xb5fc058dabfcf8e9, 0x9fbb5a409640b337, 0x9519f0378b9a2c43, 0x7df568477ccdc4bf, 0x52f52ac74b759c14, 0x3af44aed36616536, 0x3255af8d30c92f63, 0x2659d9dd1b56e1e6, 0x17ab28d916191bfd, 0xecac4bd0d7c1c25, 0x831a0a602a844a5]]
def HTl5 : List ℕ := [fw [0x4025d4b13f6dab82, 0x3ef7a87e3e43c47d, 0x3bfe76a83ba4046e, 0x3573ce143361ca63, 0x33439d7931ed59ec, 0x31b252b4301e42be, 0x2fb146372f21a31a, 0x2ee17f692ed8a000, 0x2e8a65ad2c94a697, 0x2c3443222b7f24e2, 0x2b7367332b49b5fc, 0x2a6f1ad429b2bbf6, 0x27db2c3e26fc9143, 0x24f06f5524d92815, 0x23e941482383df09, 0x2305fbea22c99761, 0x21e0dea31d74f5bd, 0x1ac63d421a3b32a6, 0x19ccff2918f071ef, 0x17cd843316b1c296, 0x1645e0d015e57d5b, 0x1592c5ce1447ab27, 0x144594e31262d8bc, 0x11ba1b270f636b56, 0xf6261ed0ec66969, 0xdbcabd50d05193f, 0xcd5cd6d0c5f171d, 0x9ca47d4094c48a6, 0x8d7b95907cd6dc1, 0x58fde2104b17f63, 0x49d00a701f09d81, 0x11f69a700290ecd], fw [0x7d7efdac7d5728aa, 0x7d05009a7c2fbcc9, 0x7a98ef9578600227, 0x77caa2b1764a3c05, 0x74a6604f73dfc19a, 0x734f58ad729962b1, 0x720d6ca971c7361a, 0x70a5018e6fa1d5ae, 0x6f49305e6f35d26f, 0x6f083e146e3295ad, 0x6e2313e06e06c657, 0x6dcc055b6dc0396d, 0x6d1df3d66af59865, 0x68ff95ae68ab29db, 0x68a8132e6889f767, 0x636d346762e1ba9d, 0x620a84fc61a16f4d, 0x5ffeb65d5fcb3b29, 0x5e5803555e165c65, 0x5d15f3235c1ab598, 0x5acafec55a6d5def, 0x59c14131598c2beb, 0x5930d84458192033, 0x5460aad653d2031d, 0x51e548e2518e779f, 0x4f5a96824ed79c74, 0x4e9656f54cecf835, 0x4c5f087d4bb9d083, 0x4b94ac564a3cc327, 0x49b0902a49aff096, 0x45e035f445b9fad1, 0x41fba64a407c3fc1], fw [0xcc467287cbf70642, 0xcb60855ecabab097, 0xca26e6dbc9a9366d, 0xc98048e5c82e7eb6, 0xc6fe5e47c4a9361b, 0xc2e648d3c23170ba, 0xc12f31e1c09b2418, 0xbf86ae91be0e7ae4, 0xbd47b345bb27d46d, 0xba27a93cb9d14882, 0xb891d36eb820cbde, 0xb7589670b6e953f3, 0xb511bf97b4e07803, 0xb4d84647b14204f5, 0xac663b78ab2e1d00, 0xaadbcf7baa4c5e51, 0xa540dcfea53ebe07, 0xa32069bca0e25fd2, 0x9e8c618b9c95c128, 0x9af33f2e9aceaa68, 0x994fb05d98296c8d, 0x97f7b9fd97a25661, 0x978354d09608eaca, 0x95aeb28393d540a9, 0x927e8290923c734c, 0x91be902d8e282fc8, 0x8de710248d9ec434, 0x8c2bed128a3380b6, 0x899051478983bfa4, 0x85e42958856ad699, 0x8377381e81df5a72, 0x8159e47b7d94ca28], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff5ea86afef4b687, 0xfe12580efd1e2ea7, 0xfc5d12f5fba7ddb0, 0xfad887d6fabbf826, 0xf9d21c2bf681a317, 0xf5f3a808f4314f92, 0xf341ec78f31e3af4, 0xf2b48d5ff22fcc61, 0xf0951141ef9f6f0d, 0xef9f3c8feba3899f, 0xeaeceb83ead0a3db, 0xea08db63e83b296f, 0xe582557be489c20f, 0xe44bee89e2ffae3e, 0xe11cdeb0e0cb59bd, 0xe0ba076de0b65265, 0xe0a57ea6e09d77bd, 0xdd3da4c7dd37818e, 0xdcdba823db37efe5, 0xdaf7fbe2da12cf29, 0xd91f2f34d8f572e5, 0xd7016689d3e39673, 0xd3ba159cd1c3ab79, 0xd0ddcf17d0c3193f, 0xd00eda2dcfea5afa, 0xceaae06dce06062f]]
def HTl6 : List ℕ := [fw [0xd3e9eb40d357099, 0xd2f0a830d1c2e15, 0xd0ac8a80cebc385, 0xca8bf850c59de84, 0xc2391960be41d79, 0xad43a8c0a901032, 0xa8fac6e0a6e0703, 0x9de5d39097a4ad0, 0x950eac408dba9cd, 0x8c7c26b08ba69e0, 0x88aec9b084b4952, 0x84528e9081a8a9e, 0x8157e7407cb06c6, 0x7c3852a07a7eb69, 0x73ee12306c00de3, 0x6b4dc720679696e, 0x66aa4ba0649821c, 0x5d8664405bf9992, 0x59bbde0058af13b, 0x57c23ff054cc1f8, 0x541f6700537efb2, 0x4d30bf504ab6f0a, 0x47fb12e0442b034, 0x3f00db5038a0e7d, 0x2f38d9902f34d4e, 0x2d6621b02af0e73, 0x2a9aecc02347c5b, 0x1ea677101e3ebc7, 0x1de783f01723bce, 0x11f69a700f092a2, 0x9825c000775b7b, 0x5e458100588c0c], fw [0x1beb24f01ba2dec1, 0x1b90bc371b3db6e0, 0x1b19eab51af18143, 0x1af0f5471adb86f2, 0x1a95dbe41a7854ad, 0x1a17f8c51a0834a3, 0x19e33b7c195a00e2, 0x189780e01891d467, 0x18483591180753ab, 0x17fad1df17a4f42c, 0x176ad699173a512d, 0x16fac3d216f4dfce, 0x16a89a0b1677d7af, 0x165467bd160ed52e, 0x15fbe6dc15e8c8f6, 0x15819a721561027a, 0x1445285214379909, 0x1420a963132e6232, 0x132cc19a12dbe96a, 0x127441be1268ac21, 0x1215ace211aad12c, 0x11a623b3118a12c1, 0x1174d0e5109d2d3e, 0x109318e91056ab25, 0x10401e2d10232a3b, 0xfe853420faf8cba, 0xf8b97ad0f451274, 0xf2b2be80eaa5db5, 0xe0e58e30ddb168a, 0xd9dbfd80d7dbbf7, 0xd6e78230d6a06cb, 0xd46f52a0d450c12], fw [0x27f996f327ed1078, 0x27d5d55d27c396ac, 0x27c0a96527941846, 0x2771c31527638c7b, 0x276387c5273b9d10, 0x26fc914326ebf305, 0x26b6718d26b1218b, 0x264211ff26371909, 0x261936e52615bf66, 0x2611d9dc25e9bec2, 0x25d1f66125949edd, 0x252255142502dda8, 0x244be59d23ec859f, 0x23b8cc92232e8959, 0x22fea832228745b8, 0x22637d6722538364, 0x22446fee22421f3a, 0x222395ca2213e6d5, 0x21c66bd221b23bd3, 0x21a5d30b2082cdef, 0x207d3a631fef930b, 0x1fa041831ec27d95, 0x1eb68b121e6cf2cc, 0x1e675bfc1e442c33, 0x1e199a491e1036e7, 0x1e0e8e1e1ddae350, 0x1dd815a01da6423a, 0x1d8132f91d705804, 0x1d36deb41cf4e284, 0x1cec9c141cea35b8, 0x1cdf10511cc82f35, 0x1c2688af1c026c30], fw [0x3821d41e37e849f2, 0x37be7b3737a76487, 0x378a03ac377211bc, 0x372c00ad3609a559, 0x35bfb58f358e6dfb, 0x35512919349a542c, 0x345cacd4345a0600, 0x33ecafa433bf1dcb, 0x334413a933221727, 0x32e0b10f32b60149, 0x326da6473253bd2f, 0x3234600031effaed, 0x31c07577316fa260, 0x311c877d30d71e62, 0x30cd1e0a30c71a74, 0x30c04a463096a574, 0x303329122ff76e7a, 0x2f69a8292e64a55e, 0x2e5688032e561972, 0x2dff98f52deef5c3, 0x2dd107412d1bd3eb, 0x2cc4ba2f2ca2450a, 0x2c6126192c5d9d7a, 0x2c14c7ad2bf77234, 0x2b829b742b5aacb1, 0x2afbe5b82ace01b6, 0x29ebccca29bd820d, 0x29b9796429b70a89, 0x2991e65c296516dc, 0x294c1949291a5cbf, 0x28f0e69e28afe197, 0x28a1452728080618], fw [0x44f0c41e44e89262, 0x44c63c2e43b14991, 0x43ab33ad4394d3dc, 0x436a99b2432dcb1f, 0x43137ff6430a93bb, 0x42312b5442268681, 0x420b63e041aed090, 0x4193cf964190437e, 0x41776a0a41733684, 0x41721694412b7659, 0x41233ecc41095f2b, 0x40e2c67240d9362a, 0x40bf87e5405f320b, 0x4037b74e40083f2b, 0x3fb6e7873f9fa492, 0x3f5a0bab3f4f8667, 0x3f40d57d3efe016e, 0x3ebf9be63e6a6606, 0x3e3bd63f3e2d39eb, 0x3dc088dc3da80004, 0x3d3832f13cf94f6c, 0x3ca373a23c6b09d7, 0x3c649faa3c609fa3, 0x3c5bbc673c13966b, 0x3b3d0d2c3af755ac, 0x3aefe1443a8f5692, 0x3a85eba63a5caa6c, 0x3a472afa3a17ef9e, 0x3a056bfe39ecdd59, 0x39cf748639c9f383, 0x39b6f77738a835a7, 0x38725b913862ac9c], fw [0x512d22fa5126d778, 0x50ab703350969cb7, 0x506f70a9505edaba, 0x500f21d5500405cc, 0x4f9a99f04f70430d, 0x4f6fa9824f65f4c7, 0x4f13ffa44eff193b, 0x4ed800f74e810eb0, 0x4e7d64614e640247, 0x4e2598584e2230e3, 0x4e1d1aee4dc6f46a, 0x4d285cad4d011f27, 0x4cd6af944ca317e0, 0x4c723d984c0e7b56, 0x4c0693da4bc93f61, 0x4ba0886b4b6503ba, 0x4b39c6024b169052, 0x4b10bcc84b084655, 0x4b033de34ae53704, 0x4a9447a54a51a97b, 0x4a3cc3274a290efa, 0x4a0e4e6449b0902a, 0x49a05d38497d9ecb, 0x49685b52491fa969, 0x48e9cd9648c07ec0, 0x48b3260d488325c7, 0x48669a33486690f6, 0x480a42c647767021, 0x4764d0fa46fccfb4, 0x46d96cf8466c68ac, 0x45a11bdd459b253d, 0x45220bb244f50e9a], fw [0x5e71f2545e5c3351, 0x5e2511f65daaec02, 0x5d2a98f25c60dad9, 0x5c4d9de35c4ab94c, 0x5be9eb045bcfbc04, 0x5b92042e5b70d179, 0x5b5462b05b49f6c2, 0x5b3ea3da5b12eae5, 0x5aceda3a5a4dec2d, 0x59d4f50159c97edd, 0x598c2beb5964af8b, 0x592513dc591c81d7, 0x58adeb02584efd34, 0x580cdde057df0945, 0x57c6806d577a3c20, 0x5763fac756cdf9ac, 0x56c1f40b56360155, 0x56345d6755e9042c, 0x55a9169b5573738c, 0x550e61ad550cb48e, 0x54df2a795498c912, 0x547b2ad554247e88, 0x54007c2a53f6c5cb, 0x53e873ec53bf8dac, 0x53bc101553b89256, 0x53645e6c53409f04, 0x5339598453302d52, 0x5321eb815267fc07, 0x52487653523c8110, 0x5226122851dcfba0, 0x51cf2d2c519f7960, 0x517c4f6b51714b04], fw [0x69229e0069219497, 0x68ce490868a1b5b5, 0x68910c0b6887a89d, 0x6872fcf26840b14c, 0x683ba27167f5f096, 0x67d2735867a71372, 0x678d8b4d6746dd16, 0x6735fd786730ac49, 0x66d5d17166a6a277, 0x669e8c79664e496f, 0x65bf121165bf08d4, 0x653ae84f653510bb, 0x6526c6be64ea8650, 0x64df03e964b2c80e, 0x64a5a5b36454437a, 0x6448c367641878f2, 0x64171cad64061598, 0x638d27f9634fe4ee, 0x634713736321c4f9, 0x631f713e62ece505, 0x62e8a5f56281a74b, 0x62330c9262170d21, 0x61e9991561df70ef, 0x61dea7e661bd5255, 0x617af88a6164485d, 0x613efc0760fb2ae2, 0x606d8af9606ab490, 0x5ffeb65d5fd81822, 0x5fd70cff5fb18a01, 0x5f408c1b5f2ca143, 0x5f0f44875f0712cb, 0x5ee79a775ee26955], fw [0x745c3aa4744df592, 0x740624d073e80883, 0x73e7ff4673b6b7b2, 0x73ae8f3373ae85f6, 0x73832ff4734f58ad, 0x732388fe72a1a8cb, 0x721dd4a4721aed48, 0x71ee5d1b719c7e6b, 0x7198bc89718ef65e, 0x7108962970fe00ee, 0x70c69e80703761d7, 0x7035955d701c5b3e, 0x701a2cd970184de1, 0x701844a47008ff56, 0x6fe11bb56f5b20c8, 0x6f17f6a26f09645d, 0x6eae5ba46ea01978, 0x6e4c012d6e460087, 0x6e4568f06e15dcbf, 0x6e1546346db9b939, 0x6d38db876c867c70, 0x6c8371da6c5b0179, 0x6c3a63766c25ee45, 0x6c1101086bc8899d, 0x6bc46acb6bbf739f, 0x6bb463f36b8fcb6d, 0x6b3a20306b03bd96, 0x6ac9f09c6ab14967, 0x6aa70bb16a9497b6, 0x6a75ae4e6a35a17b, 0x6a22863569b7fdb7, 0x69b57b156958589c], fw [0x817027108165803c, 0x815b20af814f2cb2, 0x80aa75ce8075188b, 0x8073fcd18044d6ff, 0x7f8c5a817f7c9e05, 0x7f7163c77f705a5e, 0x7df3f8097d57fba8, 0x7d1311b07d088a83, 0x7d051afa7ceb2d60, 0x7c78d6777c607faf, 0x7c5193497c518cfb, 0x7c1d8ebd7be91b40, 0x7bda37877baf4411, 0x7b8868f37b588f5f, 0x7b1b2f8f7b122cfc, 0x7aed66ae7a8934f9, 0x7a3da6b17a383169, 0x79e8bc3479e8758d, 0x79e0a53779bb65e0, 0x7958534479153ba9, 0x78f079347872cc4d, 0x77b4ec0877a13dc1, 0x778730d07777c846, 0x7720b03876fdfd16, 0x76e9b27d7661b992, 0x7625d2c675f4f403, 0x75edf53d75b83b51, 0x75b544fa758f51e2, 0x757b670a75545cf3, 0x75312f1c74df87b5, 0x74c13a1674aaf918, 0x748482fa7465118e], fw [0x91a02b6590c9ea98, 0x9084f3549029c881, 0x9015b9988fd3c563, 0x8fcca6618fb121ff, 0x8f6593ed8f419bc5, 0x8f3f3efb8f3e2f86, 0x8efbeee58e7abb0d, 0x8e58d5c68e26df37, 0x8dbe96948db222e8, 0x8d44c71e8c6d5f10, 0x8c5029318c45fef6, 0x8c2164a68bbabe38, 0x8bb82bb58bad76c7, 0x8b3e9b368b1f8e5c, 0x8ae51ee98acd45f1, 0x8a7297008a55e240, 0x8a36ce4a8a36c50d, 0x8a1f1233899de52f, 0x8913b50088cc84e0, 0x88801c45886dd538, 0x886b7a1988499857, 0x8814215387fdef9e, 0x879e1cf2877b2081, 0x8770b62987664e12, 0x87575bf086845b24, 0x858117588566bc69, 0x84c58c1a84942eb7, 0x84866425847517fe, 0x8469d4758407b02d, 0x83e126ab833e1704, 0x8226dded82265ce4, 0x81dc368c81da7f75], fw [0x9eba3fe09e985e1e, 0x9e67d93e9e50b2e5, 0x9e4689dc9e0b73b4, 0x9dc4f8dd9d83e897, 0x9c9cb68a9c95c128, 0x9c4b92dd9c16a982, 0x9c0e01ab9b876bd1, 0x9b8713e49b7040e2, 0x9ac3ddc59a3b2fb7, 0x9a3507019a0e2f94, 0x9a0dd81c99767a53, 0x99749a1599360e1b, 0x98d4748798c2c742, 0x98c21326989ebeff, 0x9831fb0197efaf55, 0x97e58d97977dfdfd, 0x976afa8e971ff5e6, 0x971b25ae9717feb3, 0x970666a796f93b95, 0x966d88bb9632c563, 0x95cf053e95bda952, 0x95a9649b958fdc71, 0x9539aff894f25884, 0x94a2324793fa0ed8, 0x93862bcb937a2a25, 0x935469c4930ef99d, 0x92ddb20992d5804d, 0x92c79c3e929d9c18, 0x929cffe0929b6b34, 0x927e829092228fd9, 0x9204dd699201fd62, 0x91ec777191a5b139], fw [0xab25e9d8aaade83b, 0xaa6fcefba9f44048, 0xa9e196bca9d297cc, 0xa9c63502a9c4d12a, 0xa95dbf64a93987ac, 0xa8c573eba82d9ef6, 0xa7c43a5fa7bb5e9b, 0xa7b34535a7896d49, 0xa781fda1a7555853, 0xa73e8783a712e1f9, 0xa69f8209a68bdf79, 0xa6647f5fa6597a2b, 0xa64080bca628d816, 0xa611dc1aa5e00cc9, 0xa5de2feaa5d93ea1, 0xa5bdbe1aa5a6f46f, 0xa59a21dfa4d7ed6f, 0xa4c058c6a458952a, 0xa455e0f9a4472b1e, 0xa400e8afa3e38a93, 0xa3c5425aa352e86f, 0xa3222e38a2f5737a, 0xa299aedea289a3f6, 0xa2702a6da23d8c75, 0xa1fae976a1e464f7, 0xa1ddc3eba1d739cd, 0xa1ca673da19cb28d, 0xa18f3692a079ecc2, 0xa04e09f8a042c51b, 0xa035e0a1a022748c, 0x9fcd83e49fc0f5e2, 0x9f8c92149ebc9aff], fw [0xba240f92b9ff7ec9, 0xb9980c15b93529eb, 0xb8f78a7ab8b92ecd, 0xb8a85bdab8a4c42f, 0xb7fe44b0b7eb7854, 0xb7a992d8b7057f73, 0xb6fa55b4b690ceb5, 0xb68f94f1b65454f0, 0xb63a36d7b537f63a, 0xb5226808b511bf97, 0xb47bed27b45f0c46, 0xb459b020b3f4e2fb, 0xb3f04472b3c60dd7, 0xb3bc08a6b363064a, 0xb33ce287b1d852dd, 0xb1d6018cb1b57ed7, 0xb157abf7b14204f5, 0xb139a617b07e11b8, 0xb058dd1fb0449a22, 0xb0062621aff3472e, 0xaff01be9afdd9a16, 0xaf6b50f0af60b574, 0xaf10e22aaf10d8ed, 0xaf084112af027d5c, 0xaee04be2aedb915d, 0xaed27112aec435a5, 0xaebd5aa4aeb727eb, 0xae0c1433ad8541d3, 0xad7f986aacb8bc18, 0xac79f2e9ac6e453b, 0xac0c6f19abc449d3, 0xab4b66f6ab388670], fw [0xc7ea7b4fc7dab1e3, 0xc7a3c23cc771e975, 0xc7415e7bc7032cfc, 0xc6ea35c4c610379b, 0xc5ed87bdc592596c, 0xc5659718c55706d9, 0xc526363ec4c6c5a6, 0xc49e72edc4604c4e, 0xc42693ddc3f11835, 0xc387bf0dc35144d5, 0xc34775c2c2f7a982, 0xc249288fc1c83e40, 0xc1814aa9c14cbaf9, 0xc141588bc111a9f5, 0xc0fd1136c065d47a, 0xc05ded10c0305c83, 0xbfa67d06bf917f00, 0xbf33af2dbf15da9b, 0xbed5789abec8ba80, 0xbeb38c6bbea7217d, 0xbe9c15edbe75d9e9, 0xbe746162be020afc, 0xbe0160e9bdbed62f, 0xbdbb7422bd81b930, 0xbca8245fbca179eb, 0xbca024e9bc5e8560, 0xbbf5ba36bbe8e7a6, 0xbbbb32f6bb9350a4, 0xbb85ca62bb34bb94, 0xbb3352a4baeeaea5, 0xbad766dbba8cfea0, 0xba688875ba65f262], fw [0xd48472cbd4249996, 0xd3f0e20ed3dc4b2f, 0xd36b73a4d362cf47, 0xd3600cc5d35e6c74, 0xd31bd48dd3011de4, 0xd2e0b6b6d2d7af36, 0xd2a97e27d22b3cff, 0xd21c5c42d209f8bd, 0xd1d5a1ddd17388e9, 0xd13320cbd1273ab5, 0xd1211bc3d0eba0d5, 0xd0ea37d3d0be53a4, 0xd0905ad1d072d559, 0xcfe462e2cf07f494, 0xceb458f1ce924b47, 0xce589320ce354e12, 0xce136364cdeea7e1, 0xcdcb2a34cda3ce47, 0xcda319cbccf1b0f2, 0xccee9902ccc8f1c1, 0xccba21a4cca6e322, 0xcc92eb7fcc219d40, 0xcb79f6b3cb762c60, 0xcb6f5827cb60855e, 0xcb115f3bcaee22d8, 0xcad2e79eca9c9221, 0xca80103fc921f650, 0xc9054cbec9001203, 0xc8f50519c8e2b60e, 0xc8d5a854c8a62d37, 0xc867620fc84de359, 0xc8429135c82718a4], fw [0xe240b026e1bb23f4, 0xe12e2ea8e121ad65, 0xe0cfce16e0c92d9c, 0xe05cdbc4dfe74745, 0xdfd1743ddf99d73b, 0xdf864a44df841781, 0xdf43cae0df1943d6, 0xdeec6d4fded7cc3f, 0xdea5d437de8411d9, 0xde6e30adde67ff2c, 0xde3355cbde2648ce, 0xddec9a13ddae7c4d, 0xdc601c5fdc4b3567, 0xdbe11f33dbae3dc0, 0xdb72923ddb5ebbc1, 0xdb355abfdb158b6d, 0xdaf7fbe2dab45737, 0xda5a4cfbda429487, 0xd9c5e49ad9a1fd42, 0xd9a00a9cd8e5e5a1, 0xd8a3dc35d84fedf9, 0xd84d23abd7f6a46d, 0xd7e823bcd7de718e, 0xd7dd5698d7cf5631, 0xd7939844d77b7093, 0xd72fc767d6bea552, 0xd69f997cd68f2aea, 0xd68b2be5d64c6549, 0xd5d86427d5519e7a, 0xd54ca8b3d5243e61, 0xd5162affd4f5f081, 0xd4f5e744d4ab0e15], fw [0xf06ae5b2f03841b3, 0xf01a0568effabc50, 0xefb75528ef4c08e4, 0xef34ab68eeee08b3, 0xeee8e40eeeb2491d, 0xee9be972ee4319ff, 0xee30eb62ee26a87b, 0xed839d84ed7e8d2e, 0xeca4c7cdec73a1c9, 0xec20dad5ebf60612, 0xebb9e5d6eb3f9c2c, 0xeb195f37eb0a213e, 0xeac9200fea4bb44b, 0xea08db63e9fb3d60, 0xe9d7e2e6e9ac92a7, 0xe92674fde8f965d6, 0xe8d50d2be8963a46, 0xe8581b28e8190af1, 0xe7c24eb0e7a642ce, 0xe77202eae70d196b, 0xe6edf35ce6d94152, 0xe6d2b02ae6b16be8, 0xe6afeabce679a552, 0xe63fc513e58aa56e, 0xe52fdfa4e4dfc9e6, 0xe4baa7fee46a4c7c, 0xe44f997de3af67bf, 0xe3787c36e35bcc1c, 0xe34260bbe34076b9, 0xe3391aa1e3157e7f, 0xe2e0301ae29ac17b, 0xe2835a8ee2679538], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff97857ffc0d262, 0xff5c655afe6f9659, 0xfdf50895fddc5171, 0xfdcde828fd79062a, 0xfd5e4f0efd1b1408, 0xfcfeb083fcf369a4, 0xfcdf9c66fca1daf7, 0xfc69c1dbfbdd666e, 0xfbb48c96fb9c0351, 0xfb722fbefb51c0c3, 0xfb0f752cfad887d6, 0xfabbf826fa1d83f3, 0xf9c34137f8f64ca8, 0xf7dbc16bf73e84a0, 0xf727b1c7f6e483f2, 0xf6bc02dcf662cdfe, 0xf60b18b8f5e89d02, 0xf5269206f4d2d7a0, 0xf48c60bcf43327b8, 0xf4314f92f3d602f9, 0xf2ec483af26ba414, 0xf242cee4f23a5c80, 0xf2322ac4f2133287, 0xf1d0787ef1c59d0b, 0xf17c40faf109c9f7]]
def HTl7 : List ℕ := [fw [0xe7ce3770dcd2fc9, 0xdc87c4a0db3c6b8, 0xd66e22f0d53a410, 0xd51d10a0d3e4764, 0xd0ac8a80ced7439, 0xc287d7b0bd5d62a, 0xb9674bf0b8f3294, 0xb6e48490b6dc88b, 0xb498d280b250eb6, 0xb2279170afdb2c9, 0xaafcdbf0a8141e9, 0xa22d64309f8c1a8, 0x9e0568509ca9574, 0x96c0c7808ff4ea9, 0x8d420a608ba69e0, 0x8a45afd0888cd38, 0x84528e9083e9b01, 0x83e469f08392dce, 0x82016e307e906d0, 0x76250e2066fddf5, 0x649821c05f2aa0e, 0x5e5251405a7c7db, 0x56d705e056cfdc0, 0x541b76904ce30a6, 0x47cb8b104025809, 0x3fa339603f00db5, 0x3eb7de9031ea08c, 0x30017ae02f38d99, 0x2ba05b002801ac0, 0x211ecf5018c300b, 0x1076b0300637897, 0x2a78f400100d73], fw [0x1c47650d1c157f36, 0x1bc8152f1b90bc37, 0x1b2632731a48f95d, 0x1a14e3891a065882, 0x19f68a5019e92a94, 0x19cc8e8719242bdc, 0x18a4be46187acdb1, 0x184e132d1833b08b, 0x18071e7317fad1df, 0x17f91088173f334d, 0x16b23e5e1644c2bf, 0x15fdc0b7158b3ff0, 0x156f4bc21544dae5, 0x1538561015328a1a, 0x14dccc4514afa3bb, 0x14a414be1449b33b, 0x1406df5f13e4a15c, 0x13ad622e136f78ab, 0x132e623212e433e7, 0x12b67521127e22e3, 0x124f36e71216deb3, 0x1208e1ec11c00f88, 0x118dd09e11879fe5, 0x1164c9fc115ca785, 0x114787bc11414daf, 0x10961c25106e7ab4, 0x10581fe810500164, 0x104c89d90f74b5b8, 0xf4512740f376009, 0xef233b90ecd6d6b, 0xebef3180eaa08aa, 0xe93df7a0e830ffe], fw [0x2bac51072b95fe15, 0x2b59b1892b5366e3, 0x2b12f96b2ae66d64, 0x2add820629d9fd45, 0x29d58391293cde93, 0x28a9cd6628264900, 0x280b886a27f996f3, 0x27ebfff927d24721, 0x27c8cf6f27c396ac, 0x27659558275de84c, 0x275a30e22716b2c2, 0x26c90508269ec72b, 0x262a103a260c3d27, 0x2540f980251c3332, 0x24e6f4ee2493b56d, 0x2417421123f2bfc3, 0x23f1e911238a7640, 0x2330826f232a8329, 0x22d604d42294984f, 0x2288f37b225f05b9, 0x225cc70822497f68, 0x21be8ae22195c826, 0x2148c06420b6767a, 0x207b79dc202e655a, 0x20153bb61fec6f03, 0x1fc179ba1faffa3b, 0x1f9a94a81f55db2c, 0x1f5556eb1f249847, 0x1ed9bb851e0e8e1e, 0x1dedf95d1dab48e1, 0x1d6821dc1cf1c970, 0x1cc82f351c513f72], fw [0x3ea3c1743e998769, 0x3e8deef83e6a6606, 0x3dc088dc3daec407, 0x3da8f6a93c8a3f04, 0x3c609fa33c171f8f, 0x3c0f809c3c0243f2, 0x3b9644af3b77985b, 0x3b1e788a3ad4f6e3, 0x3ad14feb3abe3456, 0x3a4ef90c39ffe72a, 0x39e86cab39c3a65d, 0x39b1148f3977495d, 0x393bdde039292f54, 0x391024eb38d73ae2, 0x38c4811338beb53c, 0x3862ac9c384b2633, 0x382731db37fdc1f6, 0x37f2858937268071, 0x372486a035b66dec, 0x34f661d134577739, 0x33bf1dcb33ad8aa1, 0x33a0fc9f3392824c, 0x337c430d330b9bb3, 0x32c1dd4631845b75, 0x315a7c9b313dd90a, 0x30c71a742fddcfff, 0x2fd141fd2f5a88c1, 0x2ef665772ef06c88, 0x2e5619722de96937, 0x2d8df9142d81adb9, 0x2d15855b2ca5ed66, 0x2c7a9e672c42c890], fw [0x4ee5c4b54e75f7a2, 0x4e6d055d4e47c1d8, 0x4e1766df4d569fc3, 0x4d28e3c64cd761d5, 0x4c81d9b74c493b33, 0x4c0e7b564bea3f84, 0x4ba39cbf4b96167d, 0x4ab7e2c44a9d4abb, 0x4a80abe04a7f79e8, 0x49fc506849fb7051, 0x49efc26649a3f67a, 0x4900f79c488325c7, 0x482e8dbf482e1f09, 0x47d04b2f47afe74b, 0x4710388546d7cad1, 0x4684e2a345fad98d, 0x45f69e7b45d4d6a3, 0x45a38b3e4533377e, 0x45220bb2445b6045, 0x440803464400908d, 0x43d5d3dc436a99b2, 0x435a7051433fd19b, 0x42f5a54142a982ef, 0x42517d80423281af, 0x4226868141e6e1fd, 0x41ad4c464186c3e2, 0x414a60ef4135332b, 0x40e16db040da707b, 0x4059f9a6404d31cb, 0x40410f5c4037b74e, 0x40083f2b3f7d8540, 0x3f3d71593f3c360d], fw [0x5e9735915e459a2d, 0x5e3ee3d85e1f10f6, 0x5e033b135ddb764f, 0x5d105ca95c6a087d, 0x5c2dea165c20e715, 0x5bd281db5b90d116, 0x5b70d1795b31fa1d, 0x5b02f5915acc2f58, 0x5aa91a085aa24cb8, 0x5a9e040c5a910e92, 0x5a523d825a441a35, 0x5945096d59336285, 0x590f670259063cfb, 0x58eaa0b458c68c64, 0x58c268f5585e2f74, 0x584907c957e5af93, 0x57df094557c6806d, 0x57bea4b1577a3c20, 0x572a255f56ba49ef, 0x56b8373d56a8bf6d, 0x55dca65655b7019e, 0x55368259550e61ad, 0x54dcb4bf54c475ee, 0x54a183b0547b2ad5, 0x5367af7d53069c90, 0x52b57f57525069d4, 0x51dc8a6f50be0d1c, 0x5049b8d74febe6a9, 0x4fe2c20a4fc60f24, 0x4f7357614f6fa982, 0x4f65d11f4f3f68e2, 0x4f39de114f06b9f3], fw [0x6af118956acbc8c2, 0x6ac9f09c6a0be101, 0x69bfd80e69ae6308, 0x6992c9e0698427ea, 0x697eee146904451e, 0x68dc6c1d68cacbce, 0x68b42850687044a8, 0x682b503667fd62eb, 0x67ef707f67eebda9, 0x67e95e786745b147, 0x67137cfb66befb59, 0x66bb9d8465c21d28, 0x65bf08d465b496e6, 0x6545155365348a7c, 0x6526c6be6520c0ff, 0x64bbcb2464b2c80e, 0x645848076452aa21, 0x641461d063c4699f, 0x6385be816336a5e0, 0x631d6acd627d54d1, 0x625cc225621554cf, 0x61c98d8f61ab30f1, 0x618f1086618a3970, 0x61755ab160a8f87e, 0x6091bcfd5ff4aefd, 0x5fcc63045fc75593, 0x5f66c2be5f5f55ef, 0x5f5f29ec5f565e97, 0x5f521d6f5f408c1b, 0x5f2edb505f26ed13, 0x5f0f44875f0712cb, 0x5ebf2a1e5ea3c393], fw [0x79718acd79633e4f, 0x78f4d76578ce4c80, 0x78a80c9e7890779c, 0x78641a9677f9f6b8, 0x77d29acb77b21a42, 0x77756388770a7a21, 0x76f7be4576eb37e7, 0x76e52f5176a66332, 0x769e42fb76479bf5, 0x7625d2c67620b6e3, 0x75d5d28175ad6434, 0x758f51e27566d4c3, 0x7503a0ad7503192f, 0x74cbf639742849bf, 0x73e7ff4673dc0572, 0x739b613c736389d6, 0x72f4c14472c68421, 0x727cafdd7277e153, 0x7250fc41724e376a, 0x71f9d2c87198bc89, 0x7177642b71702aff, 0x70f2a21270f214ba, 0x70baf5ba70501b95, 0x701844a46fe71b04, 0x6f5502c26f4004f3, 0x6ea2681c6e992dab, 0x6e7e7cc86e1eeabf, 0x6e1546346df089f1, 0x6d0b41a46d021509, 0x6cc38ca66c6fa595, 0x6bbe784b6b9a8f44, 0x6b70250f6b503298], fw [0x8a770f868a36ce4a, 0x8a36c50d8a0e47ee, 0x89e8af7088d731f1, 0x88ab2241889cfd31, 0x8782f37787575bf0, 0x8724230886ef4c2a, 0x86c23fcf86ac8cd2, 0x869eb70b8632ca46, 0x862fa98186065d6e, 0x8566bc6984942eb7, 0x843b151c83fc75ed, 0x83cf083a832c0fa1, 0x82d5277582d2a8b9, 0x82c8eacb82a428f7, 0x824465248220d226, 0x820d3e128207dee1, 0x818890108163a441, 0x81284d7381149160, 0x80c4e59d80901e85, 0x8078b871802ffd0e, 0x7f8b0fd17f5c54ff, 0x7f530ae57ef93029, 0x7e80b3ef7e0da358, 0x7dd782287dce2b8a, 0x7dcabdea7dbe2fe8, 0x7dabb8497d93e99f, 0x7d462ff27cfc477d, 0x7cc9ab4b7ba2556d, 0x7b93db1a7b4d5ea2, 0x7b36baff7a699990, 0x7a6990537a5c0a11, 0x7a4baf407a132f66], fw [0x98f2eebe98afb3a1, 0x98988857988a38a6, 0x986ccf62983e7410, 0x97b26a0897a7d0aa, 0x977a1be496d35406, 0x96b8a4f296b4b13d, 0x95fcc18f958bd53a, 0x955b1e9a94d74cb9, 0x94c0e7fb94a8d7ec, 0x943e73b194262db3, 0x93fa7e1093bcf431, 0x9398c4e593353040, 0x930ef99d93039964, 0x92beb64192a10fb2, 0x92787237926cb6a2, 0x926b5f4a9268462a, 0x91f11b3491ed7e78, 0x915b929b909a8381, 0x9049c898903b4e45, 0x8fd5ec568f75674b, 0x8f3f3efb8f33cc6d, 0x8ebaa2918e7abb0d, 0x8e67920b8e46e7b5, 0x8dfa85db8d0b8dc1, 0x8ced08c28ce160d9, 0x8cc787cd8ca169e3, 0x8c9b1fd78c9661bc, 0x8c7a0df68c6f7caa, 0x8bd748de8b9f3170, 0x8b9a32f88b089c50, 0x8ae51ee98addc957, 0x8a9c31088a772cef], fw [0xabe60125abc8643a, 0xaba1084dab4add51, 0xab3a7d70ab29ab86, 0xaaf54dd9aac62bc7, 0xaa3f3e3ea9dd5657, 0xa95dbf64a8d3a756, 0xa869a8d2a85da213, 0xa74882dda698979c, 0xa6988e5fa68bdf79, 0xa6891809a6647f5f, 0xa64b1d5fa5e18d1a, 0xa53e9881a48fe1f5, 0xa48663e7a45e9f05, 0xa400e8afa3f96ea2, 0xa3b92542a39d3b88, 0xa33d8606a3237044, 0xa3101c9aa29fcdb1, 0xa1b6a383a1aec7a4, 0xa1ae27f7a15dde50, 0xa1567e4ba1429302, 0xa13dd4e7a116efd5, 0xa0f5f8099f570184, 0x9f3e92919eb44144, 0x9e98e0849e683dc1, 0x9d82f7e49d724eb2, 0x9d44705c9cd2b2a0, 0x9ccbd1259cc71284, 0x9ca1e8bb9c9a8165, 0x9bffee419bca3710, 0x9ae486a29ac3ddc5, 0x99908aaa99830468, 0x997ad5689917b092], fw [0xbc0b9d21bbf5ba36, 0xbbe8e7a6bb40018a, 0xbafadc78baf3e768, 0xba6570a4b9fc18e0, 0xb97562f2b9722aae, 0xb8e2e460b8b19ccc, 0xb871e935b86c1179, 0xb8474b2bb7eb7854, 0xb7425a0ab72ebc34, 0xb6a1163bb68ff543, 0xb67dc257b5fb29b5, 0xb5e8529eb5dbab94, 0xb55dfde5b51329be, 0xb503070bb326a305, 0xb3217867b31ffbca, 0xb2e59d5db2a398a9, 0xb1b81c58b0ca3c70, 0xb0813f5fb04f987c, 0xb043764bafcb2ba8, 0xafa2dd10af70c2ef, 0xaf64aa70af62489c, 0xaf52831faf10d8ed, 0xaedde717aeda3b89, 0xaeaf94b9ae8a8630, 0xae453fb0ae275000, 0xae224893ae1e57f7, 0xade861b6ade19ce8, 0xadbf23bdadaf587d, 0xad741156ad352b18, 0xad2219cdacfa81ce, 0xacf87bfeac59dd33, 0xac328818abfb7106], fw [0xcc279fc0cb87df53, 0xcb86c43fcb80d78a, 0xcb72a23fcb60855e, 0xcb521874caf24d92, 0xcaa7a933ca9c9221, 0xca8a3dddc9e9ac11, 0xc9aa7a36c96c49dd, 0xc86bbc74c8381a65, 0xc806e21fc7d45e55, 0xc7cd5e47c7c1abaf, 0xc7a3c23cc7825dd2, 0xc76e6526c74edf72, 0xc7190237c662f91c, 0xc634e5bbc619f16f, 0xc5bf88b6c5a8ec26, 0xc55706d9c476ac2c, 0xc3d459f7c38f31f1, 0xc349aee1c2f227bf, 0xc2c648b1c260e85f, 0xc25dbf92c2235c16, 0xc1d34555c1c98cf8, 0xc199a318c0d36ca5, 0xc0a6f18ac08d7450, 0xc064cf3ec03dea2c, 0xc0305c83c02bad4b, 0xc0074f1dbf826e9b, 0xbf79f43fbec24f6e, 0xbe746162be54e948, 0xbe020afcbdcbd382, 0xbd451d94bcbc7041, 0xbc7b5fdebc72c0ad, 0xbc6b6ab3bc24af93], fw [0xdd72e028dd48620a, 0xdd276861dd1ada5f, 0xdcae554adc9225d5, 0xdbc07562dac571f3, 0xdac1649adaa26773, 0xda66fbe1da395b10, 0xda314dbdda25c8fe, 0xd99874a8d978a768, 0xd95b4f03d8f7af4a, 0xd8afae26d8578388, 0xd7dd5698d7c62966, 0xd79a9badd75773aa, 0xd61ddf0cd611320c, 0xd6019401d524ebcd, 0xd4f6b2ddd4f5e744, 0xd4d31802d4a76b13, 0xd4a17ca0d4604b24, 0xd424efe0d41a9949, 0xd393e35bd3908586, 0xd2c18674d2bc87e9, 0xd242dd88d241776a, 0xd2310211d209f8bd, 0xd1bfc737d17b1d11, 0xd1677b3fd1540702, 0xd0deae70d0dc4dc4, 0xd0d40ea2d072d559, 0xd015d5c5cf763993, 0xcf31aa27cf07f494, 0xcef711b3cd8f1e1c, 0xcd4942eacce61e14, 0xccb5812bcc925c64, 0xcc783ae8cc6316cc], fw [0xec5ff7d3ec046635, 0xeb999d7aeb4eeff0, 0xeb2fae2ceb2336fb, 0xeb2072e2eaad3e19, 0xea5e3843e9d3d766, 0xe98aec19e9799cf1, 0xe92674fde8ee6865, 0xe8d1748de8c20c74, 0xe83b5686e807ccb8, 0xe7c24eb0e720a5bc, 0xe70d196be6fe5b73, 0xe6ea9cc6e6bd514c, 0xe6a1a05be6673a62, 0xe660a572e5f18d05, 0xe583c0efe54f2cc8, 0xe51eadc3e51089bd, 0xe45576d2e439f79f, 0xe40aa1fce3ef5055, 0xe3d91d52e350eb1a, 0xe34076b9e336c899, 0xe2f4b3a6e2a8a90b, 0xe25d6b19e24d04f8, 0xe2179a17e1b8d02b, 0xe1a10f9be1a0de3b, 0xe18ce58fe121ad65, 0xe0f0874fe0d8785f, 0xe0cef2bce078c20d, 0xe042bcbfe03871d8, 0xdf59f06cded7c3f1, 0xded44376de8db077, 0xde0915b2dde2fabd, 0xddb34279dd97f96e], fw [0xf94acfc5f8f64ca8, 0xf8f4ad29f8ed3521, 0xf8dfaedff8ac30e0, 0xf8a71109f897f4b3, 0xf8344a32f81b6d7c, 0xf7e6e31df7c1be1e, 0xf746498ef6485166, 0xf604a9b5f5e89d02, 0xf5840302f568109a, 0xf51f02bff4dfe503, 0xf4d2d7a0f4d2bfce, 0xf4648f90f457db79, 0xf43f1feaf43d1ae3, 0xf42cad76f39727d1, 0xf343d3aef2f26d8c, 0xf28a41e5f2761445, 0xf26ba414f264810b, 0xf2447d0ef22109f8, 0xf20ef3a2f1f7ed3f, 0xf1d82e1af157b096, 0xf14f481df14a28ef, 0xf12b0cbaf1296347, 0xf03b5542f03b22d5, 0xf00fdc5fef952076, 0xef6ce51eef34ab68, 0xef1eaa92ef01255c, 0xeef2f19dee9be972, 0xee6c8aa1ee677c48, 0xee596e3fee3fe7d3, 0xee2df2e5ee068454, 0xedc86436ed7e8d2e, 0xed79356cecd49eab], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc862b8ffa2400b, 0xff6ac8bfff3d2e2c, 0xfee3c44efd8376b7, 0xfd6f6b83fd269dba, 0xfcfeb083fca48611, 0xfc93bdf0fc67af55, 0xfc5fdcd9fc2f5d17, 0xfc15920dfbd54fa1, 0xfb160430fb1409ac, 0xfae76fb9faa141b2, 0xfa913eb2fa647bd0, 0xfa1a0c31fa1590e3, 0xf9ec79bbf9e85ef1, 0xf9b5c59af9a34eaa, 0xf98df638f9858e60]]
def HTl8 : List ℕ := [fw [0xec5ff7d3e1a0de3b, 0xe03871d8dac571f3, 0xd99874a8d41a9949, 0xd393e35bcf31aa27, 0xc806e21fc7190237, 0xc619f16fc5bf88b6, 0xb503070bad2219cd, 0xa95dbf64a6988e5f, 0x997ad5689917b092, 0x97b26a0891f11b34, 0x8c9661bc8c6f7caa, 0x8a36c50d889cfd31, 0x82d2a8b9820d3e12, 0x7f530ae57b93db1a, 0x7a132f6678641a96, 0x77f9f6b876f7be45, 0x758f51e2727cafdd, 0x6f5502c26904451e, 0x65c21d2865b496e6, 0x64bbcb245f408c1b, 0x5e1f10f65b70d179, 0x56a8bf6d54dcb4bf, 0x4e75f7a249fc5068, 0x49efc2664135332b, 0x3da8f6a92d8df914, 0x2540f980251c3332, 0x241742111a48f95d, 0x16b23e5e15328a1a, 0x12b675211164c9fc, 0xe830ffe0b6dc88b, 0x8ba69e0056d705e, 0x541b769047cb8b1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff3d2e2c, 0xfd6f6b83f8ac30e0, 0xf457db79f39727d1]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 4
  | 6 => 19
  | 7 => 17
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x2a844a5
  | 5 => fw [0xce06062f7d94ca28, 0x407c3fc100290ecd]
  | 6 => fw [0xf109c9f7, 0xe2679538d4ab0e15, 0xc82718a4ba65f262, 0xab3886709ebc9aff, 0x91a5b13981da7f75, 0x7465118e6958589c, 0x5ee2695551714b04, 0x44f50e9a3862ac9c, 0x280806181c026c30, 0xd450c1200588c0c]
  | 7 => fw [0xf9858e60, 0xecd49eabdd97f96e, 0xcc6316ccbc24af93, 0xabfb71069917b092, 0x8a772cef7a132f66, 0x6b5032985ea3c393, 0x4f06b9f33f3c360d, 0x2c42c8901c513f72, 0xe830ffe00100d73]
  | 8 => 0xf39727d1047cb8b1
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0xc220, 0x200c834000d82130, 0xd220200cc202005, 0xc204008c22000783, 0x300073225000a213, 0x7c330005521500, 0x47203004433100d8, 0x2140043202009724, 0xd21500b42240, 0x3e203002320300b, 0x320000c33100df2, 0x300dc3300047205]]
def PTl5 : List ℕ := [fw [0x4836001abb5400, 0x7f2060154b030372, 0x3600071216035936, 0x30a21504962140, 0x2ab330006b340015, 0x7b25021434000493, 0x4001063040409204, 0xd5341017d20201, 0x1202029631303d7, 0x204003c30400ed20, 0x50057350007f2040, 0x112160008226035, 0xea05049bb1300022, 0x1604b121600c1303, 0x934003e520400, 0xba304045f202006e, 0x340049a34001c134, 0x398320010a2020, 0x9d2030186340020, 0x6340048733000573, 0x402623040045341, 0x83250046b21603, 0x5ea0302367200391, 0x2060465630023c20, 0x4045121600652500, 0x4a2214044121602c, 0x4203049b64004a53, 0x24000f250036ca51], fw [0x46b214003520403, 0xa234002c56100344, 0x34002c5b54001533, 0x2e4231013f2020, 0x7f2050446231038, 0x7206034a34004393, 0x40026230300cd340, 0x3db30401fc31601, 0x7133001fe314015e, 0x2160031224038720, 0x4015760301743400, 0x20a30302db25001d, 0x43160005b5002367, 0x3001be32401b9316, 0x11e22604aa22401, 0x2433002eb3500188, 0x21403dd230039120, 0x5026236000fd2160, 0x42d203035ea04019, 0x53130236b5403723, 0x50047e22404a2215, 0x32f313035935000, 0x4f340039a241003e, 0x30304af214035c20, 0x2020a360036cb310, 0x1e73500376214036, 0xc72001c9b5403682, 0x140447204034a224], fw [0x19633003dd25003, 0x3732003af316020d, 0x20403b834003c921, 0x501de224022e3030, 0x30a2160387203047, 0xe25003b8350039b3, 0x40021d34000d9241, 0x2ee21602f6b5002, 0xdd216042e30302c1, 0x35000b3340018a22, 0x4036231403d06210, 0x181303038834003d, 0xb540465a0201813, 0x4002c4250036c730, 0x42d204032c25003, 0xec25002d220402ca, 0x20403cc250036cb5, 0x402d631402c57200, 0x282410262305000, 0x5b41005736001b13, 0x40024a34002d5251, 0xda203000221501, 0x4215025830402a9, 0x341040920603c534, 0x29834103883600, 0x1c96400156203012, 0xf36001ca21600c72, 0x40354250043f260], fw [0x46631400cd3, 0x50048b640007f203, 0x151340007435003, 0xe633004983410387, 0x20501c9b31021d35, 0x48834004733140, 0x5e20201c962002e, 0xe215022736003d52, 0x16013b2500292214, 0x12f340000563104, 0x13030033231019a, 0x231037f340036733, 0x35ea0202a63030, 0x392206049cb25030, 0x334000c7206049bb, 0x54025822400ef340, 0x15e21501b136003, 0x76216048bb540465, 0x640040d340036821, 0x602f6623013b2410, 0x34a226020d206011, 0xe225021d3600465b, 0x5400ba36003bc326]]
def PTl6 : List ℕ := [fw [0x6d20301bda0203, 0x3ae20003820300a5, 0x30503bb36001edb5, 0x1014635001ad2050, 0x31c370033af5200b, 0x837000fc603004e3, 0x4000c7b620024204, 0x2e260002b26101, 0xde23001e9b300381, 0x20402ae60301f824, 0x2d462300c62120, 0x73140068206001, 0xd2070336a5000982, 0x401273240143207, 0x3d830400a537004, 0x4204029c27000d9, 0x370006eb03005530, 0x4004b304007c6320, 0x7e2060039203039, 0x6331000735102fb2, 0x50173a050008650, 0x23d712033a10502, 0x57a0602a5b600132, 0x22103e1370033662, 0x3000cb03030d3300, 0x7cb65000825002e, 0xc30500f020703caa, 0x202b321601af205], fw [0x33af54020530502, 0xb5720020f303033a, 0x100021336000eb37, 0xe734001692030, 0x45305031821602a, 0xea61005033002d73, 0x401d1a05027d370, 0x23530300c761301, 0xa620501c4207007c, 0xa3103c0340033a50, 0x16730300cdb260, 0x39330403dfb4000d, 0x7a01037720300282, 0x50050350004a314, 0x3b620400c7b6502, 0x10340010a260007e, 0x2040261304039623, 0x28a2500150a510, 0x17730400b8304021, 0x824001ec270004a3, 0x4004435002c7340, 0x1ca204033ae4003, 0xb425003ee35003d0, 0x34001b6340036b62, 0x3019e20403352050, 0xb2b6501e373003b, 0x920303ee34000e83, 0x4016b35002b4330], fw [0x1dd303004a35001, 0x57260024827002d4, 0x7030362a50011ba0, 0x5031c330019d3500, 0x101230000c21600a, 0x830402fda0303603, 0x40220205041d250, 0x104b260128b0301, 0xee2300103b65027b, 0x22003dd306001d20, 0x4000933100fcb160, 0x20d340014630403c, 0x2b61032bb0403632, 0x1501742150025204, 0x28836000f7b6503, 0xfeb03003d3050097, 0x20700eb30403d633, 0xeb30303472500, 0x154b30041320700f, 0xc60603f2330035f3, 0x403613700028324, 0x1f0203037d34003, 0x2420601c420603ad, 0xb510387216008926, 0x14537001413710, 0x404207024c240015, 0x4a3103feb4101a62, 0x701363400086b03], fw [0x32230403ebb0302, 0x57a05038721403ad, 0xa01033a50403fb20, 0x6033a40400d63050, 0x9131401cb226005, 0x3227029b230004f3, 0x70008730501a8370, 0x7ca4100de27003, 0x3af5003772060237, 0x20300fbb0301da20, 0x50135b65005bb600, 0x2022070202203007, 0x3240012930500a53, 0x3003c2270154b61, 0x35220700ba32403, 0x3ae3101cb22501b0, 0x250023db30036262, 0x302c737001123060, 0xdf3040267730020, 0x220503e130501092, 0x701c42050049370, 0x2f0a16024360400, 0xb420300e33500154, 0xb3103ceb300267b0, 0x201293700267b410, 0x3ada5100d832400d, 0xe250019e20601233, 0x5000b4205010fb26], fw [0x183b650182b2601, 0x7b24002883700362, 0x7030075350013e30, 0x3008f203028c3400, 0x1a0b30033a10300a, 0x53060382204019a3, 0x50007e20502da206, 0x33ae50040835000, 0x12205011ba04025c, 0x33003be330040723, 0x16730503942050, 0x3942060013350002, 0x2602037d33000252, 0x50073260002e230, 0x9720402f065001, 0x546320022b6100a8, 0x35003832040173a0, 0x4015eb6500df3240, 0x28330302b4350029, 0x627000b1204024a2, 0x20004f35002be240, 0x2d4b6003ef23001, 0x54b65010b3500307, 0xb030150b6502ef33, 0x167370019d3700, 0x1bda52033af30015, 0xca14015a303010fb, 0x30047b0300a1303], fw [0x3fb20500c333001, 0xbdb6502822070415, 0xb030129303034b37, 0x1032930403c43300, 0x1a76430238205011, 0x660302f230502acb, 0x40038320501eb370, 0x3adb4103ed22301, 0x8365003a420402fd, 0xa05041636001ad20, 0x60150b1300503700, 0x2ea315015fb03012, 0xd303038c20402822, 0x501a7b16029c250, 0x26c21703caa0400, 0x4f34001a3b2601ed, 0xb4202d120401a0b6, 0x503bd20701a33500, 0x33af5302a922102f, 0x2140082370034e3, 0x7003ada41000c616, 0x1e533000d630401, 0xab3500238204009f, 0x314020337002c826, 0x39420703cc3500, 0x1e72600103730001, 0xb216009a21703b42, 0x300186b650047b62], fw [0x397250015065003, 0xa3370000e304028d, 0x20400e52200362b6, 0x416304041d2300, 0x9d330031027001e, 0x9b6503b120402da2, 0x503ada610154101, 0x38204033a10103, 0xc720501e3b650150, 0x313003c304025520, 0x3035465003fb2030, 0xf3350002b214032, 0x42050186b020173a, 0x200d820700eb306, 0x31c35001a375001, 0x1d33001d9304020b, 0x370033ae0102b5b2, 0x243b0300793500, 0x3572030186740034, 0x233001a3b5001c9b, 0x65031821503e3304, 0x73250029722001, 0xc23150154612010f, 0x60400c7a52035530, 0x401d1a0302c93040, 0x257a020399b30040, 0x4206040b30303303, 0x12033ae3003a4206], fw [0x1e374001ef26001, 0x8b34003feb61021b, 0x31503adb61001a20, 0x4000020403366500, 0x273260023034000c, 0x7a03028337002202, 0x601d62120092206, 0x2ff2700284a0402, 0x1f360007d203010b, 0x303023db6102ce21, 0x7016920503e82030, 0x122060219340003, 0x20302f4260033a5, 0x302c6227036f230, 0x28d20500c7b6100, 0xc0304017d3140031, 0x2500081b01009530, 0x4038120501cd2050, 0x10920603caa0603d, 0xfb600321b3003822, 0x6003c72040258304, 0x272314018731403, 0x3af2101a760602ce, 0x21502f0a15010333, 0x3c930401ed6410, 0x7cb3101e9631030, 0x2360012d30401a83, 0x5000cd6030302304], fw [0x254b65031f20600, 0xe73500145305023d, 0x6320180304014131, 0x4020335000b03040, 0x39923101bb20303c, 0xeb40034c73003d23, 0x5001af20402acb30, 0x3242030257a0402, 0x3663104052040243, 0xb65035220603b424, 0x50340033ae510, 0x23eb26023db65036, 0xb61503d632003472, 0x40022d6530189370, 0x30d360021033000, 0x7ca610103a3102de, 0x304020530401b630, 0x301bb2050236b650, 0x377204033ae41040, 0x420300f436002613, 0x6002f23030008a50, 0x22330302b935003, 0x36b60000020601eb, 0x306033ae5201b635, 0x3b422002b43600, 0x38e603022cb65017, 0xe205038f30400782, 0x70072350038c206], fw [0x22da01018364001, 0x460300f02060302, 0x35000a9270026137, 0x2f621504163500, 0x5d350020d350024, 0xf260026424002723, 0x160399a31037b203, 0x24d230018530401, 0x4b30401783400301, 0x20401692070183a0, 0x302e020403513040, 0x1ef314003230403d, 0xd3050352205033ae, 0x5303adb31009a216, 0x72370027d35000, 0x7e2070154a510017, 0xa01023e60302f621, 0x400c7a420267b650, 0x9c3300119203024, 0x2304000ca1604083, 0x30038a3140296230, 0x73270022c60301, 0xf826001673060150, 0x71300fc623015cb4, 0x1e900003593600, 0x3942040359304033, 0x7240029f23001bd6, 0x500008a400187315], fw [0x38721502ec30603, 0x3af4002b230501da, 0x20401d8b40028830, 0x5041c24101fd2040, 0x17a20202b5b6501a, 0x3b400157204017c3, 0x4004132050045303, 0xe1603014320604, 0x834002aeb650311, 0x22001cb22403df73, 0x3a420700d63030, 0x404205024d250010, 0x3a61012d350024c2, 0x6000c335003bd206, 0x1a830301e9b2002, 0x84a05001220402b2, 0x3700254b0201c231, 0x601e3720014b3500, 0x26774000f7b30023, 0x7206041431200c76, 0x5002b4340037f350, 0x17c320041d24002, 0xab3030013370031c, 0x3600327303034cb3, 0xd37002243510, 0x392500241360030, 0x120501ba23000f43, 0x5000d12070123360], fw [0x1b1350028c35003, 0xf0a01000a2030357, 0x250008b23002ea31, 0x6013635002683400, 0x33625001c5340010, 0x12700063350006d2, 0x50269350002e240, 0x7a37002f0a1403, 0xeb75000793700024, 0x2030008b4102f237, 0x18930502872700, 0x32237002d4643033, 0x6713001fb03025d3, 0x1702f4250036e324, 0x3d233003a020403, 0xcaa030218203033a, 0xf320359350038721, 0x702e227003972040, 0x4a3700008630036, 0xbb6003bd20502d4b, 0x6102a73600411305, 0x12e35003ada3101, 0x920502b5631020f, 0x304028335001b130, 0x402f420400703040, 0x2b124000c7203033, 0xaf2001603030081b, 0x6008820401cc217], fw [0x3fb204033a40502, 0x5835002be26003cb, 0x24003a420502dd36, 0x35f30601e9a100, 0x26f2040050360018, 0x435001ea203029c2, 0x40014320503dd370, 0x307b01008531202, 0x5837000c7723004f, 0x36003e4350023820, 0x3035e26001993030, 0x137304030fb65015, 0x9370038c20500002, 0x7024d24003ac324, 0x45304007cb5103, 0x7e30200602410309, 0xb65033ae4201a620, 0x60307b6502923240, 0x5322501de340007, 0x53400078206001d2, 0x5041034001c7304, 0x1fb0202ec37001, 0xab36002feb6502fd, 0xb26011ba03031c34, 0x1bdb62019a3600, 0x1d034102f2306007, 0x23600154a41020e3, 0x300180350020d330], fw [0x19c20401af20602, 0x8a20400e737003aa, 0x260011ba06020220, 0x602133040037b030, 0x173a03036a27000d, 0xe2300309b0103fea, 0x51003a203034cb26, 0x17e207007ca5101, 0x42304033a6210286, 0x340030d340009a21, 0x5015ca13033a5010, 0xd12050135603039, 0xd360036bb50004a3, 0x6000e337001f2351, 0xfba16033ab5401, 0x692040336b6500ec, 0x204039f304036b60, 0x303fb20703812030, 0xec26000c837003c, 0x2b410241304023da, 0x51019422400f3330, 0x13120401c420402, 0x84a0301ad204028d, 0x20302f0a03013637, 0x32bb2602b93300, 0xc3340033af43031, 0xf20400a8370033d3, 0x401092040321b65], fw [0x6330400f223002, 0x205031a314033a, 0x400038eb2603fc37, 0x22f20401fa2140, 0x2bc350035220401f, 0x8203033af4203023, 0x7004113040182604, 0x150b61000020501, 0x8a20402bc3400347, 0x27000aa202025e34, 0x1eb30402ea3140, 0xce241007cb4103e, 0x304023035000b26, 0x303142600011220, 0x36130401bd72400, 0x1b217029c203033a, 0xe2101a7623020f35, 0x36264301fc2050, 0x362b03022124001a, 0x62040101250036bb, 0x6101a77030286350, 0x9720503c2a5100, 0x9220403933060417, 0x30300a530402da20, 0x40154a61033af310, 0x4e350001e350008, 0xb2700362b650154b, 0x5103d330401ad207], fw [0x220207015cb5001, 0x3636002a2304005d, 0x33003e130303c2b6, 0x502f06140309b310, 0xf433002ea31702d, 0xa2070202204024b2, 0x600d12060324204, 0x14530303ad63203, 0xc43500047b42001d, 0x20603caa05035130, 0x503ab64300eb3050, 0x200203033af51017, 0x3a060131260013b3, 0x700061330033ae43, 0x318214032bb0303, 0x3af0103adb6501a7, 0x605039963103abb2, 0x6033a1040182b030, 0xbd34001d1a04039, 0xf306039337002b32, 0x17011230402b5320, 0x15ca16017220304, 0x193040022b4100f4, 0x3400399b65039c36, 0xb8303031a3270, 0x2202040354a03006, 0xf3400317312033ae, 0x32038a31500a8360], fw [0x33a505025836002, 0x8e20600643030096, 0x32403bb304006820, 0x40073230034cb400, 0x41937002c337003b, 0xd204036d31704163, 0x70034625003feb65, 0x2d2230038320603, 0x3af410047a520360, 0x3700267a61026933, 0x1edb6003432500, 0x2552050315350007, 0xd2050264260019b3, 0x3001082600359370, 0x2f021603ebb2600, 0xad35002053060335, 0x2040304316031534, 0x143204033a1020, 0x144b0303dfb65030, 0x304035031702e83, 0x300022a510282206, 0x151340022a20403, 0xc261200f0204037f, 0x34002fb2040103b4, 0x10092205030fb300, 0x2f2304032e330033, 0xa40203ceb6502dd3, 0x4023da4100d1204], fw [0xf020500c7b4102, 0xb126000453700167, 0x3040154b4101a620, 0x30288304033ae540, 0x2523040022b6501d, 0x8b5003fe741001fb, 0x65033a40302b5b30, 0x863102ce21600, 0xc760303812060257, 0xa030097206034e35, 0x169206040f3070, 0x3627400362303013, 0x220203683700103b, 0x30032420702ec304, 0x8b6503f520400, 0x7234001af2070323, 0x33003df740008820, 0x5001334003cc3300, 0x782050298206037, 0x7205041930500922, 0x700fba1502d4613, 0x31821701cd20303, 0xcd302039c2150112, 0x30501d1a0600c337, 0x18a26003fc3300, 0x23d6020261305014, 0xe2510415b26007d2, 0x4011ba02033a502], fw [0x15ca1503a3350, 0x363340016830404, 0x10350006eb650377, 0x20700c7a51038a31, 0x602f061600643050, 0x1c020400ba26002d, 0xa20303adb0101d1a, 0x203a330301de320, 0x2ca205020530700, 0x78204034c33003fe, 0x341028e204006220, 0x5018673001ce2030, 0x284a01007cb6101f, 0x2371004530601bf3, 0x600e83500064370, 0x47b6503e820500, 0xc8340033660303df, 0x34003c63400037b2, 0x600226120309a210, 0x37d30503fc340012, 0x4304028220402b43, 0x7003feb13024e204]]
def PTl7 : List ℕ := [fw [0x21b51000760400, 0x18e530016e050031, 0xe410030b51003eb3, 0x3f62000d3050, 0x1aa070013b70002, 0xf603001a6030003e, 0x540002b30001ff31, 0x356070003f3200, 0xdb27000cb760021, 0x6400000102000310, 0x5000bb720034b400, 0x3ab720011b60002, 0x9f640029f50001fb, 0x30001d6030001a60, 0x212400030a5100, 0x16f020043b50001a, 0xa050031f320034a6, 0x1002f604000d3700, 0x22a710000105000, 0x3e41001fe60000ab, 0x70001f502001da70, 0x1f101001060500, 0x18e610016a050010, 0x6030001b700031f1, 0x29712001c7400, 0x3f510036b50000, 0xeb3000291040018e, 0x51000ab27001db70], fw [0x42a600021b5000, 0x3f5200317200007, 0x605001fe610030a7, 0x1001a7060043b600, 0x29501003ea20002, 0x9102000d1000034a, 0x700005b200023604, 0x5a20001a20500, 0x2bb60000e631001f, 0xe510000710000310, 0x1000d70400315050, 0x27700026b41001, 0xfe630043a500042b, 0x70002aa500029e02, 0x31405002940100, 0x23100000eb650010, 0x260003bb50001ff6, 0x3401000fb500, 0x29e120021a40000, 0x1030016e03000ea, 0x10001fe20001a100, 0x40a700031e4000, 0x1ab710019a700010, 0xa610018e500026a7, 0xc604001c3400, 0x1a7250018e64000, 0xc6230003103001a6, 0x60031f62001f504], fw [0x35604004260400, 0x29e5200426030005, 0xa30001cb52000340, 0x40029e630013b600, 0x2e7070011a30003, 0x1f640031e20001e3, 0x30003f600035606, 0xca60002a27000, 0x34a510030b71000f, 0x6230010b76000a10, 0x1ca60002e1000, 0x30a21001fe64001, 0xff30001eb0300407, 0x50001fe52003f106, 0x1b770000fb7600, 0x1a400029504003b, 0x7030035a04000fb6, 0x2fb700037b700, 0x43a62001a605002, 0x270500156030016f, 0x60012b030031104, 0x29f32002e70300, 0x35010039b600003, 0x5060019604003072, 0x3000ab60003aa510, 0x352060011b40000, 0x6a6000007300005a, 0x70001a2070013b03], fw [0x2a6700008b6000, 0x184060003b610016, 0xa040031f30001fe3, 0x15b72002b2200, 0x151000000106003, 0xea60003ea40003a1, 0x6b700015b70, 0xe103001640100, 0x42a610021b400029, 0xe640030b410035a0, 0x70018e300034a710, 0x391000031502001, 0xb600006a700029e, 0x51000b3030031101, 0x1ca62001b10000, 0x347300002b600003, 0xf500011a60002ba7, 0x13b72001b3700, 0x18e430011642000, 0xe1020012b0400314, 0x20021b70001e705, 0x236070031e2100, 0xd3030012b760011, 0xb76002ba50000e10, 0x50029e620029b300, 0x11a20001f100002, 0xaa200017a700003f, 0x430034b510003e65], fw [0x1cb76001fe5300, 0x18f53000fb700031, 0xe61000fa60000d70, 0x30021b42001d6050, 0x31e600012303000, 0xd706001bb27001ab, 0x760030b400019b72, 0x31e510030a5000, 0x1fe420002b50001f, 0x50000276100031e6, 0x300282040043a520, 0x3f610017641001, 0xa6040039a71002fa, 0x600034b710030b50, 0x15a70001910000, 0x5a400034a310018, 0xb65001e703002bb3, 0x17b760043b030, 0x13303003b100003, 0xeb600017b50003c6, 0x600315040037100, 0xd3060005b7000, 0x9b400037605003c, 0xa21001ff430026b5, 0x3f400018f540, 0x31060001a50000, 0x23500003602000a7, 0x7000081000031f31], fw [0x11b310022b7200, 0x1c750001f5010011, 0xb200021b760005b5, 0xc603001ca520, 0x9b500009b60002, 0x8a04001fb65000cb, 0x61000fb30000cb72, 0x156040029f4000, 0x1eb7000096240042, 0xa210003e130003f6, 0x500286050031e640, 0x1cb620034b41004, 0xb60002ba20001eb, 0x7600161000031e52, 0x352050018b0200, 0x97030016a020020, 0xb600003e400011a7, 0x1ff540029f430, 0x3eb20001db72003, 0x1b20001f406000b7, 0x300261000018740, 0x2b620000760300, 0x184000030a410018, 0xe4000091000011a4, 0x3310000016200, 0x43a400018e63002, 0x82050018f41003aa, 0x60001b7500034b60], fw [0x7606001060400, 0x1c350000bb50002b, 0xb50001e100000ab4, 0x294060026a600, 0x1fe31003bb40001, 0xbb500027b6500127, 0x3001ca500040b30, 0x4b500026b7600, 0x16f040003f130040, 0xa71000ca61000350, 0x1fe620029b610, 0x1ff410018103002, 0x5b760041203000e1, 0x6001ff520004203, 0x28a700022b7000, 0xfa700018f610004, 0x1000039a700029e5, 0x30028a0500034020, 0x18e540009a71002, 0x16410043b40001cb, 0x30024b650018105, 0x8b700023b2700, 0x137030026b400034, 0xa600029f30000ca7, 0x3266000127500, 0x1f6310019605002, 0x9e400012304001b3, 0x50003ea300029e41], fw [0x42b710029f5100, 0x11b500026b700011, 0xa500021660001fe5, 0x4001ff21002cb760, 0x3ab600011a10001, 0x7740001f10500027, 0x400010b710001b50, 0x18f40001c10200, 0x212600018506002f, 0xa70002bb40001f00, 0x30a400031f430, 0x2fb710003505001, 0x8f0200296320016e, 0x20041a050003405, 0x39b40002950200, 0x1fe43002bb760016, 0x5010018f51001560, 0x500352030034a410, 0x34b30000db70000, 0x6b600002b4000221, 0x29b650017720, 0x1ff53002bb7000, 0x1b600035a060028, 0xb720008704001c30, 0x30003f6300336050, 0x3ab700003e42001, 0xa7070026642000db, 0x40034b500029f54], fw [0x1c703001b30300, 0x1fb200029e30000f, 0xa500024103003140, 0x6001ff510003f640, 0x173200029e43000, 0xab50000ca5100087, 0x5002aa600007a21, 0x3bb700039b5000, 0x237000363030027, 0x1050029f530012b6, 0x18f430031f500, 0x1f1030018e65001, 0x8f300031e530030b, 0x72001ff100019b70, 0x41603001840400, 0x3360400046030008, 0xb03001eb600017a2, 0x1b3000031040, 0x2fb76001f403003, 0x5a21004160500376, 0x30010a600017a30, 0x31e420011a2100, 0x29e32002db760021, 0xa700024105003760, 0x6002c642001f1020, 0x1040022a70001, 0xbb030029e610029f, 0x420017b60001ff61], fw [0x1cb40001d10000, 0xca710031f520003, 0x5030017b40001f40, 0x4000310200291030, 0x18106000d705002, 0x6b31003ab5200087, 0x700033607003c100, 0xcb700012b5000, 0x26a50001aa060029, 0x403003eb40004110, 0x31e5000316310, 0x161010017b30002, 0x6b300031100002aa, 0x700012a700003403, 0x1f400003150100, 0x36b700003e320030, 0x6430029101001d60, 0x6003ba700031b650, 0x2bb200029f62001, 0x73400026a30003a6, 0x400356030029e54, 0x1cb50003ab0300, 0x121000029f120030, 0xb70001f5030030b7, 0x6001f506000cb510, 0x291050007607003, 0xba60001235000156, 0x6000ba710031f54], fw [0x30a600031f2100, 0x34b760018e02000f, 0x1000006a400005a5, 0x311050037a700, 0x3e52001fa10001, 0x65000035a050003e, 0x610029f02001b703, 0x1ff20004035000, 0x6b5000282030031, 0xe43000cb710031f2, 0x6b4100101000, 0xe104001a206000, 0xcb600017b200043a, 0x60003aa620031f53, 0xb1000003e0300, 0x41607002ab300003, 0x504002ab700034b7, 0x29f6000295030, 0x295060036703002, 0xfb600031f40001cb, 0x720003f12001bb70, 0x11b100009b7000, 0x29f520031e310005, 0xa60000b7040008b0, 0x50012a60002ab200, 0x6a500033b27000, 0xa3700031e620031f, 0x41001ff42001fe65], fw [0x2ab40004330300, 0xd30400294000026, 0xb600003e50002710, 0x6003ab760039b720, 0x28a030038640001, 0x27040009a700003e, 0x6400034000016a03, 0x3e53000310000, 0x31103001ea700042, 0x605000d770001d60, 0x40026a2100291000, 0x38b76001ff63002, 0x41060031403002ab, 0x500042b600013704, 0x37653001c62400, 0x12a710040b50000b, 0xb700018f65003ab7, 0x1003464200336060, 0x31102000bb60002, 0x9a51000962600341, 0x367040020106, 0x40b40001aa0400, 0x29f4100416040037, 0xb720031f610029e6, 0x5000cb500003e620, 0x1aa61001f106003, 0x6b760001a7000294, 0x40031e540016400], fw [0x23a05003360300, 0x3c60500314040030, 0xa620031320001850, 0x500266400006b300, 0x3b410021b60001, 0x84050029f630001b, 0x20002aa300026a40, 0x1ff50002ba4000, 0x1a300021a030023, 0x205003eb710016e0, 0x4002e705001fe320, 0x40b700024610001, 0xff65001fe100036a, 0x6000212030018f63, 0x2e704000ca5000, 0x18e4100351000028, 0x6030018f60002360, 0x60035a03003eb700, 0x291060034a40003, 0xab50003cb270029e, 0x5000315030031506, 0x12200039b7000, 0x21100003eb50003b, 0xb760007100002624, 0x2fa61001a2040, 0x1c7240039653000, 0xdb05000e1010018e, 0x600031f510004604], fw [0x34a50004065300, 0x3e430011b410030, 0xb610001a200029e3, 0x1001ff620029f650, 0x2ba300034b31004, 0x1b27002ba60002e7, 0x6001fe410040b76, 0x361000043b7200, 0x1cb7000437030003, 0xa51002ab60000a70, 0x30004a700036b030, 0x18104003c607003, 0x1f600023a030029a, 0x41003aa700036a70, 0x13a700003f4100, 0x4a60001ff32001f, 0xe50000c100001ca7, 0x196060005b300, 0x3fb650028604003, 0x520400301000016f, 0x300236050012b70, 0x27a200030a7000, 0xca2100232030002, 0x750003a603001f40, 0x10016a0600021000, 0x401000031f42003, 0x1e650039b300017a, 0x400004a500036b60], fw [0x1f104002aa4000, 0x28b700002b27000b, 0xa700001b760001b4, 0xa6260000b650, 0x3f540021a50001, 0x8500003520700184, 0x30031f630029f31, 0x30a61000340600, 0x3433000436410002, 0x340000cb52000bb0, 0x30011b7000136260, 0x295000042100001, 0x6f050029e600006b, 0x400044b76001e704, 0x13a71002fa2100, 0x40a600041a030029, 0x4020043b76002960, 0x20018f50001b7040, 0x315000042653001, 0xb700010a7000216, 0x30003e51001f505, 0x35605000830300, 0x3110600227040021, 0xa60000db03000eb2, 0x1f405001aa030, 0x3bb600010660004, 0x2b760018f640003f, 0x30005b600028606], fw [0x13705001873000, 0x3aa610003e630003, 0xf42001ff40003c60, 0x40007b2700185040, 0x227030003f53003, 0xea700006b7600295, 0x500181000008370, 0x431000031e3000, 0x462100294050041, 0x205001bb600005b7, 0x6001ff64000ca620, 0x34a300030b60001, 0xfe40003aa500003f, 0x20003e600041606, 0x3612002410400, 0x42a7000227060037, 0x6040019603000db0, 0x60030a520004b760, 0x35020016e06002, 0xf100001ea60003ea, 0x500002b700003e02, 0x29f61001a20300, 0x26530017a600018, 0x5030003b65002f60, 0x5003c6030004b600, 0x29e420017241001, 0x7a50003f1050031b, 0x300005b400023603], fw [0x1c1000030603000f, 0xb40001f402001ca7, 0x20008703001fe210, 0x43a700008305001, 0x1b300009b7200076, 0x530036a500003e12, 0x1a6070034b6100, 0x66430008b270031, 0xe3200061000004a0, 0x3002810000131000, 0x43b700004b70003, 0x1f650017b7000271, 0x40031400001cb60]]
def PTl8 : List ℕ := [fw [0x104000050500, 0x4050000f620000, 0xe410000f320000e5, 0x4010000f500, 0xe320000f65000, 0xe100000f6300001, 0x60000a100000f20, 0xf420000e6500, 0x40400004000000, 0x50300005060000b2, 0xf5100001030, 0xf100000403000, 0x1020000f610000e, 0x540000f210000105, 0xe4300, 0xf530000e310000, 0xe620000f410000f5, 0x2000063100005010, 0xb650000f54000, 0x4060000e530000e, 0x4200005000000f43, 0xe30000010000, 0xe640000f300000, 0xe520000e610000e5, 0x10000e630000f600, 0xe200000504000, 0xf310000b300000e, 0x6000005020000101], fw [0x4020000e210000f, 0x400000f640000e40]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4087 (Sgen 4087 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_2 : span (Z 4) 2 24 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_0_26 : span (Z 4) 26 0 = true := @span_join (Z 4) 24 0 2 j_4_0_24 h_4_24_2
theorem z_4 : span (Z 4) 26 0 = true := j_4_0_26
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
theorem h_5_240_4 : span (Z 5) 4 240 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_52 : span (Z 5) 52 192 = true := @span_join (Z 5) 48 192 4 j_5_192_48 h_5_240_4
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_244 : span (Z 5) 244 0 = true := @span_join (Z 5) 192 0 52 j_5_0_192 j_5_192_52
theorem z_5 : span (Z 5) 244 0 = true := j_5_0_244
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
theorem h_6_1200_2 : span (Z 6) 2 1200 = true := by decide +kernel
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
theorem j_6_1152_50 : span (Z 6) 50 1152 = true := @span_join (Z 6) 48 1152 2 j_6_1152_48 h_6_1200_2
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_434 : span (Z 6) 434 768 = true := @span_join (Z 6) 384 768 50 j_6_768_384 j_6_1152_50
theorem j_6_0_1202 : span (Z 6) 1202 0 = true := @span_join (Z 6) 768 0 434 j_6_0_768 j_6_768_434
theorem z_6 : span (Z 6) 1202 0 = true := j_6_0_1202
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
theorem h_7_1044_10 : span (Z 7) 10 1044 = true := by decide +kernel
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
theorem j_7_1032_22 : span (Z 7) 22 1032 = true := @span_join (Z 7) 12 1032 10 h_7_1032_12 h_7_1044_10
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
theorem j_7_1008_46 : span (Z 7) 46 1008 = true := @span_join (Z 7) 24 1008 22 j_7_1008_24 j_7_1032_22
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
theorem j_7_960_94 : span (Z 7) 94 960 = true := @span_join (Z 7) 48 960 46 j_7_960_48 j_7_1008_46
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_286 : span (Z 7) 286 768 = true := @span_join (Z 7) 192 768 94 j_7_768_192 j_7_960_94
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1054 : span (Z 7) 1054 0 = true := @span_join (Z 7) 768 0 286 j_7_0_768 j_7_768_286
theorem z_7 : span (Z 7) 1054 0 = true := j_7_0_1054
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
theorem h_8_60_9 : span (Z 8) 9 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_21 : span (Z 8) 21 48 = true := @span_join (Z 8) 12 48 9 h_8_48_12 h_8_60_9
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_69 : span (Z 8) 69 0 = true := @span_join (Z 8) 48 0 21 j_8_0_48 j_8_48_21
theorem z_8 : span (Z 8) 69 0 = true := j_8_0_69
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4087 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (42 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109332__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_109332__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281328160499497088164667789548716032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281328160499497088164667789548716032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109332__k10.upper, PEqualNP.Outside.V_meta_109332__k10.lower⟩
