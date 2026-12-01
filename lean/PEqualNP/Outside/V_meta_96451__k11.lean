import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_96451__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x505053705550577) 64) 0x1515153715553777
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

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def f6 : BFn 6 := fun x => (849952839505207 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [3, 9, 11, 13, 21, 25, 29, 35, 41, 43, 3, 6, 7, 14, 18, 19, 22, 26, 30, 35, 50, 51, 6, 14, 21, 36, 37, 38, 44, 46, 52, 53, 9, 13, 25, 41, 56, 57, 18, 21, 26, 50, 56, 58, 36, 37, 44, 52, 56, 60, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 2, 8, 10, 12, 20, 24, 28, 34, 40, 42, 1, 4, 5, 12, 16, 17, 20, 24, 28, 33, 48, 49, 2, 10, 17, 32, 33, 34, 40, 42, 48, 49, 1, 5, 17, 33, 48, 49, 2, 5, 10, 34, 40, 42, 4, 5, 12, 20, 24, 28, 0, 4, 5, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 40, 42, 48, 49, 0, 1, 5, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 40, 42, 48, 49, 0, 1, 2, 4, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 40, 42, 48, 49, 0, 2, 4, 5, 10, 12, 16, 17, 20, 24, 28, 32, 33, 34, 40, 42, 48, 49, 0, 1, 2, 4, 5]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x9421110840a10868, 0x421020af85289400, 0xffffffffffc0000f, 0xfffc20af852897ff], fw [0x21402450090a0102, 0x80400b4028c00285, 0xf80001ffffffffff, 0xfffc0b4028fffe85], fw [0xc00a580292005240, 0x149af08200053858, 0x1fffffffff0, 0x2f082ffc53858], fw [0x18c60631c0c6383, 0x18e34d003086236e, 0xfffffe0000000000, 0x34d3f3086236e], fw [0x60f8183e0307c0c, 0x1f038034c137c070, 0x0, 0x38ff4c137c070], fw [0x7f001fc003f800f, 0xe0000e38fe380380, 0x0, 0x3fe38fe380380]]
def NN : ℕ → ℕ
  | 3 => 1
  | 4 => 9
  | 5 => 147
  | 6 => 964
  | 7 => 885
  | 8 => 51
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff6783eb20]]
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff1c88350, 0xefd11fe4c093baa6, 0xbc1014ef9e5888c9, 0x7a9eb32d4785619b, 0x6546dd6000e14cb]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x643197d75e6080ef, 0x5d863b085c27857d, 0x5b45fca05ad67801, 0x59ff23d957c62867, 0x571af5be55ad07eb, 0x53b92b1b531f59d3, 0x51cde03950c4e538, 0x4eb7074e4e5ba62b, 0x4b80945549edb046, 0x49c2e1f148e38e50, 0x4863b6f948056d3d, 0x4702ed1b448798c1, 0x4290daa63cb56a40, 0x3c44411338e41b13, 0x35a126d8357ff29b, 0x3309a3e22fc96f3d, 0x2ddbdb392d63743a, 0x2cee5d672b0f9a0a, 0x2ae5a3f526a5bd92, 0x23fe88951c9781dc, 0x1bc02db41a48e98b, 0x19e90036194a9a25, 0x1862dbbd18183870, 0x17dd2ca417cba18b, 0x16994a921697a2d9, 0x101cb0060fc10e44, 0xd419e300bbac0a0, 0x9507d13041eef54, 0x4061354033b7077, 0x2ebe7f601e3a4cb, 0x1af95d601a63804, 0xa16356000f3405], fw [0xe39a1e24e3977639, 0xe05c9ceddfe502ac, 0xdf465594dc8e6c2a, 0xda93536ed56e006d, 0xd3df2cc8cf029002, 0xcd2a9439cb1186e9, 0xc8689527c4e2685d, 0xc0380f76c0013576, 0xbfd4c5a5bf03980f, 0xb4e82aaeb298f461, 0xb285ae25b1d4fd70, 0xb1b1e6fcb0c9dfce, 0xb0203d11aeeeeb73, 0xad95a8bcac7f4ffb, 0xaa62f4daa94c2355, 0xa6103d2da5ea8b09, 0xa576bae1a1b9f8b0, 0x9fe1a1199d96f639, 0x9d068f439cfc2388, 0x994f047c96cd5db9, 0x96358bc992292e2f, 0x918e062390cead34, 0x8d48dcb98b40097a, 0x8aece927885b498f, 0x878ffaf686e483f3, 0x850746fb81cfb61d, 0x81874e0d80c4a1ea, 0x7e22d22f77748a5e, 0x71e146ec71d3f810, 0x714517fb6fc31ef5, 0x6d84c8736acc7018, 0x67c48cb56737c4bc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe5d94c, 0xffd860a7fe49f451, 0xfde616c4fd956e86, 0xfd4392f6fce11e76, 0xfc0b52a1fb7d5627, 0xf82c6063f6fcb5cf, 0xf60c1823f4ad783e, 0xf44ae007f3ee8ea5, 0xeabe4620e7a6d223, 0xe6f7c6c9e6ddfda4]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0xd3722a00cebeb98, 0xc862aaf0c7c901c, 0xc5eebfb0c19f7e5, 0xc0da8d50bcce1d8, 0xbb96a020ba809d4, 0xb6e97d10b1a7cac, 0xaa17b9d0a59b9e1, 0xa5350f00a365f74, 0xa06fbbd09a57bd7, 0x98773c709507d13, 0x914b4c408f48a0d, 0x8e3b43308a083c1, 0x87b3b4d07fbad05, 0x7d8131e07c3ac54, 0x7ac4bbf0779af72, 0x75447d60712e18d, 0x6eebb1406da46bf, 0x6bc451306a61f79, 0x647575b05f85ccb, 0x59b8df50592ff6b, 0x51196e805076bc2, 0x44675b403ed380d, 0x3e7b79e03b11d32, 0x37d801003796d82, 0x376b60803624f3e, 0x2dc8b4e028d5dfe, 0x25ae7fd0250b8e2, 0x24b9eba024a75b1, 0x244c26301c10379, 0x1b1de0500e9af51, 0xccb88b00c02de3, 0x69984100563c29], fw [0x1ed588ad1ebd49f9, 0x1e5b3f4b1e065e03, 0x1dfad77c1daa475a, 0x1d8a05601d73381d, 0x1c55cea51bf92cce, 0x1bee072d1ba2b60e, 0x1aea3d191a5601d7, 0x19e582a219e37f2b, 0x19e2794919849ca6, 0x1928fe031928a84a, 0x1907f53318ec102d, 0x18cabf32184d2851, 0x17e54a2817c095c1, 0x17a77885177cd19c, 0x1755435a170c4d29, 0x16f5406e16bdff34, 0x1635654616202be7, 0x16190c2f15c408cc, 0x156486641516d5de, 0x1512aad414f14278, 0x1361f9ea134c6e05, 0x134a9f801311d199, 0x12e532481293e358, 0x1289267612558954, 0x120f35e311ef38d2, 0x11e87e5810b98518, 0x1069f0d01066a074, 0x100966ea0ffb7841, 0xfcc7c990fb8b71e, 0xfa3b57c0f02d8b3, 0xecbcdad0eb73287, 0xe6350ff0e06d8ed], fw [0x3291f17f31c520a5, 0x311b5d6430f14c23, 0x30d581543027afcc, 0x2fc26ef72fa4251c, 0x2f3b47fc2efc27be, 0x2e68626b2e5eb387, 0x2e5c4b912d41eeda, 0x2d24a5822cb36118, 0x2bffd0b02be81e11, 0x2ba3f65b2b536425, 0x2af314d92aeab876, 0x2ae4f4152aded112, 0x2aa7eb4129e36ccf, 0x29d436f729c0573e, 0x297b4c1c29544673, 0x28c00cc3287e82f1, 0x2813159827b33458, 0x2790261d2786c0fb, 0x273510b427195354, 0x26d780a126a4b136, 0x2696c28d26442f2b, 0x2580f20224e610d5, 0x2427cf8a23f7b7f1, 0x232a3f4722d3b39e, 0x22bc9c6122894a85, 0x226b6d2b225c3492, 0x22435420220ba470, 0x2206bc03211f94ec, 0x207bf4182002fb60, 0x2000c4d81ffb1e49, 0x1f9a625e1f53fe44, 0x1f3b7ec11efefedf], fw [0x428f5e494234cc7d, 0x421758bc41f01357, 0x41bd3e8141bc7635, 0x41bb98e0416aed91, 0x411b8173403b47b1, 0x40387b273ffa5484, 0x3f90f7ef3f405aeb, 0x3efae4633ef6a8b3, 0x3e95324e3e299400, 0x3dde40eb3d6f3e56, 0x3d1f5cea3cc4e3b2, 0x3c1c3c4e3bf51c60, 0x3bdfa4313bcf41e5, 0x3bcda06e3bab94a1, 0x3b4f75453aec1473, 0x3ac943703a571b66, 0x39bc6d1e39b8522c, 0x3983ac3e397bc98c, 0x39723dde39156f08, 0x38f8345a38d47024, 0x38cbe4a838ab6f1e, 0x388fa59b385852dc, 0x37f9e78837badf38, 0x37a23a51377e471b, 0x374eec3d36f0971b, 0x36a5a7013633deb9, 0x361c5f07360d203b, 0x35d4c9103581bbb4, 0x3570d2f934c39515, 0x346699b534578166, 0x3451ee7b335eba95, 0x332faa0d32c0109d], fw [0x544343b9541358ec, 0x53e0e2eb53a11f18, 0x5355cc0352316534, 0x51d5205e5174b88f, 0x5124286d50c9b958, 0x50b332ec509e0b5a, 0x5040ce884feb8064, 0x4f937ea64f5e2d9a, 0x4e5ba62b4e3d6ccc, 0x4e2122284ddf6410, 0x4dd821164dceb1f7, 0x4d60de6d4cedefa3, 0x4ca2895d4c30b1d5, 0x4bd6af8c4bac8fe7, 0x4b8094554af946cc, 0x4ae633d44a7991d3, 0x4a23cdc549421285, 0x490a992b48ff8157, 0x48d78f93484e6a3f, 0x482e1577481162b0, 0x47f027c3477fcfef, 0x47353d60468a9ccc, 0x4651706d464381c4, 0x461dd34b460dc46b, 0x45bf4e33457cde89, 0x4565d7554562f286, 0x45328c13452e9f32, 0x451262644503acb7, 0x44eb0b0c446ba561, 0x4413bbff43cc81a2, 0x438ecaad4308468c, 0x42f68f6442ecf84a], fw [0x64953e7764736b62, 0x6419de46640ab8d2, 0x635f047562ec8dd2, 0x627608d161d8949a, 0x619eaa5b6191f9ca, 0x616370f0611928ae, 0x60d8bf9460cf65d3, 0x60b2a62960824a45, 0x5f634e575f41edab, 0x5f22fa425f19e253, 0x5f1506a35ec69f9e, 0x5ea367ea5e85ed65, 0x5e4309495d93a3c3, 0x5d5b5c695d3d5897, 0x5d2e04c25d0213da, 0x5c278f675bcdd65f, 0x5bc8fb855bbc5a62, 0x5b2b76c55ad67801, 0x5ab3a98d5a6d3da9, 0x5a5ff27f5a01363b, 0x59ff23d959e1ac33, 0x59a18fcd5950749b, 0x593246ad591c468e, 0x5906e16858a6ebfc, 0x57c62867577e57b9, 0x57679e6f572188e3, 0x56eaa4ed568c1e76, 0x5625d8c756246338, 0x55bd353355b3f59c, 0x559ce8285589a590, 0x55858583551d9230, 0x5513a01254c73bbd], fw [0x748fb7b5748a88e1, 0x73c94f0e73afc91e, 0x739d5e2673919f5e, 0x734b74a672a58fda, 0x7215a9f1720f1361, 0x71bdb65171ba0ba2, 0x71b6089a71b35df5, 0x711acd6870cb6965, 0x70bdd9f470aa646b, 0x706e42aa701bdbbb, 0x6ffca86d6fe4c8c1, 0x6fe13a396f961d61, 0x6f80d26a6f403ddd, 0x6f3042486f08fa8a, 0x6f08d6f46ea023eb, 0x6dcb17c46dc9700b, 0x6d7c1fc46d28506b, 0x6d1c8e546d0f0e6d, 0x6c6063e06c490755, 0x6bfb04ba6b8842f4, 0x6b57ad7b6b34c04b, 0x6af34ca06ab724da, 0x6aaea3386a7ab3d2, 0x6a3ec6d5693715c8, 0x68b8bb8168638584, 0x6812f56267be13c0, 0x67b188e066e1fc97, 0x666937346656f0de, 0x662ed33d662aa361, 0x65b3f0fd65a7c88e, 0x64f644b764e3a75b, 0x64d5b8b264d09a6e], fw [0x846a7c0384553dab, 0x84202a998342a2dc, 0x83368c02832aca8a, 0x832a013182a15852, 0x826ef6d38268fada, 0x8241673c82238d40, 0x81ca042a81b2da34, 0x8196fbee80ea9577, 0x80e0f99f80dfca22, 0x80d3381280bca1e7, 0x808222ac800e582d, 0x7fe4ae757fb2cc72, 0x7f7ebd7d7f1a2db1, 0x7f06dc957efe3709, 0x7ecfb9797ec1c3f9, 0x7eab06ee7e244fc2, 0x7dd9c2b77dd78ac4, 0x7dd70dc07dd6b99a, 0x7dc7d8577da39ef1, 0x7d359ed87d202068, 0x7cae58207c6a668e, 0x7bbf1ed47b7a9596, 0x7b3055c77aaaa29d, 0x7a5b32737a44d45a, 0x7a265a02794e4f04, 0x790cbbe978f53b25, 0x78f5017b78675ac1, 0x7848aa4f78112634, 0x77febb3c774df075, 0x771158587706ecf0, 0x7626867c75f9d55d, 0x7569f46a75365748], fw [0x97e085f297becd44, 0x97bcbf5297ab7a73, 0x96a1522e961bc9e6, 0x9585e345956ad1f5, 0x95272c8a95093df5, 0x942528b593fc2b58, 0x93760e45934a1d5d, 0x93450a1d93427123, 0x92cbfa8092a17c61, 0x9233d1e19226eb68, 0x9223d08592216ea4, 0x90d94fc790a7fc02, 0x90a7e0df9058d239, 0x901b2d3c8fd475b4, 0x8f79dd548f42dc98, 0x8f1c9f6c8eca288b, 0x8e9d6f718e6a9d6a, 0x8dd274cb8da2373c, 0x8d8166a98d5b8d46, 0x8c69cfb48c64c931, 0x8c46d6118b3e4d1a, 0x8ae17f828a9110bf, 0x8a05ff898a016cd3, 0x89d5909b896e692a, 0x8941b7868940da26, 0x89044209887ab9f7, 0x883ca0fa87ea654f, 0x87a3fff2879b2c50, 0x869258808634598f, 0x85ece60185caac14, 0x85b5a44485743385, 0x8495416c8483d8f1], fw [0xa9f0370aa9d1d812, 0xa9a286a8a973b670, 0xa8ed995da8121964, 0xa7ce47a2a7a25796, 0xa7481391a729aa31, 0xa713be9da70cf0e5, 0xa6b2c1cfa6651ba2, 0xa6576defa608261a, 0xa576bae1a4f097f9, 0xa4dbc6f1a444ea46, 0xa4409947a432d083, 0xa41c141da32f7035, 0xa2b9833ba2b26187, 0xa2aa235ba295d2d5, 0xa1cb7757a1c34d7d, 0xa1870effa17812be, 0xa11f7d78a0b27912, 0xa089c3c8a02a6168, 0xa0155b829ffd7ddf, 0x9f95842b9f5f12cf, 0x9f373a6f9ec4cb7a, 0x9eb39bcc9e6e299a, 0x9db8a7e89d61f067, 0x9d2dd4b69cb513d6, 0x9c41e3089be9c53d, 0x9ae8046f9a1b932c, 0x9a0ccc8499c2a7d8, 0x998f555b9987ed34, 0x995665e699442502, 0x98bc35b8986996c1, 0x985d886e984f99c5, 0x984e2480980d3711], fw [0xb6891397b67b12e9, 0xb66c3a3bb669a249, 0xb63db161b5b093be, 0xb58ce69ab53bfd6f, 0xb50d0f43b4cb3b61, 0xb45bdd43b42341ab, 0xb40f92efb40f5df3, 0xb3cc5417b3be690c, 0xb3be1acdb3a0fad7, 0xb39b9006b33c81ae, 0xb2fb80a7b2a13762, 0xb29b8be4b28a6a2b, 0xb277c9d2b2084533, 0xb1dc544bb15ace4c, 0xb155edcfb11e1c55, 0xb0c14d7fb03f71fc, 0xb03b0886b02bad45, 0xb0203d11af7b69d3, 0xaf5cbdb7af3a32f0, 0xae9c7592ae86cf98, 0xae8559e8ae72a3db, 0xae5ad1e0ae31e074, 0xae2871dfadd51386, 0xada8cec3ad80a787, 0xad5b3c73ad4ef673, 0xad4bffedad35147a, 0xac1e5181ac02a547, 0xab96dc6cab77b822, 0xab67a721ab329be1, 0xab272800aaeaf84d, 0xaa3dcff6aa28de70, 0xaa1c7e61aa0a7309], fw [0xc98dfcd4c980fed5, 0xc973bd50c96d5595, 0xc96c61e5c9209706, 0xc905c542c8d006e4, 0xc8c4e8ecc7b966a1, 0xc7b37e55c77fd04b, 0xc75c97cbc6f4ec27, 0xc67b971fc60bb143, 0xc6077f8ac6042d26, 0xc564c095c537bfde, 0xc535c40cc4c3e07b, 0xc4aa5c30c44e67d4, 0xc421c1f2c420cef1, 0xc41bf1d3c3e31765, 0xc3cea330c3b28ca9, 0xc39ffcf7c29216a2, 0xc26e5f9cc256c068, 0xc2566035c2320cb3, 0xc1a72fd0c14c55de, 0xc0d98f78c0d91a42, 0xc0cd9180c0628365, 0xbfaa3d16bf57589b, 0xbf3f0270beab89f2, 0xbe739de6bdb9a2e2, 0xbd45d2babcbabb39, 0xbcae9e0fbc83006f, 0xbb636509bb56519a, 0xbab14423ba93d24a, 0xba445550ba346e24, 0xb9ee43b0b9891089, 0xb7fae3b7b7e99f23, 0xb7aa6a9cb6bc83ef], fw [0xdcb18036dc96434d, 0xdc6c773fdc677a70, 0xdc411ceedc2fa896, 0xdaee77bbda21e748, 0xd9a8e185d9847311, 0xd97fc176d927b9ca, 0xd921273ed87f090a, 0xd8455ed9d842d4e0, 0xd7f66f1cd7d04d4f, 0xd7ce4b80d6fa2e73, 0xd6da4d80d6ac99b6, 0xd68d1aa5d66704d5, 0xd62c429ad5a71c52, 0xd5549f61d4c89dca, 0xd454ed2ed2dfa04a, 0xd2460e0dd1eb8432, 0xd1e9a251d197b5d0, 0xd186de49d0e1ff04, 0xd0daf021d090173c, 0xcf3732f3cf32147f, 0xcf28290acf1ed8fc, 0xcebb99c6ce8c26c2, 0xce69ea48ce656cb1, 0xce5a1f86cdceb2ab, 0xcd86ad97cd6913aa, 0xcd419b32cd3163fa, 0xccf030edcc347f32, 0xcbe12d61cb6685ad, 0xcb1186e9cb062512, 0xcad20c1dca89e479, 0xca680c3aca54c5fe, 0xca3c4523c9f62884], fw [0xed0815a1ece235bf, 0xec68f517eb854183, 0xeb6e756beaca1ff0, 0xeabe4620ea17e40e, 0xea0aab83e9f4efc5, 0xe9e9045ae9d268bf, 0xe9baf1d8e9b79274, 0xe96680e0e947cad1, 0xe91a14cce906c7ad, 0xe90178a5e8cbf36b, 0xe7eb2579e7ca9e6f, 0xe789a2a6e741fbd8, 0xe7095702e6f5016f, 0xe6d1a7dbe6abb290, 0xe61fbe3fe61de5d8, 0xe5ce3872e5cb20fb, 0xe5822646e56bb1a8, 0xe556355ee4e47f15, 0xe4966414e4266e6e, 0xe4128b62e3e7a0d5, 0xe3ccae46e3c8b10a, 0xe3a9cb73e3328c50, 0xe2e09ec2e2b41403, 0xe29dd11ae25cfac8, 0xe22ddbcde21eb659, 0xe14724ade100968a, 0xe0919c23dfbbe152, 0xdf8d16c1df6b5130, 0xdf586fb9df2eb913, 0xdec1c828de62f6f4, 0xde3c7404ddcc6870, 0xdd2de40cdce33779], fw [0xfe7fe54dfe413fe7, 0xfe4087cafe275df2, 0xfe171264fd1c583b, 0xfcadceb4fc18748b, 0xfbe142a7fbcea363, 0xfb7dda84fb756e67, 0xfb0891befb063dfb, 0xfaf9b15efa258c01, 0xf9e07f68f971bac6, 0xf965feeff93f50f1, 0xf89ab056f873cb3a, 0xf7bb97abf6961db8, 0xf67bba29f6373c0e, 0xf5f9c1dcf5829c39, 0xf545ae5ef504a1d9, 0xf4c8c36bf496fea9, 0xf4395340f4385c75, 0xf42df0baf3dc6478, 0xf37af394f3717b58, 0xf35f6ea5f303b030, 0xf2dc673af2ba959a, 0xf28d073bf234c0a2, 0xf21bbd0ef19864c6, 0xf0bd3194f09775f5, 0xf080d1aef02402d8, 0xf01fbd5def7c09d1, 0xeefee10aeee7eb55, 0xeec204d9ee4b0a63, 0xee30a657edff2aeb, 0xedf153ededdfd1b9, 0xedba5ff8ed7b71e2, 0xed3d1846ed15d2e1], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc90858ff68a089, 0xff5b0e74ff181067]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0x11851f401129524d, 0x10ee42950f62db8a, 0xf6008470f5abd85, 0xf1b6c5a0ea43656, 0xe6535960dace020, 0xd6e79fc0d2afc09, 0xcb80e880c9f612d, 0xc61446a0c0da8d5, 0xbc0442a0bb32065, 0xba809d40b984636, 0xb7ae6dd0b412b2a, 0xb2e86830b264891, 0xad2c80e0aab7f18, 0xa9ded3409a57bd7, 0x9507d13089a83dd, 0x87b3b4d07f31ab6, 0x7ac4bbf076cd5bd, 0x6cdf8e806c4eb7b, 0x67dbd7c0607545a, 0x600c08405f85ccb, 0x5d72a5f059b8df5, 0x4b877d90492344a, 0x40d3ba103f392a1, 0x376b6080325f018, 0x3243c1302ca799f, 0x29937ce028d5dfe, 0x2646918025ae7fd, 0x1ebbeaa014e4b98, 0x13c404001319d63, 0xf87d0b00b2a7da, 0xa4cdfd006c80c3, 0x46c3ff00430056], fw [0x2092699a2001d41b, 0x1fda0fac1f905900, 0x1f44e4331eb2350c, 0x1e6aee621e5b3f4b, 0x1dfcfc191dfb58eb, 0x1dfad77c1df9f2fc, 0x1dad64561daa475a, 0x1d4aa7541d43ed05, 0x1d394cc11d35fa5d, 0x1d0eb2661ce460d5, 0x1ce0aec11c98e1cb, 0x1c5a56fb1c3d5146, 0x1bc965121b2733c6, 0x1b2612621b0914e9, 0x1a7b63711a4ba093, 0x1a2ae0a319c3e3d9, 0x1999fbd519901b52, 0x1980f5de192df544, 0x1928a84a189a7bd4, 0x1817a64a17dbf430, 0x1728845e16cb0bd0, 0x16c5d6b0168925d2, 0x163f49a31626fc97, 0x161acdc0160ba84c, 0x15f675d015f35b91, 0x15e62a4215a8419e, 0x1585404e154f9fab, 0x1492b8801436eebe, 0x13b6493412d555d9, 0x1293e35812881ed1, 0x1281283e1270dcb0, 0x11d941fc11c59f81], fw [0x301c402a2feb22b5, 0x2fe55bd72f772c10, 0x2f3b6ef12efc27be, 0x2eee9e922eed61ed, 0x2ec4f1182ec0a8d3, 0x2e5eb3872d7876b3, 0x2d50fe772d1d632b, 0x2c91c01c2c8882d8, 0x2c81748e2c00b0ea, 0x2bd2a0782b45056d, 0x2a583e4f2a258cbe, 0x2a24a635298700b8, 0x2977db442970a025, 0x291ed2e3291b7a08, 0x291b6f882917ac55, 0x28f4548828aa070f, 0x289df359285fda5c, 0x27d87ec327b9bad6, 0x2786c0fb2785c84e, 0x2748101226e9a85c, 0x2650a63325e5f3c6, 0x2580f202255f054c, 0x2492f77224633131, 0x23e3443a23d17fb1, 0x238881db237721ad, 0x23664c6923246b38, 0x22c491b4229f728f, 0x2292303522435420, 0x2230f812220ba470, 0x2200ea3621e64fac, 0x2145bdeb211f94ec, 0x2104330120ff16b3], fw [0x4392f18f43227bfe, 0x427c363542718366, 0x41f0135741bc7635, 0x418f6f17418d3c85, 0x416fbff2411b8173, 0x40f757fc409e4a10, 0x408f249c40298e61, 0x3f47c2123f3f1da1, 0x3f104cdc3ea6987a, 0x3e95324e3e92faa0, 0x3e73c90f3e1a2185, 0x3d518b763d3f3497, 0x3d3591843c1c3c4e, 0x3c0915f43c060cd7, 0x3bf6e7633beeeb57, 0x3be629cc3bc8314b, 0x3b69c9603b45db12, 0x3b0038e03ab5d420, 0x3a3ecc8e3a126bf9, 0x39a0f0de394ecd6e, 0x38fb229238ddd781, 0x37badf383798b8d2, 0x37864c84377e471b, 0x372cb2c236935719, 0x35a7e0a9356b84d5, 0x351cd25635124d68, 0x34ec7ecc345fb143, 0x33d889263372ea25, 0x3324ef6e3153b47f, 0x31342106311b5d64, 0x30620e00304af33b, 0x302c1615302b659e], fw [0x541e407853e3a0e3, 0x5355cc0353495a71, 0x52c9168e52bb2c4c, 0x52380b3251403d00, 0x51283f375124286d, 0x50b676ef50a387fd, 0x509afc81505e41e8, 0x502df5494fd824d5, 0x4fc8ff614f966edc, 0x4f51a14c4f45deba, 0x4ee9836a4ece8db2, 0x4e7edbb24e563039, 0x4e4f0e894e389971, 0x4e1d97364dd2faf0, 0x4d7177804d690945, 0x4d4bd2534d25aeef, 0x4d1c63db4cf97bc8, 0x4cccc2ae4ca4a161, 0x4c6036ed4c3e7f53, 0x4c2e33c54b680109, 0x4b55d5434adf1bad, 0x4a4635134a3fb7c3, 0x4a1d3a1d49f0a1c0, 0x49d73c5b491d5f5c, 0x48ea753d48a4992d, 0x489d01cf4830c010, 0x4761f08147302a47, 0x46aa0d34466bf437, 0x462b636a460e26ab, 0x457527ab4573786b, 0x45008b7e44ad96d0, 0x44782ab4446823a8], fw [0x67af964a67a1906b, 0x673b341c673646cd, 0x66b92967669ed081, 0x653c442264e3a75b, 0x64d5b8b264074f53, 0x6405609c6390b92d, 0x637c0bcb62e0945d, 0x62d9d70662ba753c, 0x62743d83625bd0b5, 0x616c571061689ca6, 0x61226ffc60824a45, 0x603fe05b601d8218, 0x6008c6f45f85bf89, 0x5f7a91fd5f49276c, 0x5eed63c95e814639, 0x5e69726c5e208846, 0x5e1ef73c5da96824, 0x5cc112e65ca83486, 0x5c439c525c0ecb8b, 0x5bc8fb855b7e2aa3, 0x5b7842e65b3e9842, 0x5abc102359e1ac33, 0x59bf2b30594db015, 0x59480b0e58f2d0ab, 0x58e3ab3758bae359, 0x584ae669582ab963, 0x580cd88558079300, 0x57679e6f56d2ad01, 0x569e4c4b568c1e76, 0x55ad58c455592b29, 0x5548df9b551e2e35, 0x54ca53a254598643], fw [0x7aa4cdd17a5b3273, 0x7a59b7d17a106191, 0x7a0dbb4478ef08be, 0x786402777862c24c, 0x7851621e77dfe703, 0x77d7789a77adc14a, 0x770cd2a276e12484, 0x76b8cc64767c3447, 0x7618f26075f9d55d, 0x75ef7f81758abf57, 0x74acea9874aa6626, 0x749bc631749b13c0, 0x745893ad74271d29, 0x73e6d6ce73afc91e, 0x7353264372cbb8d9, 0x72bc936572a58fda, 0x72846afc71f63d5d, 0x70af729770419c50, 0x703416456f42125e, 0x6f3213576f304248, 0x6f21c7c96eda08e9, 0x6e6a5bc36e5b364f, 0x6ccc03696c654d01, 0x6c57b8946c48a310, 0x6c125b926c10f360, 0x6b36d84f6b34c04b, 0x6b24e3dc6b0c3bea, 0x6ad0b6416ac06ab3, 0x6a3ec6d56961ef1e, 0x6956769868e661c4, 0x689d9dd5684bd19e, 0x6800266c67eb524a], fw [0x941e532293fc2b58, 0x92ffa09c92d2c0fa, 0x92c115b092338cfe, 0x923083e1921de1a5, 0x91fc039f91896e9c, 0x90a7e0df9036729a, 0x8ffdb1da8ee8733a, 0x8eb369718dd274cb, 0x8dbb12d88d6c3fd7, 0x8d4e2c398cc1ec21, 0x8cb388e68bf56247, 0x8bc4945b8bc1c525, 0x8ae17f828a63d26f, 0x89d599ab898df163, 0x898520738940da26, 0x892c2b0d890335cf, 0x889a813e884d2a96, 0x87b83e58873fc4f9, 0x86e3060486a4fc3a, 0x866ca0b9860fd2e1, 0x8574338584aaea5c, 0x8342a2dc8326c554, 0x8249cbab81c02e28, 0x814ba94a81141c4a, 0x80f224707fb177c2, 0x7f327ec07ed47e19, 0x7d86abd87d8308d6, 0x7d511d6e7d359ed8, 0x7d2c0a817cfba95a, 0x7ce3efa67cb2bf34, 0x7c96b1ef7c645650, 0x7c4144197b20ac54], fw [0xa5753cf2a5007f29, 0xa4f81f8ca3e6fb23, 0xa3b4d09da356d18c, 0xa323f2d2a2f739b8, 0xa2b26187a295c316, 0xa22b13fea22612c4, 0xa1e43cd6a1d51762, 0xa1d084aca16ced5f, 0xa16c0b83a0916d66, 0xa049d1d0a029d5c0, 0xa0206abfa00bb8d3, 0x9f8037719ed8e132, 0x9e5b371a9e4a9754, 0x9e3a4bc69dc4b5ae, 0x9d99c3ed9d61f067, 0x9cd4843e9cb4fa2f, 0x9c966b419c884115, 0x9c31b2c59b5d3749, 0x9b4aa2a09b29775d, 0x9b05a3db9acb0c9e, 0x9a70702b9a52c098, 0x9a3e0eac9a0ccc84, 0x99c20fa099c12b7b, 0x98e515f798b01178, 0x989cbac397e085f2, 0x979c273b96e9458a, 0x96c8c11a9686866c, 0x9669af8896658b9b, 0x95a8da9095a5d173, 0x9562eba695446167, 0x953ac3e69527412b, 0x95100e1d9442bbbf], fw [0xb6e51c1cb6a7031f, 0xb63db161b5ce0d4c, 0xb58d4a41b58ce69a, 0xb4f7c289b42e75a6, 0xb3cb1259b2ac5fd3, 0xb22fbbeab2084533, 0xb1eaab05b1deb78b, 0xb1dc544bb1646d51, 0xb1133cdbb0d958f8, 0xb09e621cb096d93b, 0xb0934f31b050572a, 0xb038ae9ab02ca047, 0xb0109302afdffc19, 0xafd8b92eafa1a97f, 0xaf965094af4b5bc4, 0xaf3a32f0aee8f64b, 0xae755d73ae1445db, 0xadd51386ad3f13d6, 0xace5c2ceace1d371, 0xac4424dcac411bbf, 0xabf6c9d3abcb4331, 0xab80ac7bab59c816, 0xab0af98eaace05fc, 0xaa879935aa61417b, 0xaa4ed367a9f60341, 0xa9f2acf7a9d69a08, 0xa99c30a2a973b670, 0xa8ed995da84e69e8, 0xa7956cbda761efa9, 0xa6994064a691ace7, 0xa66c874aa64ce912, 0xa5ba9deda576b0c3], fw [0xc9d75d0cc998b126, 0xc965e1f1c8e7d5cc, 0xc8e52b27c8e278cf, 0xc8d006e4c885f551, 0xc80a205fc77fd04b, 0xc75bed87c66873d1, 0xc5504446c52cd0b8, 0xc494d2cdc4608163, 0xc44cd4dbc44953c3, 0xc35c8b0ec301b3ba, 0xc295382ac2897aad, 0xc22bd569c1eb963a, 0xc1ac8104c165990d, 0xc14ce3b6c1210ce8, 0xc0628365c02a39fe, 0xbfff244dbff056b1, 0xbfe1313dbfcd29f6, 0xbfab6643bf8c6628, 0xbedc08bebe7648a8, 0xbe5ae284bdb5180e, 0xbd9b0466bd4f7abe, 0xbd45d2babd348ab0, 0xbd07d196bce5be2f, 0xbcbfafd2bc56b12f, 0xbc4665a1bc14021f, 0xbbe8dc9bbbe760b6, 0xbbc70ba9bb66bb2c, 0xbb60749dba60473c, 0xb96eced7b9591f9f, 0xb9359138b89eb48d, 0xb8953e22b891d52e, 0xb86bcef8b7d361ec], fw [0xdcb490cddc6262db, 0xdc3f808ddc20ddc2, 0xdb865957db856932, 0xdb0f4dd0dad56166, 0xd9a0c405d99cfe06, 0xd8ef1e05d886e086, 0xd87a603cd8393f4d, 0xd8188e2fd812c6d1, 0xd80105c5d7d7c3bb, 0xd7ce4b80d791b162, 0xd740255fd7267074, 0xd7240c1cd6bea65d, 0xd691db53d68d1aa5, 0xd653c256d59ff3d7, 0xd577530ad50b8fe9, 0xd50886ccd3b122e2, 0xd2af4c6bd282f7fc, 0xd25d4947d23d498a, 0xd2109070d1be7e8b, 0xd1581351d13e96c1, 0xd086182fcff933a6, 0xcfb8b6fccf9fb608, 0xcf34217acefd87c7, 0xcef81afbce700047, 0xce4a2ac2ce38ba22, 0xce0ad9f6cd46883d, 0xcd422a3fccf25f96, 0xccc8cc28cc43696a, 0xcbf0e413cbeddaf6, 0xcbe12d61cbc4ac61, 0xcad4dd30cace3b98, 0xca6aa3bdc9e3909b], fw [0xef6e6517ef5d6bb7, 0xef4ab09cef3d21ac, 0xef184f1def12084d, 0xef0f6f9eeee47817, 0xeee16efaeed5cf60, 0xedc1bac0edba5ff8, 0xedb922aeed8a51e9, 0xecb7b077ec8d2648, 0xeb95e1d6ea831b01, 0xea8011e4e966cda9, 0xe9607286e8ffe896, 0xe871a39ce832b488, 0xe7efaa76e7b80b45, 0xe6edf0d5e672c44d, 0xe6540148e62f4bc3, 0xe612bddfe6121e0a, 0xe5fbf5bde5cf3ca3, 0xe510b30be4e5750e, 0xe4966414e403970b, 0xe378a343e36683d9, 0xe359dd2ce31b8a92, 0xe30233dae2f64d0a, 0xe2e09ec2e2c0bdfa, 0xe1cf4361e13f416a, 0xe1333a05e08e4979, 0xdfac8729df6e6e2c, 0xdf6b5130df523b71, 0xdefa8d8edebc2ebc, 0xdea56aabde5f60e4, 0xde4aaef8de3c7404, 0xde017a48dd9549ce, 0xdd82e2d0dce149e7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd4ddeb, 0xffa824d1ff992bd1, 0xff42cfc0ff385ec2, 0xff181067fed043b2, 0xfec492fdfe8ed302, 0xfe5229e2fe3ebe17, 0xfdeed618fd893b21, 0xfc0d9423fbe1a33b, 0xfb76b778fb7380d5, 0xfb46c7bbfb0c2233, 0xfaf9b15efad1b77b, 0xfa9ee157f9eb506d, 0xf9856f57f949bd3d, 0xf947565af91b67ab, 0xf86aa6cdf8339fbd, 0xf7bb90faf6fb37e0, 0xf6aac51df569622d, 0xf5241241f504a1d9, 0xf4fcfbe5f4e5f944, 0xf4395340f4187aaf, 0xf41034c7f379ac33, 0xf3790560f3440414, 0xf2af1147f25c0ba2, 0xf1fe1ac5f1ebaeff, 0xf1a05d1ff187ae53, 0xf14d605ef09ae735, 0xf08c3af8f01dadb0]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffb7380d5, 0xfb46c7bbf6aac51d, 0xf5241241f4e5f944, 0xef184f1ded8a51e9, 0xea831b01ea8011e4, 0xde5f60e4d80105c5, 0xd7240c1cd25d4947, 0xd13e96c1c77fd04b, 0xbfff244db4f7c289, 0xaa879935a973b670, 0xa7956cbda5753cf2, 0x9dc4b5ae9669af88, 0x7cb2bf347a5b3273, 0x7851621e75f9d55d, 0x6e6a5bc36e5b364f, 0x6ad0b6416ac06ab3, 0x67af964a60824a45, 0x57679e6f49d73c5b, 0x48ea753d3bc8314b, 0x38ddd78137badf38, 0x3324ef6e2c00b0ea, 0x2492f77223246b38, 0x211f94ec1daa475a, 0x1ce460d517dbf430, 0x16c5d6b013b64934, 0x10ee429506c4eb7b]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 3
  | 6 => 16
  | 7 => 14
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x6783eb20
  | 4 => 0xe14cb
  | 5 => fw [0xe6ddfda4, 0x6737c4bc000f3405]
  | 6 => fw [0xff181067ed15d2e1, 0xdce33779c9f62884, 0xb6bc83efaa0a7309, 0x980d37118483d8f1, 0x7536574864d09a6e, 0x54c73bbd42ecf84a, 0x32c0109d1efefedf, 0xe06d8ed00563c29]
  | 7 => fw [0xf01dadb0dce149e7, 0xc9e3909bb7d361ec, 0xa576b0c39442bbbf, 0x7b20ac5467eb524a, 0x54598643446823a8, 0x302b659e20ff16b3, 0x11c59f8100430056]
  | 8 => 0x6c4eb7b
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
set_option maxRecDepth 1000000 in
def PTl3 : List ℕ := [0x7220]
set_option maxRecDepth 1000000 in
def PTl4 : List ℕ := [fw [0x8033000293240, 0x7330006b214001, 0xa2200005230007d3, 0x20003d3240050220]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x2cb335033a33001, 0xa021403ad34000b3, 0x20302a6315032d32, 0x3a2340011d3300, 0x2a92500284315021, 0x8350029db0100453, 0x400104330023f340, 0x266315025f33500, 0xf520501ef3500259, 0x3350257315034932, 0x2de340024a3150, 0x2ac3400233325029, 0x3330032234002b03, 0x3001b531001ce350, 0xa5330020134201, 0xfd32501f53150084, 0x33001de31501d331, 0x501bd31502493300, 0x33434001b1335014, 0xfa14023b33000212, 0x1025c230001b201, 0x1a131501a032501, 0x553400037340017e, 0x315017a335017031, 0x5037a3150157a040, 0x15a335014fb34037, 0x434001e733001e93, 0x3001053400186350], fw [0x17833000e133503, 0x8520503b63120157, 0x100008534000be31, 0x500b320503022150, 0x13f340012fb01008, 0xb31502ca340013f3, 0x500226313011a210, 0xa5350005f31500, 0x3a315024631500f5, 0x2210374330002932, 0x5002633500b43300, 0x3aa3410099350001, 0x2325022c35001143, 0x40008133003ba315, 0x2c100003735003, 0x7134002a1304039e, 0x3150341350038f33, 0x5038631503bd2240, 0x29d100004734002a, 0xc330011d340014f1, 0x4034e3150349335, 0x345335037910003, 0x14340036b35000b3, 0x240032f31500a420, 0x3016f340038d3400, 0x2f931502e220202f, 0x2335014f100012f1, 0x1e23300307100], fw [0x1e03, 0x4003983050399340, 0x1c533101ef34000, 0xd721000693310322, 0x31000ac305013032, 0x5015c10000f33400, 0x89340003a31301b, 0x532000fc32501231, 0xee335019f221]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x9c34100f720503, 0xe34000d2b400174, 0x316026933001bea0, 0x5033f3400023e300, 0x16ab15028d36100a, 0x1330004020602e83, 0x5001a635000a5304, 0x81350011136003, 0x5e360016a3150272, 0x221009b105008d35, 0x16122103553300, 0x35e340025733002c, 0x5a0301c4206019f3, 0x5002ed10000ef360, 0x160326012c30103, 0x3720500102050352, 0x10002dd350033234, 0x13536101fea020, 0x154b150157316009, 0xb100015822100881, 0x400b13500086104, 0x24733002ce20402, 0x933600149b25032d, 0x2050010221032034, 0xfd360036d2050, 0x150316014f31602e, 0xdb20002a306010c3, 0x4001f2206030b703], fw [0x1a4b45020435000, 0xd634003292010247, 0x34001ae10300e610, 0x4003c34003041000, 0x339360000d306015, 0x410300a43400198b, 0x2500cd20301f5100, 0xa740012233001, 0xe030100d51040222, 0x1000208206006135, 0xbf32402db3600, 0x2da205002730600b, 0xe36100b5100036e3, 0x6002fe3500253205, 0x157304012536100, 0x2934001e13510210, 0x3400190326013322, 0x27535000d21000, 0xfe3060318205035, 0xa330030b10502ef3, 0x5000fb72500df350, 0x9bb14020334003, 0x5a350018031600ba, 0x1050085221017d31, 0x60177b2501b52060, 0x1810001d5a01005, 0x220601a010002ba3, 0x6001b83600126360], fw [0x36f105000ab3001, 0x6a71501e210300ca, 0x340006b305010c36, 0x17e33000a43600, 0x9334001d5b35020, 0x92050023f2003493, 0x51025f360010d312, 0x26233002fe36003, 0x1e360031e3400227, 0x35000ea230022f35, 0xcc36101573060, 0x200350031b62000c, 0x4b31019c350011e2, 0x2100f33140352105, 0xef350034f10500, 0x8f34002ef36002a4, 0x20602d320401f320, 0x300eb324035f3400, 0x21b22101c4316013, 0x6703014672402dc3, 0x31011a3600291206, 0xe834002ff36001, 0x54100025734000d5, 0xb2301be103022920, 0x601aeb1501b43160, 0xed10400f5206024, 0x5203004435002141, 0x220221003c360], fw [0x212316034936102, 0x19206016a104029c, 0x340018935001e134, 0x1020f33603633600, 0x1d13050023f30024, 0xf350012020601e63, 0x600098340018c703, 0x72702035e35002, 0x132600ad20401c9, 0x36000dd36001be10, 0x2002110502862060, 0x1b835001f5b15030, 0xe330015410401f83, 0x1601eb2050362330, 0xad206031820600, 0x236000241000018, 0x105008134001f0b2, 0x5013431401f33360, 0x1d710000ef33001f, 0x5103014610401ae1, 0x200751000279206, 0x18f350001110501, 0x37340031035101ed, 0x316019c340000a10, 0x501eb33602df3500, 0x1ea33601e2b25003, 0x23400346330024f3, 0x6001bd3600218205], fw [0x2292040249b2500, 0xe4205003c3500251, 0x32601bd350007810, 0x5007510500721050, 0x106360020eb40019, 0x8104023520502cd3, 0x40035f350008d340, 0x20e340027730100, 0x636000cc3510237, 0xb1501c232102a420, 0x4006d313005b1050, 0xaf33000ce22102d, 0x1340023731502353, 0x2602283400326350, 0xba100003235001, 0x4662002912040104, 0x206022934601da36, 0x240205027da150, 0xe134002b8360001, 0xb221017810400623, 0x3001993500045105, 0x28f350037336002, 0x42360012e3610214, 0xb3201c7361022210, 0x40281350017b3050, 0x1a63600214a0502c, 0x1221028321600cd2, 0x4027d100013da02], fw [0x28b331008810000, 0xa835000a7350016c, 0x203036533000ba10, 0x202c020501ce3010, 0x14a2060283326015, 0x6330018a36003393, 0x40021036001aeb13, 0x2c9213012333002, 0x2210202003600052, 0x20402d320601e770, 0x3014234002fe3400, 0x2c5a0501a7330020, 0x33600274b150271b, 0x15025b36002f6340, 0x1be10401bf30402, 0x1c36002743150040, 0x204020f3500261b3, 0x5010c33002ed3200, 0x2ef340017c206028, 0x730102ce20601743, 0x602693160265336, 0x352340009135001, 0xae10400ef3400227, 0x3400194314016d36, 0x7122100881050, 0x25b3160032360013, 0xf350008610503483, 0x50014834002f0350], fw [0x349341001322101, 0xe2b23003d35000eb, 0x21402c5103023771, 0x502b6b1501f51040, 0xed105020522100c, 0xd20602bc31602bb3, 0x2601eb2040139321, 0x1e136102cc20600, 0x1610001932040343, 0x360025e35001e634, 0xe6105035a3400, 0x6235002b6103024, 0x8360010720503463, 0x4001d5b310265221, 0x2c1250034f10003, 0x203500021a510045, 0x10002bb206033935, 0x2a3b1502aa3160, 0xd5105016734001f, 0x923001e210400c4b, 0x41033233000e8330, 0x1d5b41012e35102, 0xa310401fe70201e6, 0x33001d7105029733, 0x6028433001c73510, 0x34fa050292336015, 0x634002b910001c43, 0x1400d633000cb205], fw [0x16b0402a310002, 0x3710403553500146, 0x71502ad360023d30, 0x5027471502f73160, 0x1f3206025b34002a, 0x3102037233002103, 0x500030100002b301, 0xc4a41024020403, 0x5f330031b10001af, 0x34002eb326032720, 0x5017e35002392210, 0x1787150313100022, 0xf330022210500baa, 0x4200942060322225, 0x2e23360352b3002, 0xb535002e1346016d, 0x3400148360024a70, 0x20137330009c3510, 0x1b834001dc206035, 0xc33001f5b1301a32, 0x301ae101002e221, 0xa930101db21600, 0xa836000111000240, 0x2060023500010235, 0x4a35000e6a130, 0x26236000d271002c, 0xe316029d35001ae0, 0xfb1050226350], fw [0x23f206013820403, 0x45205027d1040304, 0xa010310361033132, 0x6030e360011c2210, 0x2fe3300021100016, 0xa105027410402711, 0x402033300290350, 0x21b205011d36000, 0xe83500023e2000a5, 0x30501dd340007a20, 0x5026110402ef3300, 0x6d360019870201a, 0x3206007810001591, 0x500d4221031f342, 0x31e346020c20500, 0xd635002c5102011b, 0x350015410501a735, 0x22023003193260, 0xcb2060149105030, 0xbb350146105030f3, 0x16002836001a4100, 0xa10002b610200, 0x1b206030d336030c, 0x3160222b14036235, 0x26f30402352040, 0xfa1000227360022, 0x331401a3205001c3, 0x60000b35002f1301], fw [0x289305031136102, 0x3a33101ae10502b6, 0x104029f314002d10, 0xd273000872050, 0x1a41050086601036, 0xa3360261100034e2, 0x3036832601d5100, 0x23100029132403, 0x67326036534602a2, 0x33100ad205010b20, 0x30281330035e3360, 0x16a1000198105004, 0xe3600352b4002573, 0x60014835000e1350, 0x2e120300ac33003, 0x573160352b3502f0, 0x3600281360026520, 0x5034fb45025b3500, 0x11f350000c100006, 0x8340008133002473, 0x600142360015c221, 0x24c206004235001, 0xa634003433160058, 0x3300261b31029422, 0x1011522101072400, 0x26f3140146100026, 0x9314017810501771, 0x50262350020e740], fw [0x352a15003633102, 0x5a20602ce31401be, 0xa030043330033236, 0x17b30602b32050, 0x24b31024d340033, 0xf36002d6331002a3, 0x1601a92060067203, 0x86a15002731603, 0x623400021a410237, 0xb0100e13600023f0, 0x400b573000b5b300, 0x2b6b1301c420401b, 0xd34003443600018b, 0x45031b61001f1221, 0x1e316022733000, 0xb5330035f3600092, 0x21603553400011b1, 0x5036c20501b32210, 0x1a32040253204032, 0x236001eb20601be1, 0x501bb350000ab35, 0x11320502c510402, 0x33500309221019c, 0x3600186330011320, 0x400cc34100a83400, 0xb342001110302a, 0x3b14036fb350021b, 0x500083160007316], fw [0x1ab3060078b2501, 0x7710000eb216007d, 0x3400075b15026935, 0x72b250304b310, 0x1ff350014235001a, 0xe100026234000a32, 0x400073316030e350, 0x6f316006e32600, 0xee3600011102016f, 0x35002573500023e0, 0x1005bb3501f51050, 0x1a83610258205021, 0x920500c52130304b, 0x4102352060060336, 0x5a305031f22100, 0x7b250024e360025d, 0x60101f0105023a36, 0x30b104033e2060, 0x2473500304105005, 0x4326000823002a92, 0x2101fc3060045b15, 0x8210001e210502, 0x2836000be3510060, 0x35000f9221020e10, 0x4032600451040, 0xb63010346360008, 0xf36002d136000393, 0x3100d736001d5105], fw [0x18f360009c36100, 0xec24002491050023, 0x4000374221034635, 0x13da0100ad2030, 0xf9225035431302a, 0x5203000d30401932, 0x5001f710008d360, 0x6f304016822003, 0x64221014d360007d, 0x36002c8340033235, 0x33f35002371050, 0x34f10201cf203010, 0xc350004510301fc2, 0x2100a731602e6100, 0xa3336028b20303, 0x17221020236000bb, 0x350012a340009b10, 0x4032235000623600, 0x97316036170202f, 0xc20602d133000f13, 0x60021330100e6a15, 0x2141020088b1500, 0xc410000923260200, 0x340008d32602b610, 0x1002c36000883150, 0xf83500311351011, 0x3203026f306014a2, 0x21028134000cd205], fw [0x16d350004f35000, 0x6f30600123610280, 0x350000d31400fb32, 0x502dc22101871000, 0x295b010021104021, 0x4a4200edb15027d1, 0x50356206009b103, 0x160216008136002, 0xf930102383600270, 0x2060347361011320, 0x600eb32602d13500, 0x8f350018f34000f, 0x610000e933101643, 0x4000a4350024f340, 0x274105024122102, 0x71105001110400e0, 0x316007d350027171, 0x20235000e61030, 0x2c620501bf305027, 0xa10000d5b2502611, 0x5036236000f6b41, 0xa833000a733002, 0xf520100d1305020d, 0x3600075102022922, 0x100d510301e63500, 0x15c2060143350033, 0x4100035536002023, 0x4000c4a31005a306], fw [0x228350006133103, 0x2234000c82210143, 0x3360045b14032c30, 0x5023a34002ed7200, 0x10d35000db30100d, 0x1306019130101393, 0x1602b610501b9340, 0x311341013431602, 0x8622101b12060197, 0x350020e71001ac33, 0x178a15028d3510, 0x122331001020601f, 0xb350032036002792, 0x2102f033001b8312, 0x188350027410000, 0xca36002a3105023d, 0x30601f01000023e0, 0x4014661000887150, 0x352740023a350017, 0xd22600e8360036d2, 0x6032335002d3205, 0x29235002f034001, 0x4c205013d100000b, 0x340035a360024020, 0x302f322102192400, 0x11b130021b31019, 0xe20600d63600159a, 0x15010720600fbb25], fw [0x6234000751, 0x402c51050072104]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0x24403002cb3000, 0x18e240021a300006, 0x400000a6060021a6, 0x10001750001ba060, 0x21b61002fb31002, 0x7605002aa400001a, 0x60000e716001aa05, 0xdb300020f0400, 0x12b15000ce150028, 0x1060006e020007e0, 0x5001b6140030b300, 0xcf250025b41001, 0x3600012315001eb, 0x610030330002cb40, 0x1b2060005b2400, 0x4b400018e130024, 0xf240030b60000910, 0x6002635000261060, 0x2c3400020400000, 0x81060011f0500307, 0x50001f330001af04, 0x2bb60002ab3100, 0x24e010011b250012, 0xe54002a205001360, 0x50003b310014b400, 0x2ba400013b01003, 0x17050032a3000166, 0x40022605001ae03], fw [0x2cb50001910400, 0x1fa400013a01000a, 0x70600151000031a6, 0xd340002b1060, 0x1ae04001f340002, 0xa106000bb3400181, 0x30024f040009b60, 0xce02000e10500, 0x2ba3000184000020, 0xe020013702002760, 0x3001ae540008b320, 0x1af130008100002, 0xe7100013705002fa, 0x31000e6050012e30, 0x1b6050017b2600, 0x16b160031b40000c, 0x1040011e02001a40, 0x40018e5400047060, 0xa600018f03001, 0x2f140000760001af, 0x200171040016104, 0xfa210032a4000, 0x14b46000a100000d, 0xb60001ae24000b10, 0x5001360200184040, 0x13b360028350001, 0xc6030006e250013a, 0x510029106001b703], fw [0x16103003074000, 0x17a31001b6060021, 0xa400009340000a60, 0x500321020015b300, 0x31106001c205000, 0x8a40002e604002c7, 0x60000ce250029704, 0xce430018f1400, 0x281000011e150011, 0xf25002a606003010, 0x6001761200166210, 0xc5030017a30001, 0x4a600012f040024f, 0x3001ae530024f25, 0x2f106002e10600, 0x1bb16000d7300028, 0x360001af53001e72, 0x50027a21000eb140, 0x11e01001b316002, 0xd7040018e53001b1, 0x40024e230008606, 0x7e300019b0600, 0x12e140018f530024, 0x505002f706002d10, 0x6000cb2300011000, 0x1a103000cf03001, 0x4b6000051020018b, 0x150025a410030b50], fw [0x257020031b3000, 0x1ca2100271000012, 0x1040015350001cb3, 0x1002b62100261000, 0x313600004b30001, 0x7b31002d713001bb, 0x3100036030024e05, 0x24e25001e60400, 0x67020021705001b, 0x1030006f150012f0, 0x5001b61500256060, 0x1a1020024f43001, 0x7715001672500047, 0x30001fa600018f21, 0xf621001360400, 0x2d606002fb010000, 0x1060019103002e61, 0xe60300216210, 0x18e140018102002, 0x4f05001a40200222, 0x6002f6030015750, 0xce050006f0300, 0xd100001f7300024, 0xf200012e25001ae0, 0x50012f1500184020, 0x9b400009b50001, 0x2715001b7150006f, 0x2002b1000017103], fw [0x27604000310000, 0x21326002cb600021, 0x706001fb160013b3, 0x10009100000aa210, 0x6105000d750002, 0x9703001eb4600051, 0x600037050017105, 0x16105001f74000, 0x28b60001f1040015, 0xb60001ca05002760, 0x6001e6030026b600, 0x1ae15002c750002, 0x8b300003a210012e, 0x5001b7160013b41, 0xe6060024f5400, 0x176150011f03002a, 0x6050011e25001410, 0x2001ca4000041020, 0x26a500006f05000, 0x310600301000024f, 0x10018e050013105, 0x18f150010b3000, 0xaa4000176140004, 0x1000002106002450, 0x400245020007f200, 0x166050006405003, 0x11000017605001e6, 0x21002f6020001106], fw [0x185030004a5200, 0x1bb14002e714000c, 0xe10000b106002440, 0x4001b314000d3300, 0x17604002a726001, 0x3603002d60500216, 0x60019b04002d100, 0x24e24002675000, 0x30a60002d724001a, 0xe020018b13002e70, 0x40022b46000f6060, 0xc405000a106002, 0x260600307600000b, 0x500011f04001b105, 0x1fb50001bb0100, 0x1b6030006f34001e, 0x7060003a40001a10, 0x40011f01002e6030, 0x30a610007e04002, 0x83400019105002fa, 0x10017b100017b24, 0x16b14001ae0100, 0x24e13000cf150009, 0x1020007f30001810, 0x40028a5000081020, 0x163140021b26001, 0x2e150021a510026a, 0x600022603001b602], fw [0x24e20001810100, 0x1fa50002f7020013, 0xa410006505001c60, 0x5000fa4000184010, 0x17a100011f15002, 0x6b400020f01002aa, 0x5002e7150022a06, 0x24e53001800000, 0xce040032621001e, 0x1000024f53000010, 0x287500009a520, 0x28a40002e606000, 0x1350002c10000171, 0x2001bb210024b15, 0x2d604002a70600, 0x20e0500296040001, 0xb30000e106001b61, 0x60024103001ae430, 0x11e050018500001, 0x8f01000cf100030b, 0x40000d106000cf23, 0x22604001a50300, 0x2f704000c1050023, 0xb36000ea210018e1, 0x50018e43002c3300, 0x24e54001f102003, 0x1b60002d71600177, 0x14001fb40000e100], fw [0x2e614001210500, 0xc50500221000022, 0x6210013b510006f1, 0x4001fb140010b400, 0x276210028330000, 0x75000021b4100101, 0xcf04000d350, 0x13704002f60600, 0x24f210025b010012, 0xf300021105002bb5, 0x20015b5000111050, 0x24e140025605002, 0x87600029b3600241, 0x20030730001f105, 0x13703001240500, 0x8a21000e705001e, 0x1050008a300006e0, 0x5002910400003600, 0x244020030350002, 0x8b16000fb41000c4, 0x3002a100001a400, 0x12f25002810400, 0x114050006f350024, 0xf140026b460025a2, 0x10020702002c7400, 0x2f7050026b30001, 0x850100256040025b, 0x31001ba010021726], fw [0x18f23002570300, 0x2ea200028b400026, 0xb50002d6030006f5, 0x40006e1400121000, 0x13706000e704001, 0xa405001710600161, 0x60030b360023105, 0x30a51001671400, 0x2fb3600037060029, 0x102002eb360012f3, 0x40000a500013a210, 0x25a310014106001, 0x84050016100001f3, 0x6000065040022b61, 0x2e1040031b4100, 0x15b400017616001a, 0xf050013106001670, 0x6001af150024f150, 0x2d621002db36000, 0x433000281030001b, 0x40002e716000fa41, 0x12e04001e20600, 0x8a50001b706002d, 0x1040024e040018f0, 0x5002fb41002bb460, 0x2ab360032100002, 0xba210006e350030a, 0x5000124000029603], fw [0xc504000c40000, 0x1aa030000b300024, 0xe03002c3600018f2, 0x4002e60500261050, 0x115050022a21002, 0x4b130000b26000cf, 0x5001b2040014b50, 0x17602002d10200, 0xd760000cf02002d, 0xa210028b50000e62, 0x1001b1060020e030, 0x257040012f20002, 0x5602000f605002e6, 0x160030340001b714, 0x13a31002160500, 0x1a1050000b60002a, 0x603000e706000cf4, 0x3000cf14001ba310, 0x191060025706002, 0x5a01002eb2000177, 0x100018f13001fb30, 0x296050007e2000, 0x8621001af230006, 0xe040018105002410, 0x40032a500018e210, 0x10b600032b42002, 0x97060031b36000aa, 0x300011f02001f100], fw [0x24401000360600, 0x176100029b34001b, 0x704002a6210006b2, 0x5000ce230005b260, 0x18100001ea06003, 0x17600016704001fb, 0x600005104001a403, 0x2f7030006f0100, 0x1c6210004b420029, 0x1000028b140006f0, 0x40003b360012f350, 0x1b60002bb32001, 0xaf01001f350001e6, 0x500184030024400, 0x17712002910500, 0x1e6060006e540002, 0xb360013b21000e60, 0x40001b50000e7250, 0x20e040007100000, 0xcf54000ce140021a, 0x41001b7020024e15, 0x24e430001b4600, 0x287400006e010012, 0x5050006404001c10, 0x2270600281050, 0x1af240024503000, 0x6e34001ba040011f, 0x35000ce13001ea21], fw [0x2fa21001ba2100, 0x11e030030b41000d, 0xb40001af25001f10, 0x6000b104002db340, 0xce54001e106000, 0xcf130020f0200257, 0x500301050012e35, 0x18e01000db5000, 0x3222100177040012, 0x500000ab260018f2, 0x5001ae2300114000, 0x2c350002e105001, 0xa505000c4040021b, 0x510012f240006f24, 0x2e615000360500, 0x18e23002ab61002a, 0xa2100167050009b3, 0x18505002d1050, 0x1eb510009b42001, 0x705002d705001f7, 0x600011e350016a30, 0x8b42002450100, 0x16a21001af03000a, 0xb41002e7050004b5, 0x13a61002b1020, 0x2fb210024101001, 0x77050013b610011e, 0x40007f050025b21], fw [0x28a60001e70500, 0x244050014b300018, 0xf20000ce03002960, 0x6001af43001af140, 0x2e703000cf24000, 0xd36000176060018e, 0x250021100000a621, 0x297050018f4300, 0x18f040025603002f, 0x6050014750002210, 0x6000010500177160, 0x2aa41000eb16001, 0xc606000ce53001ca, 0x410017706000da60, 0x12f540012e2400, 0xf100000cf53000e, 0x316000db26000e10, 0x40017b300020f030, 0x20e010000b40000, 0x6e03000cb2500291, 0x3002c730000d740, 0x30b310006e2400, 0x12504002eb34000c, 0x10300166060020f0, 0x5001360600051030, 0x18e20000bb36003, 0x360002110600097, 0x400010760002fb61], fw [0x1, 0xaf54001ae140032a, 0x21002d7030032606, 0x6104000fa3000, 0x1b705002d7060005, 0x10500124040007f0, 0x4000e1020024f130, 0x1b6040012e34001, 0x8f540018e04001ae, 0x130024105002f604, 0xce240012e2000, 0x1a504002fa61001a, 0x5020024e21001770, 0x20003105002d7230, 0x24f230018e03002, 0xba50001850400222, 0x210010b310018502, 0x143500032b3200, 0x7400002d1030023, 0x106002ba60002873, 0x2fa41001f7500, 0x1ae250014100000, 0x6e150021a210006f, 0x250003621002e706]]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0xf, 0x540000e040000e03, 0x504000050200, 0xf200000e250000, 0xf430000f040000e2, 0xe010000f250, 0xe230000505000, 0x10000004030000f, 0x240000f130000105, 0xe210000f2300, 0x4050000f050000, 0x5010000101000040, 0x1000000000005000, 0xf010000e15000, 0xe4300005030000b, 0x1300001040000e05, 0xf150000f2100, 0xe1400001020000, 0x4020000f140000e5, 0x30000f530000b150, 0x1030000400000, 0xe540000f0300004, 0x40000e240000e13]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 128 (Sgen 128 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_1 : span (Z 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 1 0 = true := h_3_0_1
set_option maxRecDepth 1000000 in
theorem h_4_0_9 : span (Z 4) 9 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 9 0 = true := h_4_0_9
set_option maxRecDepth 1000000 in
theorem h_5_0_16 : span (Z 5) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_16_16 : span (Z 5) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_32_16 : span (Z 5) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_16 : span (Z 5) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_64_16 : span (Z 5) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_80_16 : span (Z 5) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_16 : span (Z 5) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_112_16 : span (Z 5) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_128_16 : span (Z 5) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_3 : span (Z 5) 3 144 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_32 : span (Z 5) 32 96 = true := @span_join (Z 5) 16 96 16 h_5_96_16 h_5_112_16
theorem j_5_128_19 : span (Z 5) 19 128 = true := @span_join (Z 5) 16 128 3 h_5_128_16 h_5_144_3
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_64 : span (Z 5) 64 64 = true := @span_join (Z 5) 32 64 32 j_5_64_32 j_5_96_32
theorem j_5_0_128 : span (Z 5) 128 0 = true := @span_join (Z 5) 64 0 64 j_5_0_64 j_5_64_64
theorem j_5_0_147 : span (Z 5) 147 0 = true := @span_join (Z 5) 128 0 19 j_5_0_128 j_5_128_19
theorem z_5 : span (Z 5) 147 0 = true := j_5_0_147
set_option maxRecDepth 1000000 in
theorem h_6_0_16 : span (Z 6) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_16_16 : span (Z 6) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_32_16 : span (Z 6) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_16 : span (Z 6) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_64_16 : span (Z 6) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_80_16 : span (Z 6) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_16 : span (Z 6) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_112_16 : span (Z 6) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_128_16 : span (Z 6) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_16 : span (Z 6) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_160_16 : span (Z 6) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_176_16 : span (Z 6) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_16 : span (Z 6) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_208_16 : span (Z 6) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_224_16 : span (Z 6) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_16 : span (Z 6) 16 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_256_16 : span (Z 6) 16 256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_272_16 : span (Z 6) 16 272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_16 : span (Z 6) 16 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_304_16 : span (Z 6) 16 304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_320_16 : span (Z 6) 16 320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_16 : span (Z 6) 16 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_352_16 : span (Z 6) 16 352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_368_16 : span (Z 6) 16 368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_16 : span (Z 6) 16 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_400_16 : span (Z 6) 16 400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_416_16 : span (Z 6) 16 416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_16 : span (Z 6) 16 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_448_16 : span (Z 6) 16 448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_464_16 : span (Z 6) 16 464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_16 : span (Z 6) 16 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_496_16 : span (Z 6) 16 496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_512_16 : span (Z 6) 16 512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_16 : span (Z 6) 16 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_544_16 : span (Z 6) 16 544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_560_16 : span (Z 6) 16 560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_16 : span (Z 6) 16 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_592_16 : span (Z 6) 16 592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_608_16 : span (Z 6) 16 608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_16 : span (Z 6) 16 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_640_16 : span (Z 6) 16 640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_656_16 : span (Z 6) 16 656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_16 : span (Z 6) 16 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_688_16 : span (Z 6) 16 688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_704_16 : span (Z 6) 16 704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_16 : span (Z 6) 16 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_736_16 : span (Z 6) 16 736 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_752_16 : span (Z 6) 16 752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_16 : span (Z 6) 16 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_784_16 : span (Z 6) 16 784 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_800_16 : span (Z 6) 16 800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_16 : span (Z 6) 16 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_832_16 : span (Z 6) 16 832 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_848_16 : span (Z 6) 16 848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_16 : span (Z 6) 16 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_880_16 : span (Z 6) 16 880 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_896_16 : span (Z 6) 16 896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_16 : span (Z 6) 16 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_928_16 : span (Z 6) 16 928 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_944_16 : span (Z 6) 16 944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_4 : span (Z 6) 4 960 = true := by decide +kernel
theorem j_6_0_32 : span (Z 6) 32 0 = true := @span_join (Z 6) 16 0 16 h_6_0_16 h_6_16_16
theorem j_6_32_32 : span (Z 6) 32 32 = true := @span_join (Z 6) 16 32 16 h_6_32_16 h_6_48_16
theorem j_6_64_32 : span (Z 6) 32 64 = true := @span_join (Z 6) 16 64 16 h_6_64_16 h_6_80_16
theorem j_6_96_32 : span (Z 6) 32 96 = true := @span_join (Z 6) 16 96 16 h_6_96_16 h_6_112_16
theorem j_6_128_32 : span (Z 6) 32 128 = true := @span_join (Z 6) 16 128 16 h_6_128_16 h_6_144_16
theorem j_6_160_32 : span (Z 6) 32 160 = true := @span_join (Z 6) 16 160 16 h_6_160_16 h_6_176_16
theorem j_6_192_32 : span (Z 6) 32 192 = true := @span_join (Z 6) 16 192 16 h_6_192_16 h_6_208_16
theorem j_6_224_32 : span (Z 6) 32 224 = true := @span_join (Z 6) 16 224 16 h_6_224_16 h_6_240_16
theorem j_6_256_32 : span (Z 6) 32 256 = true := @span_join (Z 6) 16 256 16 h_6_256_16 h_6_272_16
theorem j_6_288_32 : span (Z 6) 32 288 = true := @span_join (Z 6) 16 288 16 h_6_288_16 h_6_304_16
theorem j_6_320_32 : span (Z 6) 32 320 = true := @span_join (Z 6) 16 320 16 h_6_320_16 h_6_336_16
theorem j_6_352_32 : span (Z 6) 32 352 = true := @span_join (Z 6) 16 352 16 h_6_352_16 h_6_368_16
theorem j_6_384_32 : span (Z 6) 32 384 = true := @span_join (Z 6) 16 384 16 h_6_384_16 h_6_400_16
theorem j_6_416_32 : span (Z 6) 32 416 = true := @span_join (Z 6) 16 416 16 h_6_416_16 h_6_432_16
theorem j_6_448_32 : span (Z 6) 32 448 = true := @span_join (Z 6) 16 448 16 h_6_448_16 h_6_464_16
theorem j_6_480_32 : span (Z 6) 32 480 = true := @span_join (Z 6) 16 480 16 h_6_480_16 h_6_496_16
theorem j_6_512_32 : span (Z 6) 32 512 = true := @span_join (Z 6) 16 512 16 h_6_512_16 h_6_528_16
theorem j_6_544_32 : span (Z 6) 32 544 = true := @span_join (Z 6) 16 544 16 h_6_544_16 h_6_560_16
theorem j_6_576_32 : span (Z 6) 32 576 = true := @span_join (Z 6) 16 576 16 h_6_576_16 h_6_592_16
theorem j_6_608_32 : span (Z 6) 32 608 = true := @span_join (Z 6) 16 608 16 h_6_608_16 h_6_624_16
theorem j_6_640_32 : span (Z 6) 32 640 = true := @span_join (Z 6) 16 640 16 h_6_640_16 h_6_656_16
theorem j_6_672_32 : span (Z 6) 32 672 = true := @span_join (Z 6) 16 672 16 h_6_672_16 h_6_688_16
theorem j_6_704_32 : span (Z 6) 32 704 = true := @span_join (Z 6) 16 704 16 h_6_704_16 h_6_720_16
theorem j_6_736_32 : span (Z 6) 32 736 = true := @span_join (Z 6) 16 736 16 h_6_736_16 h_6_752_16
theorem j_6_768_32 : span (Z 6) 32 768 = true := @span_join (Z 6) 16 768 16 h_6_768_16 h_6_784_16
theorem j_6_800_32 : span (Z 6) 32 800 = true := @span_join (Z 6) 16 800 16 h_6_800_16 h_6_816_16
theorem j_6_832_32 : span (Z 6) 32 832 = true := @span_join (Z 6) 16 832 16 h_6_832_16 h_6_848_16
theorem j_6_864_32 : span (Z 6) 32 864 = true := @span_join (Z 6) 16 864 16 h_6_864_16 h_6_880_16
theorem j_6_896_32 : span (Z 6) 32 896 = true := @span_join (Z 6) 16 896 16 h_6_896_16 h_6_912_16
theorem j_6_928_32 : span (Z 6) 32 928 = true := @span_join (Z 6) 16 928 16 h_6_928_16 h_6_944_16
theorem j_6_0_64 : span (Z 6) 64 0 = true := @span_join (Z 6) 32 0 32 j_6_0_32 j_6_32_32
theorem j_6_64_64 : span (Z 6) 64 64 = true := @span_join (Z 6) 32 64 32 j_6_64_32 j_6_96_32
theorem j_6_128_64 : span (Z 6) 64 128 = true := @span_join (Z 6) 32 128 32 j_6_128_32 j_6_160_32
theorem j_6_192_64 : span (Z 6) 64 192 = true := @span_join (Z 6) 32 192 32 j_6_192_32 j_6_224_32
theorem j_6_256_64 : span (Z 6) 64 256 = true := @span_join (Z 6) 32 256 32 j_6_256_32 j_6_288_32
theorem j_6_320_64 : span (Z 6) 64 320 = true := @span_join (Z 6) 32 320 32 j_6_320_32 j_6_352_32
theorem j_6_384_64 : span (Z 6) 64 384 = true := @span_join (Z 6) 32 384 32 j_6_384_32 j_6_416_32
theorem j_6_448_64 : span (Z 6) 64 448 = true := @span_join (Z 6) 32 448 32 j_6_448_32 j_6_480_32
theorem j_6_512_64 : span (Z 6) 64 512 = true := @span_join (Z 6) 32 512 32 j_6_512_32 j_6_544_32
theorem j_6_576_64 : span (Z 6) 64 576 = true := @span_join (Z 6) 32 576 32 j_6_576_32 j_6_608_32
theorem j_6_640_64 : span (Z 6) 64 640 = true := @span_join (Z 6) 32 640 32 j_6_640_32 j_6_672_32
theorem j_6_704_64 : span (Z 6) 64 704 = true := @span_join (Z 6) 32 704 32 j_6_704_32 j_6_736_32
theorem j_6_768_64 : span (Z 6) 64 768 = true := @span_join (Z 6) 32 768 32 j_6_768_32 j_6_800_32
theorem j_6_832_64 : span (Z 6) 64 832 = true := @span_join (Z 6) 32 832 32 j_6_832_32 j_6_864_32
theorem j_6_896_64 : span (Z 6) 64 896 = true := @span_join (Z 6) 32 896 32 j_6_896_32 j_6_928_32
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_128 : span (Z 6) 128 768 = true := @span_join (Z 6) 64 768 64 j_6_768_64 j_6_832_64
theorem j_6_896_68 : span (Z 6) 68 896 = true := @span_join (Z 6) 64 896 4 j_6_896_64 h_6_960_4
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_768_196 : span (Z 6) 196 768 = true := @span_join (Z 6) 128 768 68 j_6_768_128 j_6_896_68
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_452 : span (Z 6) 452 512 = true := @span_join (Z 6) 256 512 196 j_6_512_256 j_6_768_196
theorem j_6_0_964 : span (Z 6) 964 0 = true := @span_join (Z 6) 512 0 452 j_6_0_512 j_6_512_452
theorem z_6 : span (Z 6) 964 0 = true := j_6_0_964
set_option maxRecDepth 1000000 in
theorem h_7_0_16 : span (Z 7) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_16_16 : span (Z 7) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_32_16 : span (Z 7) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_16 : span (Z 7) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_64_16 : span (Z 7) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_80_16 : span (Z 7) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_16 : span (Z 7) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_112_16 : span (Z 7) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_128_16 : span (Z 7) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_16 : span (Z 7) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_160_16 : span (Z 7) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_176_16 : span (Z 7) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_16 : span (Z 7) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_208_16 : span (Z 7) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_224_16 : span (Z 7) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_16 : span (Z 7) 16 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_256_16 : span (Z 7) 16 256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_272_16 : span (Z 7) 16 272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_16 : span (Z 7) 16 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_304_16 : span (Z 7) 16 304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_320_16 : span (Z 7) 16 320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_16 : span (Z 7) 16 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_352_16 : span (Z 7) 16 352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_368_16 : span (Z 7) 16 368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_16 : span (Z 7) 16 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_400_16 : span (Z 7) 16 400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_416_16 : span (Z 7) 16 416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_16 : span (Z 7) 16 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_448_16 : span (Z 7) 16 448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_464_16 : span (Z 7) 16 464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_16 : span (Z 7) 16 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_496_16 : span (Z 7) 16 496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_512_16 : span (Z 7) 16 512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_16 : span (Z 7) 16 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_544_16 : span (Z 7) 16 544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_560_16 : span (Z 7) 16 560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_16 : span (Z 7) 16 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_592_16 : span (Z 7) 16 592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_608_16 : span (Z 7) 16 608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_16 : span (Z 7) 16 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_640_16 : span (Z 7) 16 640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_656_16 : span (Z 7) 16 656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_16 : span (Z 7) 16 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_688_16 : span (Z 7) 16 688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_704_16 : span (Z 7) 16 704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_16 : span (Z 7) 16 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_736_16 : span (Z 7) 16 736 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_752_16 : span (Z 7) 16 752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_16 : span (Z 7) 16 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_784_16 : span (Z 7) 16 784 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_800_16 : span (Z 7) 16 800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_16 : span (Z 7) 16 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_832_16 : span (Z 7) 16 832 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_848_16 : span (Z 7) 16 848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_16 : span (Z 7) 16 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_880_5 : span (Z 7) 5 880 = true := by decide +kernel
theorem j_7_0_32 : span (Z 7) 32 0 = true := @span_join (Z 7) 16 0 16 h_7_0_16 h_7_16_16
theorem j_7_32_32 : span (Z 7) 32 32 = true := @span_join (Z 7) 16 32 16 h_7_32_16 h_7_48_16
theorem j_7_64_32 : span (Z 7) 32 64 = true := @span_join (Z 7) 16 64 16 h_7_64_16 h_7_80_16
theorem j_7_96_32 : span (Z 7) 32 96 = true := @span_join (Z 7) 16 96 16 h_7_96_16 h_7_112_16
theorem j_7_128_32 : span (Z 7) 32 128 = true := @span_join (Z 7) 16 128 16 h_7_128_16 h_7_144_16
theorem j_7_160_32 : span (Z 7) 32 160 = true := @span_join (Z 7) 16 160 16 h_7_160_16 h_7_176_16
theorem j_7_192_32 : span (Z 7) 32 192 = true := @span_join (Z 7) 16 192 16 h_7_192_16 h_7_208_16
theorem j_7_224_32 : span (Z 7) 32 224 = true := @span_join (Z 7) 16 224 16 h_7_224_16 h_7_240_16
theorem j_7_256_32 : span (Z 7) 32 256 = true := @span_join (Z 7) 16 256 16 h_7_256_16 h_7_272_16
theorem j_7_288_32 : span (Z 7) 32 288 = true := @span_join (Z 7) 16 288 16 h_7_288_16 h_7_304_16
theorem j_7_320_32 : span (Z 7) 32 320 = true := @span_join (Z 7) 16 320 16 h_7_320_16 h_7_336_16
theorem j_7_352_32 : span (Z 7) 32 352 = true := @span_join (Z 7) 16 352 16 h_7_352_16 h_7_368_16
theorem j_7_384_32 : span (Z 7) 32 384 = true := @span_join (Z 7) 16 384 16 h_7_384_16 h_7_400_16
theorem j_7_416_32 : span (Z 7) 32 416 = true := @span_join (Z 7) 16 416 16 h_7_416_16 h_7_432_16
theorem j_7_448_32 : span (Z 7) 32 448 = true := @span_join (Z 7) 16 448 16 h_7_448_16 h_7_464_16
theorem j_7_480_32 : span (Z 7) 32 480 = true := @span_join (Z 7) 16 480 16 h_7_480_16 h_7_496_16
theorem j_7_512_32 : span (Z 7) 32 512 = true := @span_join (Z 7) 16 512 16 h_7_512_16 h_7_528_16
theorem j_7_544_32 : span (Z 7) 32 544 = true := @span_join (Z 7) 16 544 16 h_7_544_16 h_7_560_16
theorem j_7_576_32 : span (Z 7) 32 576 = true := @span_join (Z 7) 16 576 16 h_7_576_16 h_7_592_16
theorem j_7_608_32 : span (Z 7) 32 608 = true := @span_join (Z 7) 16 608 16 h_7_608_16 h_7_624_16
theorem j_7_640_32 : span (Z 7) 32 640 = true := @span_join (Z 7) 16 640 16 h_7_640_16 h_7_656_16
theorem j_7_672_32 : span (Z 7) 32 672 = true := @span_join (Z 7) 16 672 16 h_7_672_16 h_7_688_16
theorem j_7_704_32 : span (Z 7) 32 704 = true := @span_join (Z 7) 16 704 16 h_7_704_16 h_7_720_16
theorem j_7_736_32 : span (Z 7) 32 736 = true := @span_join (Z 7) 16 736 16 h_7_736_16 h_7_752_16
theorem j_7_768_32 : span (Z 7) 32 768 = true := @span_join (Z 7) 16 768 16 h_7_768_16 h_7_784_16
theorem j_7_800_32 : span (Z 7) 32 800 = true := @span_join (Z 7) 16 800 16 h_7_800_16 h_7_816_16
theorem j_7_832_32 : span (Z 7) 32 832 = true := @span_join (Z 7) 16 832 16 h_7_832_16 h_7_848_16
theorem j_7_864_21 : span (Z 7) 21 864 = true := @span_join (Z 7) 16 864 5 h_7_864_16 h_7_880_5
theorem j_7_0_64 : span (Z 7) 64 0 = true := @span_join (Z 7) 32 0 32 j_7_0_32 j_7_32_32
theorem j_7_64_64 : span (Z 7) 64 64 = true := @span_join (Z 7) 32 64 32 j_7_64_32 j_7_96_32
theorem j_7_128_64 : span (Z 7) 64 128 = true := @span_join (Z 7) 32 128 32 j_7_128_32 j_7_160_32
theorem j_7_192_64 : span (Z 7) 64 192 = true := @span_join (Z 7) 32 192 32 j_7_192_32 j_7_224_32
theorem j_7_256_64 : span (Z 7) 64 256 = true := @span_join (Z 7) 32 256 32 j_7_256_32 j_7_288_32
theorem j_7_320_64 : span (Z 7) 64 320 = true := @span_join (Z 7) 32 320 32 j_7_320_32 j_7_352_32
theorem j_7_384_64 : span (Z 7) 64 384 = true := @span_join (Z 7) 32 384 32 j_7_384_32 j_7_416_32
theorem j_7_448_64 : span (Z 7) 64 448 = true := @span_join (Z 7) 32 448 32 j_7_448_32 j_7_480_32
theorem j_7_512_64 : span (Z 7) 64 512 = true := @span_join (Z 7) 32 512 32 j_7_512_32 j_7_544_32
theorem j_7_576_64 : span (Z 7) 64 576 = true := @span_join (Z 7) 32 576 32 j_7_576_32 j_7_608_32
theorem j_7_640_64 : span (Z 7) 64 640 = true := @span_join (Z 7) 32 640 32 j_7_640_32 j_7_672_32
theorem j_7_704_64 : span (Z 7) 64 704 = true := @span_join (Z 7) 32 704 32 j_7_704_32 j_7_736_32
theorem j_7_768_64 : span (Z 7) 64 768 = true := @span_join (Z 7) 32 768 32 j_7_768_32 j_7_800_32
theorem j_7_832_53 : span (Z 7) 53 832 = true := @span_join (Z 7) 32 832 21 j_7_832_32 j_7_864_21
theorem j_7_0_128 : span (Z 7) 128 0 = true := @span_join (Z 7) 64 0 64 j_7_0_64 j_7_64_64
theorem j_7_128_128 : span (Z 7) 128 128 = true := @span_join (Z 7) 64 128 64 j_7_128_64 j_7_192_64
theorem j_7_256_128 : span (Z 7) 128 256 = true := @span_join (Z 7) 64 256 64 j_7_256_64 j_7_320_64
theorem j_7_384_128 : span (Z 7) 128 384 = true := @span_join (Z 7) 64 384 64 j_7_384_64 j_7_448_64
theorem j_7_512_128 : span (Z 7) 128 512 = true := @span_join (Z 7) 64 512 64 j_7_512_64 j_7_576_64
theorem j_7_640_128 : span (Z 7) 128 640 = true := @span_join (Z 7) 64 640 64 j_7_640_64 j_7_704_64
theorem j_7_768_117 : span (Z 7) 117 768 = true := @span_join (Z 7) 64 768 53 j_7_768_64 j_7_832_53
theorem j_7_0_256 : span (Z 7) 256 0 = true := @span_join (Z 7) 128 0 128 j_7_0_128 j_7_128_128
theorem j_7_256_256 : span (Z 7) 256 256 = true := @span_join (Z 7) 128 256 128 j_7_256_128 j_7_384_128
theorem j_7_512_256 : span (Z 7) 256 512 = true := @span_join (Z 7) 128 512 128 j_7_512_128 j_7_640_128
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_373 : span (Z 7) 373 512 = true := @span_join (Z 7) 256 512 117 j_7_512_256 j_7_768_117
theorem j_7_0_885 : span (Z 7) 885 0 = true := @span_join (Z 7) 512 0 373 j_7_0_512 j_7_512_373
theorem z_7 : span (Z 7) 885 0 = true := j_7_0_885
set_option maxRecDepth 1000000 in
theorem h_8_0_16 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_16_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_32_16 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_3 : span (Z 8) 3 48 = true := by decide +kernel
theorem j_8_0_32 : span (Z 8) 32 0 = true := @span_join (Z 8) 16 0 16 h_8_0_16 h_8_16_16
theorem j_8_32_19 : span (Z 8) 19 32 = true := @span_join (Z 8) 16 32 3 h_8_32_16 h_8_48_3
theorem j_8_0_51 : span (Z 8) 51 0 = true := @span_join (Z 8) 32 0 19 j_8_0_32 j_8_32_19
theorem z_8 : span (Z 8) 51 0 = true := j_8_0_51
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower6 : ∀ t : ℕ, HasCircuitSize 6 f6 t → 10 ≤ t := by
  refine prove_base 6 128 9 f6 rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide +kernel⟩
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

theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 11 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fT f6
    (by decide +kernel)
    (rowVec 7 10) (rowVec 7 14) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 3) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96451__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_96451__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672207234464419597840446882990864247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672207234464419597840446882990864247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96451__k11.upper, PEqualNP.Outside.V_meta_96451__k11.lower⟩
