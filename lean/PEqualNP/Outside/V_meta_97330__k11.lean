import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_97330__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x5070703370737) 64) 0x55575703775777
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
def f6 : BFn 6 := fun x => (1415101583656759 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [3, 11, 19, 35, 43, 49, 51, 3, 6, 7, 11, 19, 22, 23, 26, 27, 35, 43, 6, 12, 13, 14, 22, 28, 29, 36, 37, 38, 44, 45, 46, 52, 54, 12, 13, 26, 28, 29, 56, 58, 26, 49, 56, 57, 58, 36, 37, 49, 52, 53, 56, 57, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2, 10, 18, 34, 42, 48, 50, 1, 4, 5, 9, 17, 20, 21, 24, 25, 33, 41, 2, 8, 9, 10, 18, 24, 25, 32, 33, 34, 40, 41, 42, 48, 50, 4, 5, 18, 20, 21, 48, 50, 10, 33, 40, 41, 42, 4, 5, 17, 20, 21, 24, 25, 0, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 24, 25, 32, 33, 34, 40, 41, 42, 48, 50, 0, 1, 5, 8, 9, 10, 16, 17, 18, 20, 21, 24, 25, 32, 33, 34, 40, 41, 42, 48, 50, 0, 1, 2, 4, 8, 9, 10, 16, 17, 18, 20, 21, 24, 25, 32, 33, 34, 40, 41, 42, 48, 50, 0, 1, 2, 4, 5, 8, 16, 17, 18, 20, 21, 24]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x49212a4884a92c25, 0x494aca242513ae80, 0xffffffffc00001ff, 0xfffaca242513aeff], fw [0x104a409129024148, 0x120011894864005f, 0xffffffffffffffff, 0xfff011894867ffdf], fw [0x61800302000c0800, 0x6063603600003300, 0xffffffffffe00, 0x36037fffc3300], fw [0x82038c1c0e307071, 0x838c1d0071bac412, 0xfff0000000000000, 0xc1dfe71bac412], fw [0xfc0c0fe0303f8181, 0xfc0f80f981c0f864, 0x0, 0xf9ff981c0f864], fw [0xff0003fc001fe, 0x1ec1fe030078, 0x0, 0xffec1fe030078]]
def NN : ℕ → ℕ
  | 3 => 2
  | 4 => 32
  | 5 => 180
  | 6 => 1140
  | 7 => 942
  | 8 => 52
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8b987f60278becaa]]
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa0046a6f89ef011, 0xf2c861a9f083e2b7, 0xe8b40a39e10ae720, 0xdc565502d9ebbf9b, 0xd57a5124cca9738c, 0xc5d4eaf6b11f4d0f, 0xae3392a1ac9c57ac, 0xa9a20249a402363c, 0x9f7e80058e865bcc, 0x8e07bcd88ba4f283, 0x86dcd5f2859b811c, 0x5d42a8924e452f03, 0x4567656237232e9a, 0x2d2e35e42cc47ed3, 0x2c4befdf207d8b65, 0x1d0db74e1b397d49]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x5cdfe2605a477ed7, 0x5a072fc8587df28c, 0x581db65450dbaf5d, 0x4e8d467b4e6ccdb0, 0x4e3a0f384d0b951f, 0x4abe1c4d4a63b281, 0x49665ed44721131a, 0x457fdbfa456028d8, 0x43fe860f4293df97, 0x4275113a4124e7d8, 0x40a5a8643ed722f7, 0x3e031c263b113ad7, 0x34e14c8634858a78, 0x30b8bcbe3047e8de, 0x2e5846a52c6134cb, 0x2ae1cbd52aa99542, 0x28f4f47c28594797, 0x28419b9f271a273a, 0x2441f3d720912159, 0x1d61eff61d1a3951, 0x1d0db74e1c102f2c, 0x1b041ef71afcb3cc, 0x1a9df6eb1a4ed3e9, 0x19236f2e18a4983b, 0x18a28012176ffca5, 0x16d8167415577d99, 0x13bc89d8132a05fa, 0x1134cde70bfaaed7, 0xb9779380b5fbe5a, 0xaa65f710a3f4f78, 0xa3d8fb104febcbf, 0x1789dcd0016fb04], fw [0xa3441b6fa2701a90, 0xa1f19c3ea149a85e, 0x9f1bb9d39c11a9d9, 0x9b2c46199ab3b725, 0x9a1d59d9983a1e84, 0x974e329195ec8fc8, 0x953388b193cf4864, 0x926ed898923695da, 0x905fde558f65edfe, 0x8d8afc658d5e72cb, 0x8c9600ff8bf92b2b, 0x8b757e948b3187af, 0x8a7e7685892851cc, 0x88e9385d8578869d, 0x8407cc6983cb737d, 0x81f65ad5812835fb, 0x80a8d9377fc69332, 0x7eea94417ea6ae53, 0x7e61f5f87df4cf14, 0x7c9176097b17bf0e, 0x7a9f301a79b37ec1, 0x76b8cf9674f5d72c, 0x748bbae7747bd06c, 0x71e9fd6a70885aa1, 0x701ccff96ff512d6, 0x6dbc30ae6ba45d51, 0x6b60f789690fb0e9, 0x68cf3a6668a9b41f, 0x64e1722c63f3455e, 0x628f0511627b3923, 0x5eebaa025eb418cb, 0x5df6eab55df0d6bd], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfcee2312faef97e7, 0xfa37ff2cf9aee6d6, 0xf9acb777f77cd98f, 0xf765562df65790f8, 0xf43d0662f42b689a, 0xee1b08f0ecf364a8, 0xe9c63b76e7dcd4c7, 0xe68f07b3e4ed3009, 0xe3ac2c25e388efbc, 0xe3114dcde1afab04, 0xe13addd5df9afac0, 0xdf1f95d6ddd3e027, 0xdcd99c07db127dcc, 0xd7f427a5d6632c30, 0xd0b97299d052988f, 0xd03799aecede78d0, 0xce18de13ca113c34, 0xc5dc1815c445623f, 0xc3b81684c045edb9, 0xb8635b77b716077e, 0xb5d6d2b0b5480fbc, 0xb4014effb0f6c804, 0xac939cd4ac71f456, 0xab6ba3d4a575fc45, 0xa4835f0aa471c142, 0xa3f19649a3d46e3e]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0xd73a2e20d5df694, 0xd2613730d09b3b9, 0xc6450270c51cdfe, 0xbc98b210b8353f2, 0xb0ad0df0ae86fe2, 0xae0bfcf0adefd37, 0xaba9a5b0ab2f81e, 0xa8e57070a5102c1, 0x9f965fd09e6106e, 0x8bfd19a08b757ee, 0x885afbd086173de, 0x8504bbd08500362, 0x821828907ef63dc, 0x7ce4985077f2dd9, 0x6f53d9506e0e85a, 0x6d6e7e806d246a2, 0x6ae857106446d4e, 0x632bb0405eeacd8, 0x5c0f3ef05a9c890, 0x5a4e6960572a79b, 0x56306680495822f, 0x4545713042c7991, 0x41bfb0b04032549, 0x3ee15af03d323c0, 0x3d20abb0355b84a, 0x32692c203096da2, 0x2f34b3502f067eb, 0x2deca2302cbf914, 0x1c2527501b12450, 0x1927a30016e7122, 0xc942600066e4bd, 0x2248330003d0ac], fw [0x1b0d0eaa1b089f99, 0x19cc8f98191197bc, 0x1906b3d21904c6b9, 0x18f6b8ba18ddcbcb, 0x18b728e61879c55c, 0x18557c53184beba3, 0x180bc9dd17a2a74a, 0x179fac6f1762c6e9, 0x175fbb1a172d9c6d, 0x170d367316d06458, 0x168131ef15fc71ec, 0x15abb64115525063, 0x153bdcde15246791, 0x14ceded614a1d862, 0x14780e56144a05bd, 0x143bece2142031f1, 0x1419b90613e7e468, 0x13b5189d1393cf22, 0x130c8a0b12f97b28, 0x12a5e0641293f0db, 0x1264cb531237112c, 0x118bcf2c116435f1, 0x111638f710f896ad, 0x10d78fed103ea4a9, 0x10381dfe100434e3, 0xff051f40fde0523, 0xfb9fcb40f28603a, 0xf028ca00e9d26b8, 0xe9507480e9448f2, 0xe3586aa0e0422de, 0xdf87d770ddd4e1f, 0xd9ff9d90d789e05], fw [0x28d458a528cbdef9, 0x28c9b73f2875fae9, 0x27acf89127abc5c1, 0x2793b4e42790f1fc, 0x27613ade2749f8e3, 0x273969a026c4e4a8, 0x2670ed57266acbcd, 0x25bcae18255b784b, 0x24fdd6ec24c3234e, 0x24bb03de24a3be11, 0x249f1adf249088f4, 0x248ddebb244920f6, 0x23e010f323ac04b6, 0x2340d20a233d5d07, 0x233b19cd22b26b20, 0x22b01c02225dbc30, 0x224f47f222442ebb, 0x221625192188dad2, 0x21230c422121c634, 0x20e55a0120cb93f0, 0x206866a320546b7b, 0x201414a720100ccd, 0x1ffd2f141f737532, 0x1f1c3db41ef83545, 0x1ecaca241eb3e45f, 0x1eb2f69a1e7c2a86, 0x1e78e6f71e4f2fbb, 0x1de247bb1da52a6f, 0x1da4efc51d31b910, 0x1cd482071c40af78, 0x1c085a4d1c016ada, 0x1bc4ab671b6c90a5], fw [0x37479acc37294ce6, 0x36ea998236659351, 0x364b6c1c36017bdc, 0x35b60f48358b4d70, 0x3566d76e3549a62c, 0x351e31db34f932d2, 0x34b65f6d343cceab, 0x3435d25f340f245d, 0x338f57ef335c1b34, 0x331a277232e934a0, 0x32ac43e5324b9837, 0x3201c32b31c8854e, 0x3107857d30e55908, 0x3002eb442ff90941, 0x2ff28c2e2fa3ce8c, 0x2f5d9b242f524d38, 0x2f171e172f0e7b5c, 0x2eaa939f2e84a647, 0x2e70f2ca2e4ffe83, 0x2e2406c12df18ccf, 0x2db0c5ab2d44dd92, 0x2d3a9a7e2d20804c, 0x2d0c2e042cbe49c9, 0x2c63e7c62c473118, 0x2bb9a4802b64571b, 0x2ae190172a986da2, 0x2a4d58d72a46d82a, 0x2a4153482a327068, 0x2a3127dd2a04c660, 0x29b9894c2986f68d, 0x29752df629517555, 0x28fc3aa028e844a4], fw [0x48ca840a488b3f6c, 0x486a3b414852e0ed, 0x4841395f48334457, 0x47ff459d47f2ac13, 0x47eecded4728161c, 0x47045d7b46af22c6, 0x45f4096045908864, 0x458ffa81457849ce, 0x45685f624503499d, 0x44b0cd6b4487debd, 0x443dddd7440e97cf, 0x43ed4e1a43a50ea6, 0x435a38ea430924ec, 0x42ef2cb342e9bfaf, 0x42acc501429a53c5, 0x41a367f441792080, 0x4163615f414905f1, 0x413ffbbc411db6f2, 0x406cd4c04039d929, 0x3f48b22a3f2b5b9f, 0x3ec38f963e3d5205, 0x3e3693803df6cec6, 0x3db9b17a3db976d0, 0x3da926ec3d46401b, 0x3cf300083bce5f57, 0x3ba220573b965114, 0x3b46a4e83b1d26a4, 0x3ae462973ae124c1, 0x3ab6858a3a060d89, 0x38f7866f38c911f3, 0x3897237f387bb273, 0x3825f03537b53947], fw [0x58ad244f58968289, 0x58437912583f5715, 0x5836a0d5581befb7, 0x5808bc9b5800d4b4, 0x57dfaa2f57c977fd, 0x56584ef255df6f4d, 0x558a708b555e2d37, 0x554bc0fc54cec0f5, 0x54b004c954527266, 0x542dd05554262fb4, 0x54127c3753c33e32, 0x5370a23f5337cd40, 0x52aa0f435298717b, 0x527bd3fd51efb6d1, 0x51e31afe51da8bee, 0x51c81ced51602910, 0x50c4f62250a77fd1, 0x509618fb506d4e69, 0x5017724f4fe7fbad, 0x4f6a03024f4f89f0, 0x4ef2fec24e9dc40d, 0x4e92d0394e8e47e0, 0x4e6a3b3f4e388dcc, 0x4e0a27dc4dba13d9, 0x4d7e9bc84d2857bc, 0x4c8811d14c6c9f8e, 0x4c46dc9c4c378e6d, 0x4c2f9ac54c12c112, 0x4bc6ea384bb47a4a, 0x4ba269214b3563b5, 0x4b02f34c4a2ec457, 0x49edbfe14996c09f], fw [0x6913684d68df0b15, 0x68d220ec68be6e11, 0x68ac5854689fc677, 0x6890b620680c62f7, 0x67a8b6ec679fc188, 0x6781b1a3676af953, 0x67372d2b6716f43e, 0x66d8307d6645473b, 0x65db629665c1ff5d, 0x65a50f6f65968783, 0x64c6df82649c65c8, 0x645aba276434a81b, 0x63f3455e63d81ced, 0x63a6d826636bc59b, 0x629b6f6a627fab03, 0x624d6b3862376897, 0x61d2bd6961a7082e, 0x6117dca160d03767, 0x60c20eb460a214d9, 0x6086febc601e4fd9, 0x5fb0c16c5f185176, 0x5eeb0cfe5ed2de0c, 0x5e91eded5decc14f, 0x5d705d975d37ff18, 0x5c73dab85c134679, 0x5becf5895beb9923, 0x5be97ba65b85c530, 0x5b5b2bf35b3a00f0, 0x5b0e7ad95aaddb53, 0x59e7a9ca59c85cfd, 0x596cfce858f1327b, 0x58d9b00858c0505b], fw [0x74d49c90740bc4ac, 0x73f299ad73db6cc5, 0x739257737342aa15, 0x73320bb372f60667, 0x727b9bf172587dd5, 0x723362367219cf13, 0x71e9fd6a716d5a80, 0x713aa1fd71375e6e, 0x70d5cfcf7092bd2b, 0x708a4c2b70885aa1, 0x701840427004cb6e, 0x6fc20a596fbafc39, 0x6fa1d6c36f92f97e, 0x6f85e5f36f739441, 0x6f5c886a6f51f508, 0x6f4d17056f490692, 0x6f2fcfa16f02242c, 0x6e7ec24a6e5644a5, 0x6e3506056e2eb931, 0x6d92427a6d860949, 0x6d5cb9016d33d8d9, 0x6d28973d6ceb0c68, 0x6ce3c5ab6c1d2365, 0x6bb530316b60f789, 0x6b383cd36b3183ee, 0x6af4bd8b6a6f8eb6, 0x6a6f31c66a50efe4, 0x6a4cb36a6a434b62, 0x6a2e3be36a048214, 0x6a0246ec69ec13e4, 0x69ccc73669b41ad5, 0x69ad47b069a0747b], fw [0x824f782f823a184e, 0x81d5958e81d2e9f8, 0x81b34c1f8193a612, 0x815807a4810a1d21, 0x80b004468078da8e, 0x8072b000806e2b39, 0x802b22a4801d5afe, 0x7f3574367f05a88f, 0x7ed1320f7eb1ccd2, 0x7ea2798d7e7cdfd0, 0x7e71f8fc7e663285, 0x7e4d75707e115976, 0x7de9fda27de5027f, 0x7da7ae397d34fcf3, 0x7c6fac157bcef8d2, 0x7bbd4ea87ba6f735, 0x7b80f8ba7b43a474, 0x7b2301e47b17bf0e, 0x7afd6d457af368c2, 0x7aeea5b27ac2625e, 0x7a9f592f7a7d3808, 0x7a75a0b27a628935, 0x7a4d7f617a32f727, 0x7a08705a798183f3, 0x79144680790affc7, 0x78d0b12e78c1ab5a, 0x78c162ff787b7dca, 0x782459b677ba8ef9, 0x7790780a76abfb2f, 0x76664bcd764b96b6, 0x7632538c759ef796, 0x753d4b5874ebf854], fw [0x91211a8e9113ce1f, 0x90cc0e46909c71fa, 0x9091685490383592, 0x90036afc8fee3cd7, 0x8fcfc5508fa78089, 0x8f5abedd8f2543fc, 0x8eed8e858ee56f15, 0x8eb4f1ba8e772992, 0x8e732dd18e43e120, 0x8e30dfda8e01e069, 0x8ddf318f8d794fab, 0x8d74cae38d283633, 0x8cb58e9a8c3c65a4, 0x8c1cf2d08bc9b73c, 0x8b98d9438b757e94, 0x8b4cc3de8a300d7a, 0x8a009aef89d6c5dc, 0x89beef4e89b9babb, 0x899b28768946a8eb, 0x87ff9b9087e12409, 0x87cf95a687bad528, 0x8779776986feed3e, 0x86ecb78886c65073, 0x865c6d8c86346c8e, 0x8614a86c85d72e5e, 0x85c2551784e870bc, 0x84b0fc0e8458b26c, 0x842e24bd84216434, 0x84043cdf836b6e57, 0x835dc746833e1838, 0x83348cc182d90d91, 0x82bbee4a8295bf4b], fw [0x9f49fb419f489d12, 0x9f1a2f9a9f152ba5, 0x9f0344649ef605e4, 0x9ee252679ed36cbd, 0x9e637c8d9e259826, 0x9d871dd59d727c8d, 0x9d6bee7d9d6431a8, 0x9cc00deb9ca3bb64, 0x9c66664e9c5561b3, 0x9c2b041d9b5b2b61, 0x9a38d1b79a1cf765, 0x99e68d9399c6fa58, 0x99c2d4f2996d9a3d, 0x995bbb769928cd8b, 0x98f68c9a98e2343a, 0x98b0556b98a4d5b5, 0x984e71f8981b00c9, 0x9815715b97bb5880, 0x97b395f2977e043a, 0x96bab3b9969ed724, 0x9678c43d958d0301, 0x9584bfd1957d4d36, 0x953388b194e9239b, 0x94d7c968949f8b2b, 0x9469ce8394469a2a, 0x94204bb793eac6ba, 0x93d31c3593b9581b, 0x92d5624692cf1bcd, 0x92b5332092a78d21, 0x9251c64a918b6163, 0x9180d703916adb80, 0x914f2908912b96e2], fw [0xaea7f31dae8bb09d, 0xae52b868ae208af8, 0xad7e0975ad43b2d0, 0xad339023acf9fc70, 0xaca076abab9859a7, 0xab649012ab5bf006, 0xaad80cacaa9ee50d, 0xaa973ff7aa708c40, 0xaa4ca5e3aa3209f0, 0xa9c5b848a924c624, 0xa919e611a8d0bb5d, 0xa8abd2cea7f2515a, 0xa7e41cb1a7cf5c33, 0xa739cab5a6f99111, 0xa6f16747a6bccbb9, 0xa670f68fa6707f8e, 0xa649f00ea614396d, 0xa610b50da5f030fe, 0xa5bac7dfa5827dcc, 0xa4e0f0c1a4ae2e48, 0xa4820a86a44402fa, 0xa43078c0a40a6227, 0xa3b3dabea34e32c9, 0xa34913cca2f3c514, 0xa2b66b35a2934d79, 0xa20d545ea1ea1c99, 0xa1e77103a1b4b28b, 0xa1b3de7ea160ecb0, 0xa0e52de1a0e21a16, 0xa0c48b51a09ef6b2, 0xa00412a29f9d2938, 0x9f7fdaf99f6ca581], fw [0xbebced9cbebbcb84, 0xbdeffb65bdb2a71f, 0xbd1f8da7bc907a42, 0xbc5ddf99bc3e251a, 0xbbf28824bba1e9e4, 0xbb9f9d78bb9f2f15, 0xbb58a291b9fb149e, 0xb9dae4e5b9d75bfd, 0xb9934c73b9822148, 0xb9739151b8bc857c, 0xb8b487b3b862f903, 0xb856bc8db83350f4, 0xb815e019b7c42c35, 0xb7a5c937b7786ba4, 0xb6eafb68b64ca043, 0xb64a48f1b627be14, 0xb6015a1eb5fb044a, 0xb5f5dc76b500fe6e, 0xb4f43f36b4be9063, 0xb4897923b486f882, 0xb483ba6bb464f924, 0xb45587a7b419cf6d, 0xb3ec66d9b3e7a340, 0xb3be0f92b365a4ab, 0xb3608c50b3373bb7, 0xb300ec2eb2664d55, 0xb24deb82b223eba7, 0xb179985bb11b63e4, 0xb0c52f58b0ad8f1e, 0xb0ab38c6b0681b46, 0xafa6e954afa2b505, 0xaf48b839aebe138a], fw [0xcbb720b1cb9197f1, 0xcb7fda76cb54c6ec, 0xcae67849cac6ff18, 0xcab38088ca827a2e, 0xca590967ca12636f, 0xca0e0a36c9be3a49, 0xc9924f7ec95549de, 0xc911a12bc8b4d8af, 0xc84a281dc845aa7b, 0xc83e0bf1c8385964, 0xc79b28f1c716bcfb, 0xc6f65727c6857d9a, 0xc65e7719c650ceea, 0xc5afe0e9c5901c3a, 0xc55ed8abc5379634, 0xc52a7908c4ea267f, 0xc4e41020c4d8468a, 0xc4c2b553c45a3b0b, 0xc446878ec4299e5a, 0xc35807fec33b895f, 0xc2eabb92c2a7413e, 0xc29a1c10c293d8e7, 0xc28a0498c27f2827, 0xc2604e3ac2547a9b, 0xc24beb8bc1e360e6, 0xc1df1a9bc18b8e41, 0xc136d401c13621fd, 0xc0b3ce4dbfe97157, 0xbf967506bf8262d1, 0xbf4ac2babf2b2f7f, 0xbf270a19bf0a8cef, 0xbee4f850bedb9adc], fw [0xda37eee0d9e5066b, 0xd9d5a0c6d9bd64b5, 0xd9906d34d984c7ea, 0xd97c603fd90ebc85, 0xd90d518ed8c4c177, 0xd8592468d84fd9bc, 0xd819dfcad7f31140, 0xd78c5f69d76c9f47, 0xd7456c65d69cbe2b, 0xd60f6dedd60b3fc3, 0xd597e1acd58f077b, 0xd5443e72d525d872, 0xd51f28c2d4ee197a, 0xd42e5678d4167f1b, 0xd40c2844d375135b, 0xd362e008d35e971b, 0xd30c7185d2f8c3c3, 0xd2e8d948d2d51990, 0xd2ccfa20d27eccaf, 0xd22151a6d21eb3b8, 0xd1822a1fd16002b8, 0xd13c8b17d0f201bd, 0xd0dd9530d0c21629, 0xd0bfbfd1d0499b10, 0xd04387b7d038c964, 0xd02e5ef7cfcb9ffb, 0xcf8d0052cf562a97, 0xcebc7a28ce6c9e18, 0xce5562c7ce19d36d, 0xcd61876fcd1b87a7, 0xccb42cddcc601b0b, 0xcc2100e0cbf6c31e], fw [0xeab9ad37ea79cff7, 0xea663407ea3c7bb1, 0xea0a8c95e997312a, 0xe97d9854e8fb9d46, 0xe8f981d5e8e65dda, 0xe8c87bcce83bc4ad, 0xe81803cbe7f18fb0, 0xe7e35d4ee7ce755e, 0xe7c48361e7955aa8, 0xe7779976e7564139, 0xe68d4f63e66555f5, 0xe51910e9e4ed3009, 0xe4eccd95e481db42, 0xe43fd003e3e58f79, 0xe3a5f281e361eb3d, 0xe354308ce330281d, 0xe28b2eb0e286f6cf, 0xe274d545e26bd038, 0xe2632c68e2387c59, 0xe1b57f80e1941191, 0xe1910869e103d29f, 0xe0d421fde09da3b8, 0xe06a3085e0525dad, 0xe023f42be00495b5, 0xdf4a822bdf0ad15d, 0xdef021e7dec173b6, 0xdeb31e90de048270, 0xdda53876dd99f6da, 0xdd77f2e6dccefed4, 0xdc52ac25db689404, 0xdb658f45dafe7ee5, 0xdabe1307da9f9b80], fw [0xf72f4865f72728b9, 0xf6cdcd29f67f5a4b, 0xf666d0dbf637bf60, 0xf60c0c8ef5ccc7f0, 0xf5609355f4557fe0, 0xf42b0626f3ca39da, 0xf3bfd945f3a0918d, 0xf38a4010f3765869, 0xf323ec3bf2d210e8, 0xf2a36183f29721e2, 0xf28a56a1f281c577, 0xf2333ac3f1f54688, 0xf1f1c9b8f1c96741, 0xf17489c3f1687e1c, 0xf11ae55cf0e40f9d, 0xf0b810e5f091063b, 0xf0666a27f05e221b, 0xef84b9abef7582b9, 0xef5b36ddef51e0b6, 0xef13d92aeee35899, 0xeec3bbafee7ecb02, 0xee79ad5cee69e615, 0xee2e5a78ee190dd6, 0xedf93bbeedcfe39f, 0xedce27e5ece37107, 0xecd7b328ecd1109b, 0xec5a8c4eec53e99a, 0xec1856d2ebcba7bc, 0xebc0a4d5ebb50411, 0xeb946181eb80faae, 0xeb7a3981eb6ecce2, 0xeafbcacdead3e8d2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe125fffda132f, 0xffd16e30ffb906fd, 0xff5eee22ff56ceb2, 0xff53909bff2199dc, 0xff1de9acff08a141, 0xff02349ffee8fd11, 0xfee40082fec7a59b, 0xfec1ee61fe94eb02, 0xfe6a8845fe5211bb, 0xfdfaadd5fdbb6937, 0xfd8858e2fd20e2d8, 0xfd0e64c7fc55748d, 0xfb43d08ffaf33ca2, 0xfad29a12fac6dd31, 0xfac0b22ffabea33b, 0xfab4228bfaad0573, 0xfa802a22f9dd0c70, 0xf9d1ebc0f9b80888, 0xf9994ef5f985176d, 0xf97f5fa0f97acc36, 0xf97ab442f90238c9, 0xf8f09f98f88a62b5, 0xf8793f56f840f543, 0xf83cfcc2f813d4e7, 0xf80f830ef7704cdb, 0xf76cafcef7484a93]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0xfb9fcb40f3818d2, 0xed524270e434b8c, 0xe35ae150e31adc4, 0xe0774be0ce07fdc, 0xcbfc1490ac60004, 0xaa5e3400a8e5707, 0xa8543950a62e78c, 0xa4300520a3dda8a, 0x9d267bb09cbf246, 0x98000ce097cde03, 0x9416f97093c3538, 0x91f614809184942, 0x8d3c1df08bfd19a, 0x8badc3708a6f432, 0x88ec87b0832c129, 0x7f85c2b07ef63dc, 0x7e3785c0790d1c0, 0x70f07d306b4ff07, 0x68fd98106874e20, 0x6048103056fd9be, 0x50c1d4404f41353, 0x47c442a0408aff2, 0x3ec871c03cfb32c, 0x39b6c66036b7d5e, 0x32692c20313f69d, 0x311a3c602d86ce2, 0x270b55601a54f37, 0x16ab5fb016a77d0, 0x160cdf50150c83f, 0x1237416011a3f1e, 0xd19dcb00783d86, 0xd056b000384cb], fw [0x1f03b0651eb4c511, 0x1e91ab341e61fc2e, 0x1e037de71da4efc5, 0x1d9b2dbb1d520131, 0x1d49eafe1c5825d2, 0x1bfffd1c1bd8e65e, 0x1b74f7ac1b393606, 0x1b089f991af922df, 0x1adb46d71a0a60f1, 0x1a0020f219f5d82d, 0x19dc9d9a19c5ab72, 0x1992d6ab198138e3, 0x196516f51962c15c, 0x1939f3331897dbdd, 0x18557c531847edc6, 0x178d88f8175bd63e, 0x172f72e3171ab108, 0x16c3c56e15f61605, 0x15eef0ba15ce1212, 0x1586aaad15525063, 0x153fc41714cd63c0, 0x14a1d8621487c6ee, 0x142ac03c1407e9f4, 0x13ea451713d8935e, 0x13a344b11380b5f5, 0x12eb42bf12d9a4f7, 0x1285c7e1125718ad, 0x1255d36a1211276d, 0x11e5053910ad541b, 0x10a15e0e109f429e, 0x10119fa91009cd26, 0xfde05230fd4f1b1], fw [0x319a0af4315ea3fe, 0x313d43fd309e2ae5, 0x3093bb2e308c8d1d, 0x308bbc992fe1416f, 0x2f5518b22f3f2691, 0x2ec036192eadd16e, 0x2e38a8dc2e2406c1, 0x2dfe2f132d167344, 0x2c96d9fd2c63e7c6, 0x2bf40ea82b965e63, 0x2b7e18282b2135be, 0x2a23d83529a00baa, 0x29970eae296d4d32, 0x293cf5d3293407f9, 0x28ed081f28d458a5, 0x28c6124828925f89, 0x2879f64f28123ec3, 0x26feea8926f251ac, 0x26c5031c26a4608c, 0x267ecbed261eb686, 0x26107c0c2589cf02, 0x257302882567b9f2, 0x255c4c282502590d, 0x2457aa5a23d624f3, 0x23521ee223462285, 0x22982e00224ed28f, 0x216d65b2214e548c, 0x21048c0b208b5508, 0x2088e4222058b8f0, 0x204d664620239d7c, 0x201414a71fb0796e, 0x1f81fd881f07fc3e], fw [0x45dc7f4c45908864, 0x458906224538534a, 0x4516e0184487debd, 0x4467d50443cfd0a0, 0x435a38ea430c924d, 0x42567a27420ebc72, 0x41c998a941bc5af9, 0x417bf8284162615b, 0x40e72be240a63516, 0x405f399b403cda4c, 0x3faf31523f6e259c, 0x3f6aa44c3ed20182, 0x3e526b5d3e3d289a, 0x3e3691c83e19b6fc, 0x3e06ba213dfc1104, 0x3dae771d3da2792b, 0x3c6cacdd3c30ae4e, 0x3bd5128e3b92db3a, 0x3abacd6f3a6eed2d, 0x3a1ee7fc39e77738, 0x39cf6c9939954660, 0x396c1f1b38bd238b, 0x38ab85c3388f08da, 0x388ccc2c387b2e64, 0x382a6d9637bf9fd3, 0x372fb7d235cb4429, 0x3555655a3549a62c, 0x3509c70c3440919e, 0x343c17a3341c70ff, 0x33ebb14e3379e78e, 0x335c1b343321ddf6, 0x32eca57f32804be6], fw [0x58b4eecb58ad244f, 0x586db59558437912, 0x582da73957ec6881, 0x57e7d51757482e86, 0x56d2cdca56c13002, 0x56aeb6d456189e9f, 0x55f6cf0a55dd55bc, 0x55d26e145595d634, 0x558a708b556080cc, 0x555e2d3754cf5187, 0x54a4c841544f5adb, 0x541168b153e81f72, 0x53e75dc551fb0f24, 0x51e4298c5190f51c, 0x5107d13a50a043a4, 0x50624f694fdbf374, 0x4fd586fd4f4f3b1e, 0x4eda36b84ed18259, 0x4de6b0234d69cae7, 0x4d408b864ce0b1bc, 0x4cab61084c83cb13, 0x4c60b9944c3a4e00, 0x4b1e16044adc5e42, 0x4a668e344a57ea9f, 0x4a2ec45749edbfe1, 0x49dbd5c34981d43d, 0x48ef6ea848ca840a, 0x48b78573488b3f6c, 0x486f3a50481aba73, 0x47dfb7724782f771, 0x46bff7ed46943583, 0x4658406146416351], fw [0x6b383cd36afd7fdf, 0x6af373ac6aa38b8e, 0x6a434b6269f05cce, 0x69ec13e469b720cb, 0x698e08696941579a, 0x6903f5b367977e7c, 0x67919873672dcdd0, 0x671f812566d8307d, 0x66a8bc8e65d8857a, 0x64ec6cb564c1119f, 0x649fc3e0649c65c8, 0x6451a216643636a9, 0x6411ef7262702e25, 0x625b1e8b62402c9c, 0x61de1fb461939b9e, 0x611f6c2b60c5ec35, 0x6083b0d9605c56dc, 0x60586d5c6031f8b6, 0x602c901a6003342f, 0x5f82aca75f70611a, 0x5f36cfcd5f1a2c05, 0x5f072b1d5ec0f3ee, 0x5dcbf7035dc2fe28, 0x5d8ea2bd5c93ecf9, 0x5c6b16015c68159c, 0x5c2711265b7953ae, 0x5b7886915b5be7a0, 0x5b0e7ad95ac27d6e, 0x5aaddb5359d9ec4d, 0x59d544a659b0d970, 0x59a47991596cfce8, 0x592bac1c591a0e54], fw [0x7ac2625e7a9df169, 0x7a0e345b7a08705a, 0x79ff5ce879f74083, 0x79f1606b79ee7358, 0x79283634791853cf, 0x78ce054378c162ff, 0x7763c196770aeb13, 0x76f52a437678b9c9, 0x76236af575e6f51f, 0x75ab0a607568cf04, 0x7540289b753bc64e, 0x7539bc24751716e1, 0x74f0c48b74ee3acb, 0x74d49c90748955c0, 0x7418bf1d740ccc03, 0x73f65d7d7366a06f, 0x7349cc7f72e214f3, 0x72955c79724fa342, 0x7219cf1372112234, 0x71ff44f171c227dc, 0x719e832771889f7d, 0x713aa1fd70d6e445, 0x70d1d42f70b66cf1, 0x7059a53270409369, 0x700424c66ff07a7f, 0x6f92f97e6f8341d3, 0x6f7394416f71f6cc, 0x6f400aea6ee04eb9, 0x6e5d5ad06e1abbb4, 0x6d3a77eb6d022344, 0x6ce72c986c4ed50b, 0x6bf86aaa6bb53031], fw [0x8bd30f228ab34f59, 0x8a17dd0a8a0bf256, 0x896b2f2d892932a6, 0x88f1ea2e88df3048, 0x88b0e5b8882eeaaa, 0x87e5bc3287c7331e, 0x87bf53b287882165, 0x87578ba58713b6af, 0x86f7d0c586c0efdd, 0x86bd439986a74607, 0x862a215c85e0956b, 0x8559c611853ec35d, 0x83da831083645e6a, 0x835ca25c834b0494, 0x833bb5d683302c2a, 0x8288051082558d70, 0x82204d8481d5958e, 0x81a822a98100606d, 0x80da734080c2e860, 0x80be239880b00446, 0x80ae62c480a93a3f, 0x80a6f0d480a0876a, 0x807f718b80420102, 0x80195bf17ff93c61, 0x7fd1b2cd7f97ddc3, 0x7f5a56ea7f5262dd, 0x7f389ccc7f05a88f, 0x7eb232257ea2587a, 0x7e3e1ec17de9fda2, 0x7db27eff7d7cd16b, 0x7c11f8a17be5bba0, 0x7b8ddab97b418ae3], fw [0x99e68d9399c2d4f2, 0x9997e6ea9971012a, 0x996d9a3d9938813b, 0x990829dc98eb55ec, 0x98bfa13b98ae01a6, 0x984e71f898464a1a, 0x9841c087983022bf, 0x9820d401980e257d, 0x9803175d97bb5880, 0x97b2450e97a0808a, 0x9780e7e697704a26, 0x97265d0396ad4aa2, 0x961e79df9615ee7e, 0x95f69b8795bdda59, 0x95848b0a9529a97d, 0x94bdd339947cfbee, 0x944f41fc944d9662, 0x9421530e935e538a, 0x9336c62992f69bfe, 0x92cf1bcd92a04424, 0x929adaed92893d25, 0x926021fe9213cbfc, 0x91d6aee791a945a3, 0x915ae34591281691, 0x9119889590fcb4a5, 0x90f8065d90bec5e3, 0x90be58e9906e2c3d, 0x8fe882378f86c434, 0x8f348cf98f2543fc, 0x8f1271b68e821591, 0x8dd5e8c18cb7045e, 0x8c37a9838c0cf1b5], fw [0xaa332a1daa06a5fd, 0xa9fb62aaa9d978fb, 0xa905e7d7a8c0d783, 0xa8af39bba89bcd33, 0xa86a6261a866377f, 0xa8649665a8267c3b, 0xa81ef843a762c77b, 0xa70274ffa6d68687, 0xa6c52f37a6bccbb9, 0xa69e82d4a692186e, 0xa65fb4efa5bae55e, 0xa59b5654a5534a68, 0xa5453bc8a4ae2e48, 0xa453bb92a419ab24, 0xa3bc290ea3b0dc40, 0xa3968a52a38bcef3, 0xa3712967a35f8b9f, 0xa334d6e8a299b26a, 0xa2121782a1ac2234, 0xa1762dc8a1174690, 0xa0bdc14aa09d03a9, 0xa074384ca06fd353, 0xa02c5cf99fe6295c, 0x9fa0e6559f7fdaf9, 0x9f1f310b9ef605e4, 0x9ee252679ee13ee1, 0x9dcc44179d98647b, 0x9d5f8b859d0a1d59, 0x9cc60dcb9cac7480, 0x9c94e7439c651a4b, 0x9bef77c59a5d86df, 0x9a23e18899f1ffc5], fw [0xbdb1eb23bdad738d, 0xbd80eb5ebc257a5b, 0xbbdd6673bbc4602b, 0xbbc0034cbbadf53d, 0xbb864321bb6b2c2e, 0xbb388d57baf2761e, 0xba6a659db9a709cc, 0xb99bf05bb944de8e, 0xb8fbed90b854b2a6, 0xb819f513b8075b10, 0xb7dde888b7da05c4, 0xb75e3b57b74e2b7a, 0xb731578ab72a8086, 0xb6015a1eb5cd0c7d, 0xb59c6863b50890ea, 0xb4d934a1b490f96b, 0xb4239efeb4044f36, 0xb3d16205b397c267, 0xb3608c50b325260a, 0xb315607cb28e5a1c, 0xb0ca6a50b0ab38c6, 0xb05e4211b054d8c6, 0xb02ce1beb02090ef, 0xafd37aedaece1027, 0xaead99beaea7f31d, 0xae822e1eae80b9b5, 0xae5d699cad89715a, 0xacfb50bcac94afb6, 0xac4aa103ac34fdb7, 0xabe6c630abe42b7c, 0xab2c2d0caae088aa, 0xaaa2f884aa3e1e3e], fw [0xd1583907d0906233, 0xcfd9b684cf6adb24, 0xcf6042e4cf1c9405, 0xcefed34cce9ada64, 0xce46148fce00025a, 0xcddf1ad3cdc99146, 0xcdc805a8cd65ec1c, 0xccf023b4ccc6bb53, 0xcb7fda76cb78179a, 0xcb40b417caf70f44, 0xca22390dca1b2d08, 0xc999ae56c9581240, 0xc93813bfc9145411, 0xc8b4d8afc8b0543e, 0xc74be975c6d8b158, 0xc6be5830c6b117bb, 0xc668b917c650ceea, 0xc5d96461c56fe9f5, 0xc53d685dc4d8468a, 0xc49e2c67c4836632, 0xc45c398cc400e6fc, 0xc36e520cc3526a66, 0xc2cd0e47c299bd30, 0xc2604e3ac16c48c0, 0xc1497278c04820db, 0xc03fc645c0114b37, 0xbfc2f12fbfc09abb, 0xbfa3817cbf33b816, 0xbf11b37ebeebc428, 0xbedb9adcbec0e249, 0xbe8b58b5be1396c3, 0xbdeffb65bde6e7f3], fw [0xe3d8000ce3bb2c1c, 0xe37cd060e377cbea, 0xe33fd758e316204a, 0xe2e52085e292c0c7, 0xe28b2eb0e27a3222, 0xe270824ae1c703c8, 0xe0120a0ddfd521c6, 0xdf757bd5df6a93d2, 0xdf42c923df075738, 0xdef021e7de9d76fd, 0xde28b746ddc6722e, 0xddb92bbbddb04551, 0xdda53876dd72ae95, 0xdd3e3aebdcca69cd, 0xdbeb268fdbcb6df5, 0xdbc8ee5edbbf3a6c, 0xdac99e73dabe1307, 0xda9f9b80da3282d8, 0xda0604ead9ff6806, 0xd9f2516dd9d86281, 0xd9bd64b5d984c7ea, 0xd96a7621d960719e, 0xd885fac9d7ffccf3, 0xd71197cfd6e886a6, 0xd6aed5b6d655c49b, 0xd622d5e1d4f68c99, 0xd4a5b8e6d4167f1b, 0xd3f908d6d3d70039, 0xd30233fbd2bb8dee, 0xd297094ed269a09c, 0xd243e191d20b2852, 0xd1884f9dd15b6424], fw [0xf3643781f3346c95, 0xf316389df2f964ad, 0xf2d014f9f257cf96, 0xf223b227f1c96741, 0xf1a32535f1904354, 0xf1223bfcf11a789f, 0xf0e40f9df0dca9e8, 0xf0dc4cc1f08abb8e, 0xf0548c93f03ab13e, 0xefce513bef866e34, 0xef2391c2ef13d92a, 0xef0b212deeefc7cd, 0xeeca63a4ee9d5061, 0xee517240ee148965, 0xed6b18f4ed66efd7, 0xecf2e381ecefc99e, 0xecc8018eec923dec, 0xec5fe19dec0e0746, 0xebbb37ccebb50411, 0xeb946181eb7eb11e, 0xeb6ecce2ead3e8d2, 0xea8cb411ea79cff7, 0xea70bc85ea3c7bb1, 0xea36c018e9b7f223, 0xe83bc4ade77e155d, 0xe77c4ab0e764bd73, 0xe742edbee70db973, 0xe69883b3e61227be, 0xe58d8948e5272656, 0xe524cfe2e4eccd95, 0xe4714056e467bd1a, 0xe4237f84e3e31abd], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe84590ffc8f41f, 0xff5eee22ff56ceb2, 0xff55dab0ff0bff8e, 0xfef3752efe61ca53, 0xfe089c35fd1d7bf8, 0xfce3789bfcdef0d8, 0xfcb3213cfc6168db, 0xfbc45f4efb24aef6, 0xfab9128ffa932295, 0xf9eb99e2f9b80888, 0xf9aef516f97e150d, 0xf97bd684f9508fe5, 0xf94cdb45f8bd1e37, 0xf8a04a47f8788476, 0xf859478af840f543, 0xf806495df7c9cfe8, 0xf7704cdbf74f3d16, 0xf74bea03f71d5e47, 0xf6fc207ff6f9c274, 0xf6ba8341f63be123, 0xf6375cecf503004d, 0xf4c47ff5f3d5be07, 0xf3a5f5abf3a0918d]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfef3752efb24aef6, 0xf9508fe5f3d5be07, 0xf08abb8eef2391c2, 0xea79cff7ea70bc85, 0xe77c4ab0e467bd1a, 0xe3d8000ce3bb2c1c, 0xe28b2eb0ce00025a, 0xcb7fda76ca22390d, 0xc4d8468abfc09abb, 0xbdb1eb23ab2c2d0c, 0xaa06a5fda89bcd33, 0x9f1f310b853ec35d, 0x835ca25c834b0494, 0x740ccc037349cc7f, 0x72e214f371c227dc, 0x7059a53266a8bc8e, 0x61939b9e60c5ec35, 0x5aaddb53555e2d37, 0x4fdbf3744c3a4e00, 0x4a2ec45749dbd5c3, 0x4782f77146943583, 0x4487debd41c998a9, 0x3549a62c2c96d9fd, 0x296d4d322502590d, 0x1c5825d21407e9f4, 0x8bfd19a068fd981]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 3
  | 6 => 18
  | 7 => 15
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x278becaa
  | 4 => 0x1b397d49
  | 5 => fw [0xa3d46e3e, 0x5df0d6bd0016fb04]
  | 6 => fw [0xf7484a93ead3e8d2, 0xda9f9b80cbf6c31e, 0xbedb9adcaebe138a, 0x9f6ca581912b96e2, 0x8295bf4b74ebf854, 0x69a0747b58c0505b, 0x4996c09f37b53947, 0x28e844a41b6c90a5, 0xd789e050003d0ac]
  | 7 => fw [0xf3a0918d, 0xe3e31abdd15b6424, 0xbde6e7f3aa3e1e3e, 0x99f1ffc58c0cf1b5, 0x7b418ae36bb53031, 0x591a0e5446416351, 0x32804be61f07fc3e, 0xfd4f1b1000384cb]
  | 8 => 0x68fd981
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
def PTl3 : List ℕ := [0x163300016320]
set_option maxRecDepth 1000000 in
def PTl4 : List ℕ := [fw [0x28330008533000, 0xa9210002f3400032, 0x3140026340001710, 0x14320001f3400, 0x176300007330008, 0x621000a123100003, 0x40008824100ae340, 0x7b33000a832400, 0x93330009d3400033, 0x3400098330003f32, 0x8534000643300, 0xaf330005f340006, 0x8334005e340005d3, 0x1400503400071330]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x1a8251032b31503, 0x95350032331502f6, 0x350030133501f310, 0x2cb35002ca3400, 0x3c4351026210002e, 0xa32503e862003a83, 0x2003da2150112220, 0x408215044430402, 0xc63250290350028d, 0x3500285340033233, 0x26263000d52300, 0x3c5225026b350027, 0x1325023c35003a52, 0x2500a321001d0100, 0x392215025232501, 0xc6330009223001c6, 0x34001fe350022233, 0x5005833101ec3400, 0x19f34001dd34001d, 0x630020e31502e93, 0x4102073250096310, 0x1d2340006d32001, 0xb633001bd33001b3, 0x341003821001e732, 0x500da201038f2310, 0x1c331501bf32501b, 0xb315023331001a43, 0x15045122002e7215], fw [0x632502cd34003, 0xe22103e861002e0, 0x25102bb230044f33, 0x5041334004483250, 0x1503040276210011, 0x3215043231502931, 0x16e2310444303, 0x1ecb40002235002, 0x68340015a340028c, 0x25103fd33503cd34, 0x44f20401432150, 0x3ee32503ec315021, 0xc61003dd31503da3, 0x2504232150210220, 0xbc22500b921503, 0xa8340039932003c6, 0x315038934003c232, 0x503ba31503863400, 0x21c10003a831503a, 0x1315039e325039d3, 0x2501c82200075215, 0x1ac331046235103, 0x4b34000b82010340, 0x340033034003d034, 0x36a315010a2020, 0x35131501a7100031, 0xd340030c34000c03, 0x30040a3410339315], fw [0x18931501533, 0x4001f2350017a315, 0x29362002bf22502, 0x4d34101293210167, 0x3150166315014d32, 0x50189224013a3150, 0x15030302a5330012, 0x7315029b30103e81, 0x26261001ec740, 0x18a330035d23002, 0x532250293640010b, 0x325026b34001bd32, 0x34d24101373400, 0x1a0340027d21501e, 0xc10002dd230005a2, 0x1000a832500a2325, 0x21c620008d31500, 0x6c315043e34000d3, 0x340005d32501d062, 0x1a762001a76400, 0x34325037c231044, 0x9350000a31500093, 0x15039533003e4340]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x13c104028433003, 0x90b4500551000361, 0x303028eb3001bfa2, 0x5017a33601a51050, 0x3567420295351038, 0x740012f10303863, 0x60012d1040236351, 0x2c225001a920600, 0xca10001463060380, 0xb15010b2050344a1, 0x2019b10500812500, 0x147104025320301a, 0xe205009430301c6a, 0x41023736002ab340, 0x378b35020b22101, 0x6b326013e1040085, 0x250018b105004222, 0x1010a75002ac2130, 0x26e10001bfa05002, 0xc36002b130301663, 0x1601653260164316, 0x15c26002c334001, 0x62316007e3600060, 0x340014134002f433, 0x12f104000f1000, 0x2235100a1306020, 0x8330019510201523, 0x601791050197340], fw [0xac30300af36001, 0x6a104007c36002d6, 0x306018933001b332, 0x600c534001a82600, 0x26c340012da0400b, 0xc210020835003652, 0x21013b205020c203, 0xb5250017910400, 0x7c261007835001a6, 0x316031335001a331, 0x602ef70202083400, 0x2966200118221010, 0xd340019736000e63, 0x603aab350073260, 0x2e931300e936002, 0x5b35100b636102f7, 0x221020610000bb20, 0x302f434001933160, 0x306206013f23001f, 0x8350018c31601bf1, 0x501e326001bc105, 0x2e33003a830101, 0x8732601471030337, 0xb30036a751024935, 0x1039ab3502172500, 0x1f83400158360018, 0xc33002a1250013e1, 0x30352a020056260], fw [0x2674201b830602, 0xa930601752050085, 0x2210192350016aa0, 0x4024d10000f63610, 0x1bc10400e4306024, 0x361007a62001951, 0x402312600206105, 0x24035101e232603, 0xaa103018b104003f, 0xb35031e703004223, 0x316b3001403400, 0x214225015f250004, 0xf36001dd33600a43, 0x5100c43500317650, 0x22f20601e320401, 0xa510400a0306033b, 0x331018a36001cc32, 0x601cb316028c3400, 0xbf221028326002f, 0xd22100f77150034b, 0x4501791030378b20, 0x30020602ff22101, 0xa63300195105016b, 0x3500223350010b20, 0x602002050026b150, 0x2c510001c0326007, 0xa1000301303021b3, 0x4002d23300109330], fw [0x2d4360023120401, 0x86205022f2030321, 0x3500292260025010, 0x5000936003597040, 0xca0000020b3002c, 0xc260005574301bb3, 0x50028c3500357650, 0x2fa206034234000, 0xda260034721301d2, 0x312037b206008120, 0x4004a30301693500, 0x3aab0102c5740007, 0x323001bf104023b1, 0x5033c25002b3260, 0x26c360025010200, 0xfe1000235105036f, 0x221023f100002610, 0x1022e105036a1000, 0xeb2210063b45013, 0xb206036821201c6b, 0x40012d100026c350, 0x235640025c34003, 0x633500059203029b, 0x10000dd360020136, 0x24936000ff3610, 0x1a5103025f202005, 0x5b1500db22100562, 0x400321340000f620], fw [0x10f10002ca34003, 0x66350015f26000c3, 0xb1500f710003ab65, 0x26b316002f2310, 0x13d22100c0240023, 0xb10400f522103703, 0x6023510402fe260, 0x129206028230302, 0xab36000cab20004e, 0x35002ec30401ff36, 0x25b326010d3500, 0x25931601c930302a, 0xb350026c33003813, 0x400219b400252336, 0x22a34000aeb3500, 0xb520401ff3500126, 0x3600296103002c34, 0x24a31603763410, 0x1ff3210317630017, 0x520601bfa0400a2b, 0x350386340032d100, 0x26e105011d36001, 0x6a10000dd34000b9, 0x204007175401d535, 0x2b350035a1000, 0x1893400293340030, 0x9203033330102e23, 0x3101ac2500005203], fw [0x19f20202d110502, 0xda64000f7b1500b0, 0x26002d1100014210, 0x83100023b1000, 0x2f935002c3360015, 0x121600fa10000ca7, 0x4202f035003ac306, 0x250104017071500, 0x7c34002c1105005c, 0x221017c30600c374, 0x2029536101413500, 0x14035002f0340022, 0xd360022620300242, 0x5001bf100013f260, 0x9736001be30103, 0x4720402ce350032d, 0x7400357620021720, 0x3002c35000da2400, 0x23b10201a4340028, 0x9316038520600b27, 0x420097340036aa52, 0x235103020520602, 0x5b350031f351014d, 0x20402a510501a435, 0x376351000f6500, 0x20520502e5b0101a, 0xc221037b22100cab, 0x150026702029b105], fw [0x316103017b10000, 0x4420601893500164, 0x3300332350029b10, 0x4019c340026b3600, 0xf630030a64000c, 0xc35002c572000483, 0x60076303007a650, 0x29610402ab33000, 0x4432602f4360013e, 0x73000fa741012420, 0x5007c35002d13150, 0x3ab63000fd30302b, 0x2340005722100333, 0x40025010002b3204, 0x99231020520302, 0x8f3310325203024a, 0x203024431302be36, 0x102c331601af2600, 0x4734002e5105010, 0xeb25031530102961, 0x5018061001ac260, 0x2c312007e33002, 0x6e1020292203038d, 0x63001dc221012220, 0x402b231602da1050, 0xca10102ae316017, 0x625000fab2502a93, 0x1602dc304002e340], fw [0x1e4221007421601, 0x27350020836001c0, 0x2160201340030236, 0x34e35002b73500, 0xc7221021530402d, 0xa104017b22003906, 0x25034236002a9350, 0x31d105025133002, 0x3d3010063215013d, 0x20301ae221004e34, 0x31610502d11040, 0x2f63160009350034, 0x235002f431600b27, 0x120336361025d204, 0x4e360002236103, 0x44a0502073120107, 0x2040373601013eb2, 0x5033635101c82210, 0x1f8360013cb3502d, 0x5203008234000512, 0x1602eb31602c5340, 0x39633002c110400, 0x5b306012fb250071, 0x1000180100030a10, 0x5012db3503213300, 0x380625010e74100f, 0xa10202c3350026ea, 0x200ae71002d1b31], fw [0xc535000c834003, 0x9635000a82160098, 0x221023e100030a10, 0x4035610503541050, 0x3813600352105039, 0xd34000f4221003b3, 0x400390b030396340, 0x325316038135003, 0x2136002cd330034f, 0x105020135000dc26, 0x23620301e82600, 0x2e51040352640008, 0x2330024220303512, 0x50170b35013ca12, 0x1e22160352a1503, 0x4410503163150315, 0x3260314316012f10, 0x2014774203353010, 0x2cd350023e740035, 0x6102019510000823, 0x5002da103016ab35, 0x3a220102f435001, 0xf7204021c2230337, 0x105031032602c035, 0x22f20502d11030, 0x2f0330024535002c, 0x3321020c250012f7, 0x41006a20302d7221], fw [0x2ae306002335002, 0x31261007e34002ce, 0x360024c20600a436, 0x1039a105031d1020, 0x364336028e74000f, 0x322101bcb3503aa1, 0x403161040390105, 0x37306002334000, 0xfe62000ee23103aa, 0x6240356100010ea0, 0x3022026003203600, 0xf23040081206035, 0x1336001e340032d3, 0x400067340015f204, 0x16a103038010501, 0xb120501a5b2501a8, 0x221030a103037810, 0x5031d10403852050, 0xb9205021f330019, 0xbb3500df30401b32, 0x1300242030179a02, 0x170100021e22100, 0xd234002c22060225, 0x232018bb1502ad20, 0x4007836000093400, 0x2d0221039c350039, 0xd35001c122001732, 0x2101de1000097350], fw [0x63b03013c10000, 0x6735001ac20402d1, 0x7150026105016022, 0x100d320301232210, 0x2010500f925003a, 0xa100034f10300ae7, 0x40036e3500186206, 0x33b340036a10501, 0x325000b520601a5, 0x1020344104028322, 0x1025920601e82300, 0x11434002b0221035, 0x96010020a15038c3, 0x16038a3260266100, 0x26102033b36003, 0x5610403541040110, 0x2210352104003b35, 0x2e360028e1000, 0x3aa1050013205034, 0xf1040380315008e3, 0x51002e35000df226, 0x376361028b23000, 0x34a15000f61000b9, 0x20603ac340028c36, 0x10f65003753260, 0x15232000d9206022, 0x23003aa72302372, 0x61019575201c6720], fw [0x10f620006310500, 0x37316018f2210386, 0x35002372310235b2, 0x50268230022eb350, 0x63615007d361019, 0xc3600055105033b3, 0x500071104038f331, 0x33c20600d235100, 0x2232602b3221017e, 0x2310380103014b34, 0x6a2050344a040, 0x122205007e350039, 0xa104008520301143, 0x50039b3500142620, 0xe1350004110502, 0x19720003f1050202, 0x3600051215014970, 0x3035335001923060, 0x36a1020055103020, 0x6b3501a436002812, 0x60017ba2002de710, 0x531600c020301, 0x4265000673600063, 0xa15010c20602f934, 0x35f2500041a150, 0x380104003410503a, 0x8326035610302123, 0x100523500352103], fw [0x1d4231013a36100, 0x2610300b21020041, 0x1040296100028920, 0x301d6304019ba100, 0x26eb450124206037, 0x4205006a31602ed2, 0x2100623260268250, 0x266b31023b74102, 0x7c36001c6b5101a5, 0x7020103351005d32, 0x6018d65001583500, 0xb6351017f100038, 0xda02031420303271, 0xf02600316715, 0x26104014b35001, 0x52216017320600b6, 0x3410047360017222, 0x103aa10202453030, 0x250b350180620010, 0xb204039935001222, 0x60004340022f204, 0x36b30302ed23003, 0x6022100a2a05038a, 0x301024d730000435, 0x2f036002ad2210, 0x390100010d360003, 0xd326003223000db2, 0x600316624008e350], fw [0xd920500f635100, 0xca10503aa70402a5, 0xb2500a4326006036, 0x1d870300a13160, 0x4035001a5100020, 0xd20600c310500e93, 0x5002c3331019f250, 0x71105029bb3501, 0x2922100837050266, 0x650007833002ee20, 0x6006d35001523500, 0x2f620602a635000e, 0xb260006a204026b3, 0x31018b100022eb40, 0x25010300ca10200, 0x3336000b210501eb, 0x22101c6100013b20, 0x401ee30100c31020, 0x1e320500ae10501b, 0x4703008236000003, 0x5000fa712001a203, 0x1b6250005510401, 0x7b62003583060175, 0x226034c3500206b0, 0x20140360007b3160, 0x19c35002fe22100b, 0x2a05028123000a21, 0x50078316016f206], fw [0x34a330030a70201, 0x8620402dab2500f7, 0x10502eb203010332, 0x10219100039b3310, 0x54304031710002f, 0x4331011e35001e12, 0x50023120500aeb05, 0x2d1b1500c931601, 0x89360016b3060231, 0x2210325206015e26, 0x3aa61301d13160, 0x2df350017520400f, 0xa101018d620003e3, 0x3012f712031d100, 0x1e7303002234100, 0xf710302c1b250137, 0x250036526001b822, 0x600b932601093500, 0x7421001dea51009, 0xd340000436000631, 0x29675300ea206, 0x380715007110201, 0x8063000b3316006a, 0x2060071650017b64, 0x1caa5102e23040, 0x1ae2060205204014, 0xb35100aa316023fb, 0x4001973500127340], fw [0x1ca10000ca10302, 0x5230401471020357, 0x1000134260013632, 0x1030ab2501583400, 0x240341024e70202d, 0xaa01007834002373, 0x300943500127360, 0x32533100f7a0201, 0x81000316100010a, 0xb020364226023561, 0xf7315019f3510, 0x11f206020020602b, 0xb24000bf36003453, 0x3000b210302a5b30, 0xca10401b122101, 0x6a71301252210350, 0x261012222501cb22, 0x100ae10400003030, 0x1b120601cd33000c, 0x3104006035000e13, 0x6010e1050170625, 0xc536001a574001, 0x2da05013334002c5, 0xb4000a2104039636, 0x2e5b3503462210, 0x380100025730400d, 0x236000b210403103, 0x5000fa1050114330], fw [0x10e104010863001, 0xb620300fd3600285, 0x304012b326038d10, 0x18434002823040, 0x34f73001e1351034, 0x9221036d330010d3, 0x3001c826001d6331, 0x124326024b31601, 0x6a715023bb05003b, 0x3600178330012231, 0x6007332101e73600, 0xfa1040034a10011, 0xf326015922101471, 0x500e9340010ab01, 0x166306015920603, 0x1db35027f2210152, 0x21502b7306011436, 0x13e10503973010, 0x1360013c105031, 0x6b15016aa0502362, 0x5001fa2030223330, 0x18a350002336001, 0xff34003aa7250371, 0x2060249340001c21, 0x300a2a04012f1050, 0x147a05012d105022, 0x622100eb203010d3, 0x16018a3400342330], fw [0x18620300a21, 0x2cf3100356b15, 0x354b2501e525003, 0x4c3030151326010e, 0x103006f260018b10, 0x2036c20300bb2210, 0x32db40028c330019, 0x733002d3301014b3, 0x6003ab10001a7350, 0x113312034fb2501, 0x7010501483160144, 0x3260179a05016a10, 0x501f8330026a3160, 0x141316031d741014, 0x316012fb0103203, 0x30344b3500fa103, 0x31672300c310001, 0x3a3260139316030a, 0x102028d304025722, 0x600f710403313600, 0x16f205030a601023, 0xba4202ce3400337b, 0x25023eb30028e651]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0x27b30001462100, 0x13105001ba21001c, 0xa41001aa41003071, 0x60011e35000eb400, 0x2df01000ba01001, 0x1040010e25001a7, 0x1600191060031b50, 0x37160026a3100, 0x18106001ca400001, 0xe020029103001140, 0x200171060013b410, 0x71000030b36002, 0x3f020009e15000c7, 0x300000b410011104, 0x1d6060010e4500, 0x1260400186500007, 0x5050018b50000e76, 0x2fb16000f1020, 0x5606002a752002, 0xeb46002972400287, 0x5000191030013a50, 0x13316000950400, 0x1860400234000023, 0x503001c621002060, 0x5000e10200266060, 0x18716001a723000, 0xea60002fb06002e7, 0x60001e310026603], fw [0x27f350011e2500, 0x2a750000de30002e, 0x7040001b15002740, 0x5000b6120025e020, 0x7e43002cb30001, 0x41050000b310010f, 0x2500063600001400, 0xb706000140400, 0x10e05002bb500029, 0xb40000c100001b10, 0x6001a1060010e150, 0xeb300011504000, 0xb7010010a0400246, 0x300086210029603, 0x1da40003070600, 0x13104002df450026, 0xa510009505001b72, 0x300257020001f430, 0x23f25000c340001, 0x1e420030b500007e, 0x2000141020033b36, 0x602002e60600, 0x1b104001a102001f, 0xa210011e03000676, 0x24a21001b6240, 0xb604001ba50002, 0xf7240002a500032b, 0x3100111030011e15], fw [0x201000020a6000, 0x3b46001b1050025, 0xf01001a1050013b5, 0x1e400004b600, 0x317300009f30001, 0xd1030001f0100011, 0x1002de01002cb50, 0x7e31001010000, 0x115050009e430023, 0xe050003704000eb6, 0x14a05002ab300, 0x7f400019104000, 0xc7400002b3600017, 0x4200186030008604, 0x18104002d40000, 0x23e01002df350011, 0xe050010505000c71, 0x60025f0400026060, 0x2d4050004b50001, 0x1e020016a600007e, 0x150033103001f603, 0x1f31001aa2100, 0x30b300020a210004, 0xb4000191050030b4, 0x181050011f150, 0x2a7600023f03001, 0x710500202600001e, 0x32001ab400033754], fw [0x31750002f30600, 0x6040001f250010, 0xe350007b200023f0, 0x10001405000c3500, 0x317400001f40001, 0x21000007f430011e, 0x430006b160000b51, 0x22b500029b5000, 0x1da21001f1060023, 0xf05001fb50002aa5, 0x1e1060005b360, 0x30a500013716000, 0x1e0100056040026b, 0x10014100001a703, 0x14625000f72400, 0x9e32001b7060023, 0xf35002df250001f4, 0x2001ca210033a500, 0x18b410002103001, 0xbb51001ab51001f6, 0x21001b102001a104, 0x1e103001770400, 0xb601000b603001d, 0x10600070000001f2, 0x10009e250001f450, 0x2752000ea50001, 0xda30002a34000006, 0x6002fb400027f25], fw [0x1f15001820200, 0x27f4500236400009, 0xf40000c750000270, 0x3001f105000bb410, 0xbb310008b46000, 0x6b600000a61001e1, 0x500094040017702, 0x91000027e1000, 0x77420022b30000c, 0xb50001d104002df4, 0x2110600296060, 0x26a410025f03002, 0x6b500009f430010f, 0x300007030007f31, 0x267030023e4500, 0x32a4000051030003, 0xb03001b650002340, 0x30009f0200067540, 0x33b60001d105000, 0x7e32001ca500026a, 0x5000266160008100, 0x7b15000170200, 0x7e010005724001a, 0xb50000d1000031a6, 0x1002234000221000, 0x2f6060016100000, 0x7500000150200074, 0x400015030024605], fw [0x31330000370600, 0x21105000b6020010, 0xb35000c753000910, 0x2002f6260023e400, 0x21000010f02000, 0xb7530025f050011f, 0x4300291000003303, 0x7f420033b5000, 0x3705000fb160027, 0xe200009741001b10, 0x2610600326030, 0x56030026602001, 0x362100147250007f, 0x21000eb460007f45, 0x13706001771600, 0x24106001d706000f, 0x606000de400010f0, 0x40006a50001f1020, 0x9f320026a06000, 0xcb16001e10400105, 0x261030026a01, 0xba50000bb2600, 0x1f02000ab360009, 0xe310001f03002310, 0x5000b70200071010, 0x14604002c750002, 0x410400136060009b, 0x25001b613001a613], fw [0x11742002a10600, 0x2910600231030023, 0xe15001da50002810, 0x60010e0300027060, 0x187030017602002, 0x710500241020023e, 0x350011f400013b16, 0x1f7060009f4100, 0x1cb61000df300026, 0xb410032a210011f0, 0x2000df20002de450, 0x1d621001a221000, 0x2603002462100074, 0x2a1020029104, 0x7502000750300, 0xb7120002a400023, 0x1040014a21001460, 0x30007f250011e320, 0x32621002a360001, 0xb7260009f12002de, 0x200074050011e40, 0x9f45000f75400, 0x263160024100002a, 0x3500033a300026a2, 0x1000bb500024a030, 0x2a100002eb03003, 0x616000b102000e7, 0x5100114040024316], fw [0x36060023f1500, 0x2fb5000301060008, 0x603002df020019b2, 0x60018616000b7030, 0x18b36000b704001, 0x7b360011e010033b, 0x4000166210000603, 0x26b31002f10600, 0x10400001cb410011, 0xf450032a50002e10, 0x60007f15001c1000, 0x235040007f30000, 0x7f20000f70600261, 0x400095010016603, 0x9503003135000, 0x137520009f150014, 0x7260025e04002ab5, 0x2d10500206030, 0x146050000a21002, 0xf70600056050016a, 0x50002f1040020604, 0x12606000940500, 0x1e0500241050029, 0x70300313400018a5, 0x10001f3500027500, 0x1c2600000a51000, 0x1f320001401002b1, 0x14b460026105], fw [0x20221001c23000, 0x2a1040019102000e, 0x3400005a21002910, 0x50028104000d5000, 0x115020001102001, 0x1503001bb36001ab, 0x36000df40002cb60, 0x31100002d10400, 0x27e150016604001f, 0x72600186020011f2, 0x50018a0200235050, 0x23f400020660001, 0x1405000362600331, 0x60027e450009f25, 0x27e30001a10000, 0x1975300187510001, 0xe450010504000d65, 0x23e03001ab410, 0x9400001fa50001, 0xe020010f15002a1, 0x50000b210001403, 0x29102002810500, 0x2f10000187040027, 0xf100010405000070, 0x50000a41001ca600, 0x8221000e100003, 0x310400041000027e, 0x5002aa600011f42], fw [0x2df050007f3200, 0x31b300025e01002d, 0x504001b103001a10, 0x300074010002b400, 0x27f15002de05001, 0x8b010030a2000297, 0x60005703002eb50, 0x24716000e35000, 0xfa500027e35001b, 0x603002f105000370, 0x30010f35002bb300, 0x2c350002e105000, 0xde50002bb40000f6, 0x300021020009500, 0x1b754001a75200, 0x247060005626000c, 0xb300031760000150, 0x100274000010e040, 0x13b400022b60000, 0x8a21000310000246, 0x25002de150002350, 0x7f01000110500, 0x122210017b50002f, 0x1020001f410013a2, 0x1000cb4000254000, 0x17616002de03002, 0xe102001860600007, 0x2000d400002a730], fw [0x7403000e75000, 0x1eb0600061040022, 0xb40002ab40002d50, 0x5000070400176030, 0x2fb300000a31000, 0x1e350009f3500296, 0x1300296250009f31, 0x51040023e0200, 0xdf50000eb500001, 0xe2100094020030a3, 0xba5100014020, 0x1a6060001104000, 0x5100002bb600033a, 0x6000187020023e25, 0x33102001db1600, 0x27505001a621002e, 0x3030033100002460, 0x600031060002b500, 0xc360000e740002, 0xdf150012a2100187, 0x6001aa400000b01, 0x1b606000d62000, 0xfa52002de35001a, 0x713002de40000572, 0x30016b51002ab600, 0x331050023e43000, 0xb6060007f35000ea, 0x5200267160002106], fw [0x23f430011f3500, 0x27f200011f32001d, 0x10000061000009e4, 0x5000b7160027f300, 0x7501001c660000, 0x9e0200177100000a, 0x100094030001e25, 0x7105002670200, 0x10f4500086050007, 0xf41001f751000310, 0x20025e0500021040, 0x6b500018250001, 0xe753000150400246, 0x40018a010005621, 0x9e05002620600, 0x307100012605000c, 0x7600007102001b62, 0x10026b210027f050, 0x1e41002e100001, 0xf60400061060001e, 0x4200097120027f40, 0x2105000ca6000, 0xc626001cb510026, 0x7060007e45000510, 0x6001d7530009e300, 0x1fb460014206000, 0xf621001a60300267, 0x40001103000b616], fw [0x7e40000740200, 0x30b200011f03000f, 0x60400114030026b1, 0x60006a6000071040, 0x2a740000e106000, 0x6102000c10600146, 0x260030606000f104, 0x32a600024b1600, 0x10a050005105001a, 0x7060010404000b10, 0x6000f10000313600, 0x321000009502000, 0xa1060004b30001f1, 0x18a410025e03, 0x6b40000910500, 0xe330002de250001, 0x5050018a50001262, 0x100061050023b250, 0x24203000c103000, 0x9f42001ca3000081, 0x6000b1030013603, 0x5102001260300, 0x234040020621001c, 0xa610009101001770, 0x3000fa2100227400, 0x147060021b36000, 0xba410027e250013a, 0x400017a510000706], fw [0x11400001760600, 0x1aa5100094010010, 0xf050031b40002e70, 0x3000910400087060, 0xe7300013102002, 0xc1000011105002cb, 0x400011f010007e41, 0x23f450014a0600, 0x1e430026b510007, 0xe42000e360000810, 0x20031b60001aa500, 0x1b6040001f05002, 0x6753000de200009f, 0x50026604002df03, 0x1b703000570600, 0x17610000bb01000c, 0xb600011a05001010, 0x50027e40000c3160, 0x2a3300000605000, 0x71030007e0500111, 0x20024724001c630, 0x23a01000ba3100, 0x7e3500176040033, 0xb300030a400025f0, 0x2000f106000fb500, 0x11f050011e45001, 0x835100306100007e, 0x210001e03001bb50], fw [0x234050009e42002d, 0xb25001b250002cb3, 0x1000c1040007e300, 0x9e410009e40000, 0xf105000bb5100141, 0x6000b104001ca51, 0x2d4040007f0500, 0x16a210020a610014, 0x6060009103001a61, 0x60008606000e1050, 0x7e25002ab16002, 0x9b360028b360001e, 0x150017a500014205, 0x1f606001310600, 0x27b2500131000006, 0xb30000c1050000b6, 0x10017b510009e350, 0x2aa400018b51001, 0x7706000b10500075, 0x40009e12000c330]]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0xe300000f, 0x50000e250000504, 0xe410000e4200, 0x1030000e050000, 0xe350000e210000e4, 0x40200001040, 0x5010000105000, 0xf4100001020000e, 0x4500004030000f35, 0xf32000040100, 0xf010000f150000, 0xf300000f20000040, 0x50200005030, 0xf250000405000, 0xf420000f210000f, 0x4500001010000742, 0xf310000e3200, 0xb150000e010000, 0x50000004040000b2, 0xf4300000000, 0xe310000f40000, 0xe150000e430000e, 0x2000001000000505]]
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
theorem h_3_0_2 : span (Z 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 2 0 = true := h_3_0_2
set_option maxRecDepth 1000000 in
theorem h_4_0_16 : span (Z 4) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_16_16 : span (Z 4) 16 16 = true := by decide +kernel
theorem j_4_0_32 : span (Z 4) 32 0 = true := @span_join (Z 4) 16 0 16 h_4_0_16 h_4_16_16
theorem z_4 : span (Z 4) 32 0 = true := j_4_0_32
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
theorem h_5_144_16 : span (Z 5) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_160_16 : span (Z 5) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_176_4 : span (Z 5) 4 176 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_32 : span (Z 5) 32 96 = true := @span_join (Z 5) 16 96 16 h_5_96_16 h_5_112_16
theorem j_5_128_32 : span (Z 5) 32 128 = true := @span_join (Z 5) 16 128 16 h_5_128_16 h_5_144_16
theorem j_5_160_20 : span (Z 5) 20 160 = true := @span_join (Z 5) 16 160 4 h_5_160_16 h_5_176_4
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_64 : span (Z 5) 64 64 = true := @span_join (Z 5) 32 64 32 j_5_64_32 j_5_96_32
theorem j_5_128_52 : span (Z 5) 52 128 = true := @span_join (Z 5) 32 128 20 j_5_128_32 j_5_160_20
theorem j_5_0_128 : span (Z 5) 128 0 = true := @span_join (Z 5) 64 0 64 j_5_0_64 j_5_64_64
theorem j_5_0_180 : span (Z 5) 180 0 = true := @span_join (Z 5) 128 0 52 j_5_0_128 j_5_128_52
theorem z_5 : span (Z 5) 180 0 = true := j_5_0_180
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
theorem h_6_960_16 : span (Z 6) 16 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_976_16 : span (Z 6) 16 976 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_992_16 : span (Z 6) 16 992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_16 : span (Z 6) 16 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1024_16 : span (Z 6) 16 1024 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1040_16 : span (Z 6) 16 1040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_16 : span (Z 6) 16 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1072_16 : span (Z 6) 16 1072 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1088_16 : span (Z 6) 16 1088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_16 : span (Z 6) 16 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1120_16 : span (Z 6) 16 1120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1136_4 : span (Z 6) 4 1136 = true := by decide +kernel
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
theorem j_6_960_32 : span (Z 6) 32 960 = true := @span_join (Z 6) 16 960 16 h_6_960_16 h_6_976_16
theorem j_6_992_32 : span (Z 6) 32 992 = true := @span_join (Z 6) 16 992 16 h_6_992_16 h_6_1008_16
theorem j_6_1024_32 : span (Z 6) 32 1024 = true := @span_join (Z 6) 16 1024 16 h_6_1024_16 h_6_1040_16
theorem j_6_1056_32 : span (Z 6) 32 1056 = true := @span_join (Z 6) 16 1056 16 h_6_1056_16 h_6_1072_16
theorem j_6_1088_32 : span (Z 6) 32 1088 = true := @span_join (Z 6) 16 1088 16 h_6_1088_16 h_6_1104_16
theorem j_6_1120_20 : span (Z 6) 20 1120 = true := @span_join (Z 6) 16 1120 4 h_6_1120_16 h_6_1136_4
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
theorem j_6_960_64 : span (Z 6) 64 960 = true := @span_join (Z 6) 32 960 32 j_6_960_32 j_6_992_32
theorem j_6_1024_64 : span (Z 6) 64 1024 = true := @span_join (Z 6) 32 1024 32 j_6_1024_32 j_6_1056_32
theorem j_6_1088_52 : span (Z 6) 52 1088 = true := @span_join (Z 6) 32 1088 20 j_6_1088_32 j_6_1120_20
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_128 : span (Z 6) 128 768 = true := @span_join (Z 6) 64 768 64 j_6_768_64 j_6_832_64
theorem j_6_896_128 : span (Z 6) 128 896 = true := @span_join (Z 6) 64 896 64 j_6_896_64 j_6_960_64
theorem j_6_1024_116 : span (Z 6) 116 1024 = true := @span_join (Z 6) 64 1024 52 j_6_1024_64 j_6_1088_52
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_768_256 : span (Z 6) 256 768 = true := @span_join (Z 6) 128 768 128 j_6_768_128 j_6_896_128
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_512 : span (Z 6) 512 512 = true := @span_join (Z 6) 256 512 256 j_6_512_256 j_6_768_256
theorem j_6_0_1024 : span (Z 6) 1024 0 = true := @span_join (Z 6) 512 0 512 j_6_0_512 j_6_512_512
theorem j_6_0_1140 : span (Z 6) 1140 0 = true := @span_join (Z 6) 1024 0 116 j_6_0_1024 j_6_1024_116
theorem z_6 : span (Z 6) 1140 0 = true := j_6_0_1140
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
theorem h_7_880_16 : span (Z 7) 16 880 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_896_16 : span (Z 7) 16 896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_16 : span (Z 7) 16 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_928_14 : span (Z 7) 14 928 = true := by decide +kernel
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
theorem j_7_864_32 : span (Z 7) 32 864 = true := @span_join (Z 7) 16 864 16 h_7_864_16 h_7_880_16
theorem j_7_896_32 : span (Z 7) 32 896 = true := @span_join (Z 7) 16 896 16 h_7_896_16 h_7_912_16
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
theorem j_7_832_64 : span (Z 7) 64 832 = true := @span_join (Z 7) 32 832 32 j_7_832_32 j_7_864_32
theorem j_7_896_46 : span (Z 7) 46 896 = true := @span_join (Z 7) 32 896 14 j_7_896_32 h_7_928_14
theorem j_7_0_128 : span (Z 7) 128 0 = true := @span_join (Z 7) 64 0 64 j_7_0_64 j_7_64_64
theorem j_7_128_128 : span (Z 7) 128 128 = true := @span_join (Z 7) 64 128 64 j_7_128_64 j_7_192_64
theorem j_7_256_128 : span (Z 7) 128 256 = true := @span_join (Z 7) 64 256 64 j_7_256_64 j_7_320_64
theorem j_7_384_128 : span (Z 7) 128 384 = true := @span_join (Z 7) 64 384 64 j_7_384_64 j_7_448_64
theorem j_7_512_128 : span (Z 7) 128 512 = true := @span_join (Z 7) 64 512 64 j_7_512_64 j_7_576_64
theorem j_7_640_128 : span (Z 7) 128 640 = true := @span_join (Z 7) 64 640 64 j_7_640_64 j_7_704_64
theorem j_7_768_128 : span (Z 7) 128 768 = true := @span_join (Z 7) 64 768 64 j_7_768_64 j_7_832_64
theorem j_7_0_256 : span (Z 7) 256 0 = true := @span_join (Z 7) 128 0 128 j_7_0_128 j_7_128_128
theorem j_7_256_256 : span (Z 7) 256 256 = true := @span_join (Z 7) 128 256 128 j_7_256_128 j_7_384_128
theorem j_7_512_256 : span (Z 7) 256 512 = true := @span_join (Z 7) 128 512 128 j_7_512_128 j_7_640_128
theorem j_7_768_174 : span (Z 7) 174 768 = true := @span_join (Z 7) 128 768 46 j_7_768_128 j_7_896_46
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_430 : span (Z 7) 430 512 = true := @span_join (Z 7) 256 512 174 j_7_512_256 j_7_768_174
theorem j_7_0_942 : span (Z 7) 942 0 = true := @span_join (Z 7) 512 0 430 j_7_0_512 j_7_512_430
theorem z_7 : span (Z 7) 942 0 = true := j_7_0_942
set_option maxRecDepth 1000000 in
theorem h_8_0_16 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_16_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_32_16 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_4 : span (Z 8) 4 48 = true := by decide +kernel
theorem j_8_0_32 : span (Z 8) 32 0 = true := @span_join (Z 8) 16 0 16 h_8_0_16 h_8_16_16
theorem j_8_32_20 : span (Z 8) 20 32 = true := @span_join (Z 8) 16 32 4 h_8_32_16 h_8_48_4
theorem j_8_0_52 : span (Z 8) 52 0 = true := @span_join (Z 8) 32 0 20 j_8_0_32 j_8_32_20
theorem z_8 : span (Z 8) 52 0 = true := j_8_0_52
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
  essential_drop ⟨6, by decide⟩ true fT f6
    (by decide +kernel)
    (rowVec 7 6) (rowVec 7 70) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 3) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97330__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_97330__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26104016752017320389148623790102391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26104016752017320389148623790102391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97330__k11.upper, PEqualNP.Outside.V_meta_97330__k11.lower⟩
