import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_94975__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x17f7f7f337f7f7f) 64) 0x557f7f7f7f7f7f7f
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
def f6 : BFn 6 := fun x => (107861538068463487 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [7, 15, 23, 25, 27, 29, 31, 39, 55, 57, 7, 15, 23, 39, 42, 43, 46, 47, 55, 58, 7, 15, 23, 39, 55, 60, 25, 27, 29, 42, 43, 46, 57, 58, 59, 60, 61, 62, 25, 27, 29, 57, 60, 61, 42, 43, 46, 58, 60, 62, 6, 14, 22, 24, 26, 28, 30, 38, 54, 56, 5, 13, 21, 37, 40, 41, 44, 45, 53, 56, 3, 11, 19, 35, 51, 56, 17, 19, 21, 34, 35, 38, 49, 50, 51, 52, 53, 54, 9, 11, 13, 41, 44, 45, 10, 11, 14, 26, 28, 30]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xaf5577da, 0xf0002bd55df6bfff], fw [0xbc29ba7c0, 0x75ef0a6e9fffdd7], fw [0xd34e2401c, 0xf79f4d3893f73de7], fw [0xfff0008af, 0x29ebfffffe2bca7a], fw [0xe00fc7d30, 0x4df38fff1f4c137c], fw [0x38ff8e3f, 0x8e03fe3fe38fe380]]
def NN : ℕ → ℕ
  | 3 => 4
  | 4 => 23
  | 5 => 282
  | 6 => 1173
  | 7 => 898
  | 8 => 51
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf357a7a2c838db56, 0x452d537f395f46c6]]
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff24663a, 0xdd6c1012c252f18d, 0xbe4f7ab2b9a6f19a, 0xabddfed4a5e1ad7e, 0x9c359fc1924bbc30, 0x8148304f7eb765ec, 0x7277333a71543eb6, 0x6e9fec9e59ab0ec9, 0x531b99424dd5a724, 0x4015006838f8c9ac, 0x30c9934a2abb8ab1, 0x1fed9f2c0222cc0f]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x3f234a6c3e090d92, 0x3da831c33c3eb4af, 0x3affd8bc3ac7b9f4, 0x39f84c0239b93c66, 0x37b62f9631fbfc2f, 0x316a4dac31416bc8, 0x30ee748230d3825a, 0x2ddb6ce62d782408, 0x29e23dcc29d1a268, 0x2971795429078b57, 0x2846dd522805272e, 0x2802347326660008, 0x264f7e3926199b29, 0x2528f20323a9ef14, 0x20e59aaf20697325, 0x1f8722121f5f350c, 0x1c683ffb1bc514af, 0x1bc0b7b71915ff76, 0x18740e8e180b6ee9, 0x1777a8f216fdc3cf, 0x16ceab3114b98e1e, 0x143ce61d140e18ca, 0x1293f258120f41d0, 0x1200baa711eabb2a, 0x10b7b449109ea221, 0xfe7ced30e9e7a3d, 0xe60ae2f0ca7ee99, 0xc414d330c290de3, 0xac958c50a914d49, 0x93a46be090acf07, 0x727ae7306ceecee, 0x2f1d61002df94ec], fw [0x76f37f5976085a4f, 0x750f078573a6c1b5, 0x72b0cb9671fc44a4, 0x6f74f50a6efdea41, 0x6ea30e376e6ce740, 0x6ae6b0586a7c1e6a, 0x6a3e80e069811e57, 0x68cbce5c684562d2, 0x66f5fcb666dfdd61, 0x669a3b6b6661db48, 0x660d7ee065d51194, 0x6487c9b66371e740, 0x6321d4bd62e207b6, 0x61ecbf466165eb02, 0x6105d2a860d38879, 0x5f65d9db5ed6b0a9, 0x5e8c41b75d57f9b7, 0x5d1cc3c05cf0bdc6, 0x5cbe30205c5e2c17, 0x5c55b6a85af55e43, 0x598eda3457d95f80, 0x577e83765682759b, 0x5664214e547f9def, 0x54101a8152e03082, 0x51aead2b51798980, 0x50c956bc4d3607d6, 0x4c3cbb154ac308bd, 0x4768b14e46e6f076, 0x4466ee0c445c6a11, 0x441cbb6c43f6553d, 0x43c22fae41e8d918, 0x40a40f684039672f], fw [0xabfa47c0ab4d5d71, 0xa950f118a92ee929, 0xa858a120a78217f2, 0xa69e749aa4b7684c, 0xa3059585a297afbe, 0xa0f16e57a0e6ee45, 0xa00211109e576594, 0x9d70dba49d313799, 0x9d1e135f9b7b7902, 0x9af043d6996da1c1, 0x9914473e97a38505, 0x979da238977ad934, 0x977a3e9f968eeec5, 0x9640a863960d9f6e, 0x9480088e93a9cb12, 0x9198d78f8e4e8caf, 0x8d828a548c8e3f76, 0x8c5f041c8c00e17d, 0x88fe1637883fdce3, 0x883e8bd286b7ccc8, 0x85ffaf0085fbd080, 0x85e492f0839dfd32, 0x836eb95f8368e75b, 0x835861cc82e41d2f, 0x82c3f827822d6750, 0x7f8bc7387edd6f72, 0x7ea91dca7e1ddf3b, 0x7d6b11067d558bca, 0x7bdd4c8c7b7a33ff, 0x7b4256197a9016cf, 0x78be1c9d7861d2a8, 0x783232e67808a581], fw [0xeba9f184e9650641, 0xe76fb1b8e6e00f20, 0xe66bc68ee345b2ac, 0xe276a686e22147b4, 0xe044f2dbe01228d8, 0xdf68b4fddeb906b7, 0xde63f48fddef221a, 0xdb130fd8da44cd56, 0xd9ca81afd9b1b8bf, 0xd993ead6d83123de, 0xd7ccb1f0d648ab8b, 0xd4f9e290d4b49e01, 0xd3d6ee0cd3d055bd, 0xd2ef3d42d2dc47ef, 0xd2d1a9bcd2a08b1b, 0xd0c7d330ceef0c66, 0xcee66bfcce65d991, 0xcd7f2472ccd7223e, 0xcaf304e8c98a2c70, 0xc6bf3e5ec6067e71, 0xc583ceb0c38d9c44, 0xc33c6a51c2aa22aa, 0xc18097ddc0fc66d8, 0xc0d39f5ac02f36d2, 0xbe786dbebd472ad7, 0xbd132b18bccde687, 0xbcb967a7bcb47821, 0xba81f5acba241d6b, 0xb9c571d7b9aba2e8, 0xb7e05f48b71b5526, 0xb59e4898b088acdc, 0xafeecf3dac45f64a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff51ac0bfe9c79c9, 0xfda7f96cfc36fc9d, 0xfb82a3d4fb45ed2e, 0xfa7b19affa1e174a, 0xf9ffaae3f8a3650d, 0xf89a6c3bf85481d5, 0xf8023782f5b08c55, 0xf5710216f5351765, 0xf47f297bf478eef4, 0xf4355a9cf31864e2, 0xf2e805bbf2dd6ed6, 0xf2ab4f02f009fbf7, 0xefd7e288ee98b8a9]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0xb6e889b0b40607a, 0xa681ec40a04c74d, 0x9b40a8a09a5b3bd, 0x973464409651040, 0x95f567e0942d621, 0x909684e08d9b60d, 0x8d3dd6208cacf50, 0x8b06b4d08adefd1, 0x8a4158a0880378a, 0x7918a6b078777a3, 0x75e3f090749d26b, 0x73d0ad606fd9088, 0x6d9f24906c09552, 0x6a7c34d0696a7bf, 0x66814a806438fb1, 0x63a45360633e1fe, 0x6194fde05fc6e87, 0x5ede6ea055e0682, 0x4fda29804df17d3, 0x4c1361104a5cf93, 0x4726630043625ad, 0x40294cc03d17b30, 0x3916753036863cb, 0x339995e032b2217, 0x30d352a02bbc16f, 0x284225b02533da3, 0x1cd755a01b8e3fa, 0x1af14b401a0f22b, 0x17b6b3400d039a5, 0xc836f60099e6d6, 0x6ec5cf005f811d, 0x2478db00134907], fw [0x17f3580317ecbe2c, 0x17dafe9817be7197, 0x1795bb7117802322, 0x177dde101759616e, 0x165b73bd162c6d95, 0x15bb254715916ce1, 0x1584f267156686c7, 0x1513f79e14ee62df, 0x14cb6c7314b98e1e, 0x149050d71478981e, 0x141e7d6913e0c703, 0x135d4bc8130b5c37, 0x12aad3b912624099, 0x12176eaa11faedd7, 0x10edd24c10db2d46, 0x108515fb107f4c8a, 0x103825071022d95c, 0x1012bf5f0fe7ced3, 0xfaf80030f86393e, 0xf8097180f7f4b80, 0xf6d77710f3f70ab, 0xf2e5ca40f1e86b6, 0xf14c9420efdbb7c, 0xef1e15f0ece77a9, 0xec8a5a50ec46ea7, 0xe9c2b3a0e23b671, 0xdb967020da40c3d, 0xcf6ceb50cef2058, 0xcd4974c0c5bfb42, 0xc50a9860c414d33, 0xc123f790bf98c2e, 0xbdbf6ee0bd290d4], fw [0x24f920d024d29928, 0x24cd600b24c1d933, 0x2467a22524381882, 0x2416db70240fb9e7, 0x240b8c10240421e5, 0x23db7f4823b8dd55, 0x2396ef6a23792eb0, 0x22da977e22c377a9, 0x21f8508121db18c3, 0x21c67ae221b13317, 0x213599b72100f50f, 0x20dac70820873505, 0x20341cf7202df7f2, 0x1fd4d3e31fc9da32, 0x1fb195e81f9e5cc3, 0x1f8f34e81f819b0b, 0x1f681cfc1f5d1b85, 0x1f45ce1d1f37277c, 0x1f2002371f1bd46d, 0x1f03efc51ec8a568, 0x1ebcc8361ea10fe4, 0x1e965cd91e672f58, 0x1e5a660a1e4f2de7, 0x1df0a4fb1de193eb, 0x1d28a08b1cfe6a6b, 0x1bc5efe91b32e21e, 0x1b23a4961b21d1b1, 0x1a6a57b71a299371, 0x1a24b8bc1a171edf, 0x19f5a01e19ae4af9, 0x199e0481199018fa, 0x1922daf817f3791f], fw [0x3213c837319a793c, 0x313d82323136b6d6, 0x3135172b312b8077, 0x30ff2bb430ea6a24, 0x30e7de3e308e86d0, 0x2ff295ce2fabb28d, 0x2f6335a02f59d199, 0x2f4caa062f3969c5, 0x2f3190cb2f01a019, 0x2ecec5412e156b30, 0x2d8da6af2d5aa15d, 0x2d592c0c2d192806, 0x2d10c7ed2ce80530, 0x2cc777a62c88f79a, 0x2b6bf0482b48b63d, 0x2b0333f72ad7aa25, 0x2aa6074e2a97dd1e, 0x2a334e812a2fd1ac, 0x2a1415a429fd05f6, 0x29a294ae2969d9b6, 0x28dd6d8628892dcc, 0x2832b79c280ab046, 0x27a5bc68276bf025, 0x2743c1ba2736e469, 0x271baf432703fc5d, 0x26f4f4f026dba9a4, 0x26d7958226c52492, 0x26bf40a72690f094, 0x2666000825f33455, 0x25ea1974258fed55, 0x256d2df92569ecb2, 0x252d60f2251b0845], fw [0x413bb61240e9f316, 0x40cf3cf84061ffba, 0x4053ccde3fde4f6a, 0x3f096a893ec24d1f, 0x3e6048923e28a5c8, 0x3de018463da2aa13, 0x3d7d51023cd37d7d, 0x3cccf57a3cc77cb1, 0x3cc4dced3cb74346, 0x3c98c4283c793704, 0x3bdf221c3bb70828, 0x3bb229ec3b4e8d87, 0x3b3d8d463b2aaba5, 0x3b1844fc3aea9920, 0x3ab4f2d33aaee074, 0x3a19b68039e32642, 0x39e1be7539d2a1c0, 0x396a9f5d38e270fa, 0x37b1280237a77414, 0x375b5014375a60c1, 0x3757af223735d2c4, 0x367f434136421098, 0x362019f13616642a, 0x360efb463583ad38, 0x3571ec9d355ef74a, 0x348ea7733487e445, 0x33b85f6a338646d3, 0x336c8dc5335745c0, 0x3335f1f23309bf0e, 0x32e1d63c329ca52f, 0x3283a432326ffec6, 0x325fd41d3231f3d2], fw [0x4d97d3c14cc9befa, 0x4c6572b84be7b59c, 0x4b7bb0654b4e6246, 0x4aed7fb44a42d98f, 0x4a194ccf49e32314, 0x49d891ae49b63578, 0x49b16c2a49a64c38, 0x497d916c494007b1, 0x48fbd4f848f4bdb0, 0x48ec7c4648b8ec26, 0x48983adb4893892c, 0x489318a7487b2f32, 0x48556241482cb9f5, 0x48211e7848121c0b, 0x480fc0ea4806240f, 0x4805f87647c3a3b6, 0x47c026e147a6ea35, 0x4749ae244732b65c, 0x470cb80547017993, 0x46f704d646db750d, 0x463285fb45d4bed7, 0x4583dbb545495149, 0x4525302144b24c6a, 0x44ac5ce144875a9d, 0x445c6a11444ad7a0, 0x43ceb555439321f4, 0x434766a642f3a830, 0x42aeec5e427e4801, 0x427b1370423e7afa, 0x422c9b1841eb6458, 0x41cf5c00418f7cf7, 0x4173dd7b4149328a], fw [0x5dc744965d4fc83e, 0x5d2b2d155cfdc90a, 0x5cb9eec15c994ca4, 0x5c7a3ecd5c3454af, 0x5bb8fafd5b96bb86, 0x5b909c625b507df3, 0x5b39bfd05b1d1b96, 0x5ae5ebf55ad79991, 0x5aa7989e59cd9bcc, 0x597b91a6593a9078, 0x58ef54e558dee2bc, 0x58d0601758548d40, 0x58454808583f35a9, 0x5829b8f5580c5ea7, 0x57b7c6c05720901d, 0x5701d8d656fb9e4f, 0x56d35ae256cf9596, 0x56b809f756b4894b, 0x5689dcdf55f096aa, 0x55b8503e550fe8ed, 0x546b7ac954496f21, 0x53d265cd5383163d, 0x53532aa052dbca96, 0x52a82d0b5280089f, 0x521efca85207de5d, 0x5201af445198015a, 0x5190bd4b518ee4da, 0x50e38cfa50a4b33a, 0x505302da50268af3, 0x4f743a7e4edef2f5, 0x4eb13a174e634425, 0x4e0e136b4dc9b3d8], fw [0x6f50ccbf6f37ed5a, 0x6f28dacd6f02c69f, 0x6efdea416e5b9a2f, 0x6dc2f3136d7db23d, 0x6d35c7856d27fd9e, 0x6d13fc9f6c6f482a, 0x6c25c3406c08c6c0, 0x6ac873476aaacb72, 0x6a06d24e69d306c9, 0x69cd712e68e2e605, 0x687903d2680b26db, 0x66d05ce666ba4c40, 0x66639a7c6652f0dc, 0x6647378a6628b5d3, 0x66236ddc65e7ce66, 0x65e5b77665a91d97, 0x6576966365473f48, 0x6503220e6488ceba, 0x6409da1563e4f77f, 0x639a251163590159, 0x6331c0c262cca793, 0x625ac25862405c67, 0x61ecbf4661c828b0, 0x61b430fc61327024, 0x61237729605880ae, 0x6034eadf602aa8c7, 0x5f7d75905f73c572, 0x5f4e313d5f1e528e, 0x5eda5d855eb9abf8, 0x5ea7e9bf5e71a134, 0x5e683b1a5e26a34c, 0x5de4552d5dd20cc9], fw [0x7d4ac58f7d2d8764, 0x7cbf13ed7c9e05dd, 0x7c383ef47c01f669, 0x7bf8904f7bdd4c8c, 0x7bbe49627baa5049, 0x7b69ba417b37a0d2, 0x7a8e1e3f7a40147f, 0x7a1a38d27a0a9402, 0x79f876f379f23d52, 0x79b578a779b15989, 0x7966ae627946e88c, 0x79230c9878ca1505, 0x77bc01e47768436e, 0x771634cb7710ad1e, 0x76f510c276e3dc03, 0x76b2d90c76b0b1f5, 0x76a13656762c99b0, 0x76006eed75bf5fea, 0x7551674a754a6444, 0x74c0274273f54630, 0x73c5a35373b3806d, 0x7374fb1c7352ee1e, 0x733a639f7315eeb0, 0x72d9faac72cf7002, 0x72ba5540727d5f18, 0x726a7e2972389fa6, 0x7235d54e722fc2ef, 0x7224df2e72174551, 0x71fe4ac471d9c456, 0x71ca0324717d0352, 0x7121299370a2c176, 0x708f23bd706c1fcb], fw [0x8a4a74918a2adc93, 0x8988c0d8895b3b37, 0x88d22d8f888ab758, 0x87f595bb87efbfdd, 0x87ec1d47876cd752, 0x8730eb5e872f330a, 0x8725b045871cb221, 0x86de8b3686a5ab78, 0x865fd570860c4c96, 0x859bcd2e85305a69, 0x85194e7884d99fd3, 0x84c79e188473ca75, 0x841f0fd78385bd2f, 0x83767f3082ec227b, 0x82e6101c82d311a5, 0x82a9ddc282937743, 0x8209d16881995492, 0x8152cfca8150a22d, 0x80fe439880c0ea2c, 0x80b2266d80af6d3d, 0x80ab3f1980a1d06a, 0x8094d5af8013fb22, 0x7ff04ba37fe7c7b3, 0x7fd644bc7f9d7dc4, 0x7f712f4a7f5a72a4, 0x7f4486317ed34964, 0x7ed12a8e7e794040, 0x7e78232c7e47c8af, 0x7e47c4057e1ae776, 0x7e0b0d4c7de748c4, 0x7daf7faf7d97cc85, 0x7d77f5997d6d546b], fw [0x994e9e9798ea1988, 0x988a6bcd9788cc28, 0x97441ba09741aebe, 0x973af9bd9703575a, 0x967d328e9677c86a, 0x966910829642451d, 0x962dae1a9628cc3a, 0x95f283af95b5a368, 0x954c571994f898a3, 0x94cd1bec94915dfd, 0x947fd013947eab85, 0x946a8d4c94668ee3, 0x9459194494398833, 0x94318b8b93efad3b, 0x93d15b1493bceee5, 0x93b7ff0e93acf775, 0x930aca029268fe57, 0x91d650aa91aaa620, 0x91062c1390ca484f, 0x90b31405904b6613, 0x8ffad35e8fde9873, 0x8fb534638fa79a86, 0x8fa4a23e8f5a8733, 0x8ee0fb538ea99bd7, 0x8e948e738e645482, 0x8e42370a8e391fc9, 0x8e129b668daba0ae, 0x8d86d83b8d58fc62, 0x8cb8c0e48c7ab846, 0x8c515c358c32fb64, 0x8bee8d2b8bca519c, 0x8b2b5d768a521bef], fw [0xa5e576bea5dc7caa, 0xa5ab1117a489cecc, 0xa44ccd49a42d5b9e, 0xa42cf119a3d5833d, 0xa3d3ccd3a3a6a5bb, 0xa3600fc9a2ec8001, 0xa2d009dca2bb64cb, 0xa2a9a3ada28a0b80, 0xa257f34da251f7f2, 0xa1b7a135a1b40e39, 0xa1b1929ca0f7d9f2, 0xa0e19254a0d43708, 0xa0b9826aa060e89d, 0xa04da85ca030a47c, 0xa02aa99b9fd3719f, 0x9fa5df419f9ca462, 0x9f866c919f59aef1, 0x9f33766b9eda6ced, 0x9ec164059ea2e047, 0x9e0f5da09de97ce0, 0x9dba390d9d9d3631, 0x9d9b62bd9d9b4210, 0x9d80a0d89d7dc886, 0x9cf239969cae97cc, 0x9c8404899c7afb58, 0x9c17728e9c04c294, 0x9bfe60669bd38cae, 0x9b779df99b478d18, 0x9b40d8d79b12fa3e, 0x9afda9a09ae37ec1, 0x9adaaa3f9a3e6440, 0x9a38deec9a0b7aca], fw [0xb671cebcb5c76b08, 0xb5611daab50b731e, 0xb5054abcb4ee36e6, 0xb4d3365cb4ae69df, 0xb491b747b45cf2e8, 0xb43e9f39b4121902, 0xb3ccaeddb3b9216f, 0xb366c43cb3409f39, 0xb33f2bddb2a0df1b, 0xb2798a6fb25d7121, 0xb243988cb1a07b62, 0xb179596eb1455f43, 0xb1323c04b10801a7, 0xb0ef7b57b0ca2409, 0xb045c5d3b03109a9, 0xb009e982afeecf3d, 0xaf9163f4af3ce45f, 0xaecb883caeb4afbd, 0xaea9fdcaae17461b, 0xadfc4810adc42e0d, 0xadad7c2bad6e99be, 0xad3a51b6acf3de02, 0xacc322b6ac35ff36, 0xac266defabd28c3f, 0xabc9316aaafe6f9d, 0xaae6e057aa8b61c4, 0xa9eb60a4a9a5c1a9, 0xa99827cca9357021, 0xa7ddc3b8a71e8a65, 0xa6df3724a6df1967, 0xa6a557eba69f6ac2, 0xa653c615a6145a65], fw [0xc4886004c46f6e9c, 0xc4339994c3f5790a, 0xc3ddf278c3dd4aee, 0xc3b634cfc3a7dbe0, 0xc3512efdc3324f53, 0xc2720837c22fa69b, 0xc1e88931c1cd97a0, 0xc15dc34fc0f064fe, 0xc0d39f5ac0c7a17d, 0xc069ea51bff3318c, 0xbfe8b4c4bfdaa90d, 0xbfcc964ebfa23835, 0xbfa00f5bbf9f7316, 0xbf16c35cbed865fe, 0xbec52841be63c958, 0xbe31560bbdfc3262, 0xbdef6bb0bd626f8b, 0xbd3bc3a3bd13d127, 0xbceaeccdbcea0426, 0xbcb47821bc9a30f3, 0xbc8a81b6bc4e32c7, 0xbb9a4b83bb5a9cde, 0xbada78e9bad70e3b, 0xba621a22ba5c0ed6, 0xba544648ba0132cc, 0xb9f49bb6b9da4dbd, 0xb9a7573eb969a0d8, 0xb9515289b8d7e24d, 0xb884ef84b87bcf20, 0xb8202cbdb78070a1, 0xb7712e1eb71e7900, 0xb6ab7ad5b692c9d7], fw [0xd166d4d4d14c53ee, 0xd142698fd123330a, 0xd0ef9696d0ebab4b, 0xd0afb29ad095873a, 0xd085375dd07ef689, 0xd0795dd2cfbc2856, 0xcfa7894acf85dfcb, 0xcf7c79b1cf1fbbb6, 0xcee40275ceb2ff7e, 0xce9a51b1ce7fd08c, 0xce1207a1cd8a4747, 0xcd4c09f6cd0943e3, 0xcd01126accfecdc0, 0xcce856c4cccdb508, 0xcca17d31cc986b34, 0xcc4dfe67cc4504f2, 0xcc03cdadcbdb58d1, 0xcbce47d9cbb8b6de, 0xcb5d415acac81228, 0xca9cd2a6ca62bbb4, 0xca44edcbca040660, 0xc968cbd7c9446077, 0xc90295fcc8f7015f, 0xc8cd9091c857c0ea, 0xc84fae77c7b16f71, 0xc7817494c7370105, 0xc72d1f27c6dd9995, 0xc6db69aec6bab1b2, 0xc687160ac5e9e3e2, 0xc5c31985c5a48413, 0xc5875bfec564b70c, 0xc53f996dc4b6eca9], fw [0xdfcf4e5edfa39a7b, 0xdf6fd8c6df5decd5, 0xdeab6dd6de5ffbe2, 0xde39e40bddeda556, 0xddbb9881ddb3c212, 0xddb2431cdd5b301e, 0xdd3a01d7dd0cf7d8, 0xdce0602edca3bf7a, 0xdc87bdcedc107ab8, 0xdbdbe14bdb130fd8, 0xdb0bfbd5daf3f55a, 0xdae8d67ddaac50b1, 0xda66b001da5a11fc, 0xd9f34d4fd9524791, 0xd92aa0b8d8fe6a0a, 0xd8a1f6dcd86d89ac, 0xd862b537d81d5bd3, 0xd7b58758d79da436, 0xd79c795ad791b6db, 0xd777ca16d739434e, 0xd704a1e2d6c9af44, 0xd67966b2d629710b, 0xd57806dcd556f67f, 0xd52451ecd4aece35, 0xd49ac6fcd4918aa9, 0xd3dd7c5dd357c03d, 0xd3030d80d2c86f93, 0xd2638b91d246aebb, 0xd233280ad222b75c, 0xd1f263c4d1d99cb6, 0xd1b2a183d1a26e37, 0xd187d344d16c5011], fw [0xee8813e1ee819302, 0xee6f49a8ee6936f4, 0xee4ee8fbee41c5fb, 0xede81582ed83ccfb, 0xed4c7d8bed27c79d, 0xec6ce52aec607100, 0xec4354b3ebea514c, 0xebd4e210eba9f184, 0xeb9d166deb92fb7d, 0xeb201613eb028bd7, 0xeac59820eac28c39, 0xeac13b28eab2bd73, 0xea366eeee9d5b8e8, 0xe9490c13e9065285, 0xe8b33a77e87c8205, 0xe8705dd2e85b0cf6, 0xe81f4888e7b574ed, 0xe7840c35e750ae8e, 0xe740d847e73cf775, 0xe722a1ece7157a59, 0xe6359238e5a7be0b, 0xe5a2839ce4c7bf04, 0xe4af8a1ce46deeca, 0xe37ebcc0e34e6710, 0xe3391dc5e32b83e8, 0xe2b4cc5ce2aeb9fd, 0xe2223268e1d27b49, 0xe1b0efd9e19b9734, 0xe12bcd20e121452d, 0xe044cb90e02e8092, 0xe01083a2e003fcdb, 0xdfef0627dfd83b20], fw [0xfadba41ffac4ce82, 0xfa7b19affa7274bb, 0xfa7044defa6540f1, 0xf9b434abf998d7d6, 0xf96bc5fbf926aaff, 0xf90153b1f82ad00d, 0xf8145c57f8023782, 0xf78407aff73e33cf, 0xf7191f27f702b7e4, 0xf6ebdf65f6aa5d66, 0xf68ebf3ff68e98b4, 0xf6403242f6324c11, 0xf62d8d0ff621b9ec, 0xf5fd6e5cf5dbdcaf, 0xf5bfb7f6f5710216, 0xf52df96bf52846fb, 0xf4a01a02f46cddef, 0xf3d362e2f3b655f4, 0xf31b2dfef2803514, 0xf255bafbf1cc5229, 0xf199eb2bf1962588, 0xf162508bf1532b94, 0xf13fe13af12c1dcb, 0xf11e6f7bf10f343a, 0xf1048a3af0d787c7, 0xf0b7ce70f06f8d79, 0xf0527c64f0142788, 0xefe787fbefc37d3f, 0xefba625aef82b8f9, 0xef444212eef72a09, 0xeeefbc19eeb3883f, 0xee9f5b7bee98b8a9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc5e664, 0xffbfd405ffb3e6ef, 0xff9a3cb5ff784869, 0xfee39551fede0ab5, 0xfe7411dffe5e7c10, 0xfe3abf7bfd450c37, 0xfcbe4ac3fc4948aa, 0xfc25d82ffbf05117, 0xfbe86493fbdbaab1, 0xfbb9c7d5fb9036d2, 0xfb530429fb2fdafc]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0x108459b8107460f1, 0xfeafa140fbd0111, 0xfb1bb300f809718, 0xf0feef60df8511f, 0xd811ef80c3d3005, 0xc123f790bb81f7c, 0xbb7c6bc0bb01f11, 0xba72c770b640d49, 0xb5009ed0b360306, 0xad0ed940ab683cd, 0xa74a1f30a3f6079, 0xa24857509e69e57, 0x9d8fe8a097088e8, 0x945525f088dd4f3, 0x823ee51081be355, 0x7835e320761b4b3, 0x74c33ae073d0ad6, 0x6d2b3d906b1ab78, 0x6a7c34d069f988a, 0x6583298064230e4, 0x5fc6e8705c45209, 0x5afbcbd0552b937, 0x51cb28d048952e5, 0x4611639043625ad, 0x3dad633036c2d2b, 0x356e663031b89ad, 0x2d9c68a02c8719f, 0x2b353d7023ef4bb, 0x238269501d64bb0, 0x19793dd01362998, 0x1258fa200eb2b2e, 0x373a4c001fe58c], fw [0x242fedbf241b17c3, 0x23e3cde123bac203, 0x23b8dd55235721b9, 0x234671ca22ec99ac, 0x22aa61ed2275e0e7, 0x2173eb78216fdf4d, 0x215ab8e3215241f9, 0x213894d72125b6c1, 0x20ebf03b20bcfa70, 0x20b0b793203415f4, 0x1fc64d2d1fb8a2e5, 0x1f37277c1effcbc2, 0x1e7ed4b11e31d4b5, 0x1ddbf59e1d71d7aa, 0x1cc5be551caf80d7, 0x1c2ff0c11c2a0699, 0x1bec50331ae56684, 0x1abcb05e1aaed55f, 0x1a171edf19eafae2, 0x1985f196193e31b9, 0x181b71aa17f35803, 0x17e3cd05175b4229, 0x1755e5b71753be2c, 0x172d3d6b167e9a8e, 0x15f047c615c1db38, 0x15aa32db159e56df, 0x1579c90414899e52, 0x1480257e134cd364, 0x12b010d6128c98dd, 0x1262409912400735, 0x12364c7f12191398, 0x11bf93ba108515fb], fw [0x356147ec34e63aec, 0x34952e6b3487e445, 0x346c5c31340eefc3, 0x33c518ea33809cfb, 0x336e5aa63352a81f, 0x3308f896328f1a6c, 0x323ed7b1322a38a5, 0x32088f2631dbfc8f, 0x314e1fdb3144c01d, 0x312bcdf8310acf61, 0x3077ed432fac8b93, 0x2f74ea1e2f3969c5, 0x2f3541872e4c3e4b, 0x2e2fc8262dfc5d5a, 0x2d7b17162cb8f776, 0x2c88f79a2c196027, 0x2b9062c62b418388, 0x2b0333f72ad25dd2, 0x2ab96d3b2a83a4b5, 0x2a5e3f0d2a334e81, 0x2a029e9129a294ae, 0x2999a1cd296048f0, 0x2909c56528e05f22, 0x280a0b5927666167, 0x274e7b4a270b0f5f, 0x26a3268426a09721, 0x269032ed26782865, 0x26421cc62627769c, 0x25fc749825d3de58, 0x259eeefb256b3914, 0x25135abb24dcddaa, 0x244f4ee024381882], fw [0x44b110d3445f9552, 0x445c6a11444885a4, 0x43cc5b3f43b7cbd1, 0x439321f4438cc9cd, 0x4346b92a42d0ec68, 0x42562ff441f7c9c6, 0x41bc8886416780d2, 0x4151606d4149328a, 0x40eb47104099e922, 0x40643e4e403371e4, 0x4032f4a63fdddf79, 0x3fbcb1323f8fa733, 0x3f8bc5703f2dcbb5, 0x3e5b39953e36d0c9, 0x3e28a5c83e1b8af0, 0x3dce14783d4c58dd, 0x3ce152e53cc53d75, 0x3bc0ceec3bb6b2d3, 0x3b9e82a93b69a7cc, 0x3b4e8d873b4c74bd, 0x3b2646b63b0a50cc, 0x3aed0fa63ae6cd5d, 0x3adfe35f3acbc418, 0x3abdd6dc3ab4f2d3, 0x3aaee07439d2a1c0, 0x39914dcb38d2216d, 0x389a100038946955, 0x38246422381b100d, 0x3794b88236b89c07, 0x36b38ff93669dedc, 0x365e2de736421098, 0x363d88cb3593c073], fw [0x5a16b66a59e166c4, 0x5946978358ecd320, 0x58ea059158b69beb, 0x5816eb7057c4e7b5, 0x5721a300571efd2b, 0x571b93445654862c, 0x562fb68055cf5421, 0x5563c4aa54d9ab0f, 0x54c417975495fa74, 0x54496f215443e52e, 0x543c2458542d3e23, 0x53873995533fccdd, 0x531f934d52dbca96, 0x527261f4520049f9, 0x50e71a48505747bb, 0x4fe021c24fcf2ce6, 0x4f5537544edef2f5, 0x4e9fc9554e9d1b68, 0x4e5f39e34e084278, 0x4dd1c6814dbd44e4, 0x4c95cdcd4c586843, 0x4c275fc74bc9a89b, 0x4b52efd64ada067e, 0x49c387a2494e6322, 0x494007b149049b9e, 0x489318a748556241, 0x4849c2704813f9ea, 0x47ee944247c3a3b6, 0x472704b2471b4d0c, 0x46f09e2546a0a407, 0x459c4b2d44f8f4f6, 0x44c95f2244b141f5], fw [0x6b568cb86a85df44, 0x6a3bfccb6a2b00fb, 0x69e6bfae69d7d316, 0x69bfba2c69a6e7d5, 0x6949b1c368fc1a3e, 0x68aec3d368282a14, 0x6814bd3a67f8cfbe, 0x67e679e466f5cc99, 0x6658b5af6620dc79, 0x654813ba651b6318, 0x6503220e64f9d5be, 0x64f891eb647aedee, 0x63d84f8363bdfb25, 0x636c62ff6322fa9e, 0x631c962c627bfdb8, 0x623c50e362048730, 0x61efea8761df2188, 0x61c1503261b430fc, 0x60ee398360e12b6b, 0x608dfb65601c09c7, 0x5f40fa1e5efdcc18, 0x5ee1b5a25ed2da4b, 0x5ecda28e5eca71e5, 0x5ea7e9bf5e932ba6, 0x5e71a1345e683b1a, 0x5e5e21a15e12e62d, 0x5dc349db5da85917, 0x5cfdc90a5cb1f412, 0x5c5eebb75c56d406, 0x5beb8eca5bdafca5, 0x5b84030c5b39bfd0, 0x5b0747945ae59e15], fw [0x7a76075979f876f3, 0x79dc4a1579b15989, 0x796b51da7967ee0e, 0x7925dd3378e38b45, 0x78bd20e278af1ceb, 0x783b654778203e4b, 0x7805385977bfbeea, 0x77bc01e47768436e, 0x771e8f9876fcd4b7, 0x76ea7a0e76a13656, 0x76733ad276578a3c, 0x764909e176343c9a, 0x762c99b075eccbff, 0x75dc1c1075bbf603, 0x74f0271e74af5260, 0x739f774d72bad45d, 0x72b4450572a72931, 0x72956eb5726a7e29, 0x725542be724fcfba, 0x7224df2e72174551, 0x71bd9358719eea76, 0x7197789871123046, 0x70eb458970215901, 0x6fd49f606fc424ec, 0x6f85aaf26f5b689b, 0x6e868abb6e5ea644, 0x6e5b9a2f6e48cf7a, 0x6e3579776e347274, 0x6d49c8d96d20ddf7, 0x6cf101b96c8b2b32, 0x6c33cc876c25c340, 0x6b8b58a56b80c95d], fw [0x8cebbdd08c96c4fa, 0x8bae209e8bab4e72, 0x8b6e36ab8a8d5f9c, 0x8a5ae2e18a175ffb, 0x89ac67ad89621d5d, 0x894e464d88a6ee4c, 0x8891e365881fbfb9, 0x87d2b53a87a906f4, 0x86bf44c18692693d, 0x868444a58640d246, 0x860788ec85fc83cc, 0x85dfa07285a5126f, 0x85194e7884c79e18, 0x84c5b2e78479c4b7, 0x83f3a80883e63971, 0x8383a46583781d47, 0x835d765e8331f681, 0x82b5438d823e8ac8, 0x822c7d2081f1ceaf, 0x81c87d7381a5326d, 0x811f76407ff76363, 0x7ff04ba37fe25f3a, 0x7f8d17c07f4ea1bc, 0x7f1859317e60a368, 0x7e1e509a7dff538b, 0x7da5226a7da48107, 0x7d9844f77d6d546b, 0x7d2d87647c8bdc15, 0x7c890bc47c644884, 0x7c632f807c383ef4, 0x7be077cd7bbe4962, 0x7bb4fa147ba58a4e], fw [0xa0e4b0aca09703a0, 0x9fc65d959fb19f63, 0x9f562cd39f4fa4d0, 0x9f4085489f1b737e, 0x9ebd0a0d9cdef6f1, 0x9cd624939c646dcb, 0x9c3aeb8b9c36770f, 0x9b97e34c9b727da4, 0x9b478d189afaeceb, 0x9aaa1acc9a748787, 0x9a1960f999bcaef8, 0x9901f29798c6141c, 0x980edde097f784d5, 0x97a37c5a975d5eb2, 0x973bb53396b63268, 0x9653bcc6964d7617, 0x9628cc3a95e0cdf2, 0x95d3808595b09380, 0x957abade94e28373, 0x94cd1bec94aee4cd, 0x94a29466942fa9a0, 0x940dae16936c7145, 0x935bdf20932afd26, 0x9315cc0393113626, 0x92bdfd4e91f2e286, 0x91d1390790d5540d, 0x8f665cc68f5a8733, 0x8f45ca308f0c5491, 0x8e9fdfa68e42370a, 0x8dca2aaf8d9e6dcc, 0x8d62a1658d616e5e, 0x8d3d31668d2621e8], fw [0xb58db30bb57e6dba, 0xb573d3e9b55cc43b, 0xb48ef56db456fa78, 0xb4121902b3e7ce16, 0xb3b9216fb34fe376, 0xb1bffed5b11a6be3, 0xb11a24aab0ef7b57, 0xb0a6bfaeb03e035d, 0xb01a8317af6f782c, 0xaf03fc8eaee2530f, 0xaeb4afbdaea07f4d, 0xae6b5c89ad86c5c3, 0xad5cfe8bad3bcd02, 0xac60b354ac3a854d, 0xab9c8942ab5e406e, 0xaaf1c393aad86355, 0xaaa58c62aa498026, 0xaa496e0ba9cc5d7a, 0xa927b738a9131564, 0xa8c8718da8576e2d, 0xa7cf7b9aa7a7b530, 0xa70a09f3a6df1967, 0xa6de9b82a6dc4b16, 0xa640cec1a61385b4, 0xa5ca15fca5c00675, 0xa5b65bf2a4feb090, 0xa4e3cf42a495f43f, 0xa430f763a41499da, 0xa4122c4da3531648, 0xa351ec4ea2d63706, 0xa1a88936a1957935, 0xa18c2bdaa180e776], fw [0xcbfb46cccbb8b6de, 0xcb04b27acad365e9, 0xcab5a898ca556930, 0xc8c9e6e0c851a049, 0xc83860b7c8333bc2, 0xc7d4c5d2c7d3897b, 0xc785d164c7491a26, 0xc7043fdbc6dd9995, 0xc6b80c6dc6780341, 0xc65d4315c5dbb0af, 0xc549ef4bc5417cba, 0xc4e7c6d0c4e250d9, 0xc46f6e9cc380efcf, 0xc2b76d67c2264974, 0xc1f674c8c1d0e093, 0xc1cd97a0c19abd26, 0xc1980409c15d0cdb, 0xc0f4508ac0cf28c8, 0xbeeb3e26bee60518, 0xbeb70405be55af14, 0xbe2102ebbe134bb8, 0xbdfbf2dabdba46d8, 0xbd1b898abbdf5c09, 0xbb9a4b83baac684b, 0xba8c69fcba7c242a, 0xb945568cb8ee5ff5, 0xb8ed64f4b8ba5fa2, 0xb8ad4c60b83a7001, 0xb80065dcb7929843, 0xb74d042db71e7900, 0xb6cf8437b61afc40, 0xb605c593b5c76b08], fw [0xdddfc6e4dd9caeab, 0xdcfb171fdc9c8f8b, 0xdc16d6badbb15820, 0xdba0c5fbdab569ff, 0xdaabdebfda3eb13a, 0xd9c3026ad9b35960, 0xd9240229d90aa8ea, 0xd8fe6a0ad8a1f6dc, 0xd877c6ccd80c795f, 0xd7edfa6ad7c894c2, 0xd7c530fdd79da436, 0xd6db6eaad6ca9ea5, 0xd67eb52ad67be3b7, 0xd66e2305d625cb37, 0xd60dc78dd5d9f8bc, 0xd5af82a6d5989e06, 0xd3f30779d3b7598a, 0xd3b52086d3af530e, 0xd39cd237d391cc51, 0xd352c8c1d2d2375b, 0xd2837e3ed25e1896, 0xd233280ad1f263c4, 0xd1e74fadd18575f5, 0xd166d4d4d1602279, 0xd153b1b8d13d9173, 0xd13b217ad123330a, 0xd060fd7ed0549d70, 0xd0120aafcfe718e2, 0xcfbc2856cf1eb60a, 0xceb2ff7ece436f89, 0xce275025ccef3b3c, 0xcc6b5564cc6a2177], fw [0xec079ae7ebd7dcf3, 0xebc58f4aeb94a924, 0xeb77e37beb531057, 0xeb386a2deb201613, 0xeb0d66aeea3a1bca, 0xe9f308f8e9ef86a8, 0xe9d15f79e9866191, 0xe9065285e8c836a1, 0xe8b33a77e8909c6b, 0xe7e5be65e7d5c6f5, 0xe7157a59e6fba380, 0xe6f679cbe6f05aa7, 0xe6c0f3f7e65b131e, 0xe653e26be555c0fb, 0xe5162699e4aee71c, 0xe4953391e41de5ae, 0xe40f59f7e3d5ee03, 0xe3d5d9f1e3a7de80, 0xe38cee43e3321c93, 0xe326203fe2da4480, 0xe1f3dea0e1ef5e0a, 0xe1912754e1262d9a, 0xe1114504e0f2d0b8, 0xe0c5f925e09e029f, 0xe09a8f2ae06fa732, 0xe04ec148dfd2dbac, 0xdfb7fc87dfa92d66, 0xdf94920bdf6574dd, 0xded2667adeb36982, 0xde95cda7de5ffbe2, 0xde40f8b8de3b7593, 0xde0a48fadde242f8], fw [0xff546bf6ff1ed6b4, 0xff06b3dffee9ad84, 0xfee8fc5cfed4b961, 0xfeb2ac63fea2415c, 0xfe75acf5fdca3c6e, 0xfd97e1e3fd6330e1, 0xfd529ebcfccad1c6, 0xfc8e2a20fc2d17ac, 0xfc035200fbd14ded, 0xfbc4838afb0806a4, 0xfb01d24afa6284e4, 0xf9bda913f9b434ab, 0xf948aed9f8906513, 0xf86f4fabf845bf34, 0xf82ad00df7cf066f, 0xf74fcb42f60f0972, 0xf5e9a3caf5a4e03a, 0xf5a1e566f588e0d4, 0xf4ebadadf49c6c05, 0xf43462f6f3c0a108, 0xf313a12df22b4817, 0xf1fd06a5f1c9eb07, 0xf1b2db59f14575bb, 0xf06f4270f062e053, 0xef949846ef6f329e, 0xef59b77bef444212, 0xef40cf25ee713c81, 0xee6936f4ee3c32ef, 0xedae0ccceda453af, 0xeda01aaced4c7d8b, 0xed4ba4a0eccd23e7, 0xecaf0b3fec5f6edb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffd1537eff6cd0da]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffecaf0b3f, 0xe9f308f8e9d15f79, 0xdfd2dbacde40f8b8, 0xdab569ffda3eb13a, 0xd3b52086cfbc2856, 0xcf1eb60aca556930, 0xc785d164c549ef4b, 0xc380efcfbe2102eb, 0xbd1b898aba7c242a, 0xb8ee5ff5b456fa78, 0xa6df1967a495f43f, 0x99bcaef89628cc3a, 0x8d616e5e894e464d, 0x7f4ea1bc7c383ef4, 0x7925dd3378bd20e2, 0x75dc1c106f5b689b, 0x5ed2da4b5ea7e9bf, 0x5bdafca5571efd2b, 0x542d3e23445f9552, 0x3e5b39953b2646b6, 0x39914dcb323ed7b1, 0x3077ed432a83a4b5, 0x2a5e3f0d2a334e81, 0x296048f02627769c, 0x23b8dd550c123f79, 0xb5009ed06a7c34d]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 5
  | 6 => 19
  | 7 => 15
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x395f46c6
  | 4 => 0x222cc0f
  | 5 => fw [0xee98b8a9, 0xac45f64a7808a581, 0x4039672f02df94ec]
  | 6 => fw [0xfb2fdafc, 0xee98b8a9dfd83b20, 0xd16c5011c4b6eca9, 0xb692c9d7a6145a65, 0x9a0b7aca8a521bef, 0x7d6d546b706c1fcb, 0x5dd20cc94dc9b3d8, 0x4149328a3231f3d2, 0x251b084517f3791f, 0xbd290d400134907]
  | 7 => fw [0xff6cd0da, 0xec5f6edbdde242f8, 0xcc6a2177b5c76b08, 0xa180e7768d2621e8, 0x7ba58a4e6b80c95d, 0x5ae59e1544b141f5, 0x3593c07324381882, 0x108515fb001fe58c]
  | 8 => 0x6a7c34d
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
def PTl3 : List ℕ := [fw [0x21300022, 0x230011301000f213]]
set_option maxRecDepth 1000000 in
def PTl4 : List ℕ := [fw [0x6a3010045302011, 0x92400002202006e2, 0x40000b2240094221, 0x8f301006424000, 0x4b340009f21300e9, 0x22400e7224008921, 0x400ae22400c32240, 0x6c22400b622400a, 0xe21400a730200c33, 0x13008f2240089330]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x1bd201034934002, 0xc621500332150477, 0x232043531002ce22, 0x500e925002c12350, 0x2aa21500bc215005, 0x2221024f302033b2, 0x4004432400297215, 0x1923001e925001, 0xec21301ba2040102, 0x215037a301019f20, 0x3026b221027b2250, 0x34321500c710002a, 0x122100e621202642, 0x15025f21501e4204, 0x1fb104024722501, 0x9f204016f3500440, 0x1000233215001331, 0x1fb10304662130, 0x269221021920501b, 0x212009522104552, 0x1301b021000ee202, 0x198250021521502, 0xd215020321501f5, 0x23203db340017025, 0x2d3215038b2130, 0x1f521500ad22302a, 0x921303e4215036f7, 0x230371232013a250], fw [0xc224028f22403, 0xda21503d422502c4, 0x2510333225032821, 0x5033e212007c2030, 0x3bb21502e8301027, 0xf2500326203039f2, 0x2503b130201c7330, 0x15222101fb74003, 0x8b215028f250047d, 0x1000390225021420, 0x503d720103842250, 0x382215037e215046, 0x2740032821002042, 0x103732150383302, 0x3ad231036a22503, 0x6622503a62210430, 0xa3401cd301036421, 0x501e420304621000, 0x350225034e235007, 0x232005721001112, 0x1003402150303310, 0x6e100027923101, 0x173020044a0103aa, 0x2210243310030b21, 0x503aa25001622100, 0x304215030221500c, 0x7102025a250007d2, 0x40039f224025f235], fw [0x38203004c21501, 0x9b25002de2150073, 0x215003c215032e22, 0x10111215000a2210, 0x3d421403ec100040, 0x9240040a22503052, 0x13047f2140359100, 0x378301025f30202, 0xdd23104862150430, 0x1040044100036f62, 0xb121500c7a340, 0x1e025000ee250048, 0x9302046e23504301, 0x302d422102a8215, 0x3233003cc21303, 0x3725003cd22300f1, 0x221029e215042923, 0x5027421503a82050, 0x3cd224036f102015, 0x22500182350004f2, 0x2400c77400165301, 0x4c224003f31003, 0x57250020e25001c9, 0x2150019240021422, 0x101d433003fa2150, 0x5c1000274214027, 0xc20400cd20301e73, 0x102672140438215], fw [0x16213017c21502, 0x38100014e21302ac, 0x2010430100003a21, 0x4009b25001872210, 0x1fba340132205013, 0xf225036f10304693, 0x104182210412215, 0x17522103fe20501, 0x620500ff210006f, 0x25001f6210027b34, 0x30521501c63040, 0xc7104034b250010, 0xe23503df20100c23, 0x1001022100472100, 0x3e923100c710301, 0xd310000f22350305, 0x21400cd204035a21, 0x500d621501d43400, 0x1c2150296201027, 0x4213014130100942, 0x130424250014e201, 0x3d721300a421504, 0x8f22501ef25000e5, 0x221038a215007e21, 0x4017b21500622150, 0x46c250036f100008, 0x322501c621302b92, 0x15014f100004f225], fw [0x6e74, 0x2e725001cc2350, 0x1c6225039925001d, 0x435001bc21501fb1, 0x322140018221, 0x1b2231036f10401, 0x1e21503603100192, 0x213019824001a121, 0x501a0235048c2150, 0x2f42150247224025, 0x924003aa24002352, 0x1402342240253215]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x3b221003321601, 0x4910502a1a24015c, 0x1030338a13037221, 0x6002c31200cf1000, 0x1d561300b0360013, 0x7203017f21203792, 0x21013722101d5615, 0x142105003123100, 0xac36002292060198, 0x6100298204021fa3, 0x50029213022f1000, 0x5a2060151103033, 0x1103014e103010a2, 0x6001c2060043221, 0x1e7a2102ab22101, 0xa7a14036022102be, 0x70101e762301c272, 0x36426002332050, 0x33522100e7206029, 0x1a4501a122101b82, 0x600e310400e4330, 0x13e360025223001, 0x49610029922402d5, 0x75001e7100004236, 0x4234001063600, 0xa43600045100016, 0x3236020aa2502191, 0x3e3600192221], fw [0x254a15006122102, 0x573300247303005d, 0x213010f650020b21, 0x1bc100018b1030, 0x1b6216032d21601c, 0x8350023f213016a2, 0x5023835000dc251, 0x10036001e622101, 0x49615013220300d4, 0x2500239225018c33, 0x36920601d02060, 0xcd20500ce615033, 0x11000040a3102332, 0x15018e2600194206, 0x1a021602f010201, 0x9d216019c21501a7, 0xa150185224018e23, 0x18721001821000, 0x23e226011d204015, 0xc105019522102c92, 0x50008620602f5350, 0x11122300f520501, 0x76303037a2320048, 0x36000bb260032c24, 0x1e423001081040, 0x1522040082224010, 0xf2500151105032d2, 0x15018c231014e105], fw [0x9d10001b010502, 0x77a350017a120029, 0x21201c4103024d22, 0x101ee21601ac1050, 0x1320301ea350015, 0x110401a7105014e1, 0x40291a4001f8250, 0x27620601de31000, 0x10102031921301d9, 0x22601e123101df21, 0x6033110401602160, 0x349100019c105001, 0x9302009c36000552, 0x2101991050198105, 0x1b0104010d65001, 0xd9216009420600bc, 0x750036c21500e022, 0x1003a1000017a130, 0x3192140043260007, 0x722100c422101b63, 0x301dd203014c221, 0x24d20601a134001, 0x8b10501152210305, 0x20601cc226024f21, 0x5003722601991040, 0x1b7400367204006, 0xb20600b222501821, 0x501c02310244305], fw [0x338100024323103, 0x31a5201821040207, 0x204010b22100d010, 0x1a022601392150, 0x2102260137205000, 0x621601ca100031a3, 0x5001c023000d7205, 0x2b2221033172301, 0xe662101ff260028b, 0x21501d5105033f33, 0x101e7104006d2600, 0x17b260011725002a, 0xb250009da31027f3, 0x30018e24001ca105, 0x2e033001c910501, 0x5110001f823001fe, 0x216019c61501c410, 0x5009f330036c2160, 0x19c1000284a1501f, 0xa236037525000b72, 0x21031e3600289204, 0x1bc105027f35001, 0xdb410280a4500c0, 0x250015c104016626, 0x1e762101e72210, 0x2822060006215036, 0x536001ca104031d2, 0x21031521400c9204], fw [0x11122401e936002, 0x4523600462260256, 0x250019036002cb20, 0x601bc104013b2600, 0x21f10301e0221024, 0xf3500017103014fb, 0x51023a2260105206, 0x20a1050182a1402, 0x3822601f92140191, 0x221001010301ac10, 0x402c710001a71040, 0x18420600fd50000e, 0x623100cd20300d72, 0x602372060122221, 0x14fa51009a22100, 0x1c203030d204001c, 0x221008074000db21, 0x2019b21302a52150, 0x1ce2130229216001, 0xb750011020401653, 0x4001d510002a7a15, 0x286230014335000, 0x9b206024a221023f, 0x206016b720018b10, 0x4029921502d41000, 0x2f930302a1a25027, 0xf34001e710502b01, 0x21a2310124240], fw [0x26f226013a20502, 0xeb21200e820402e9, 0x2210212214017433, 0x13321503182500, 0x194205017825002f, 0xa45005b75102dc3, 0x30016a20401b9360, 0x10da31022620501, 0x73010013204007a, 0x22101ff240018e25, 0x19e21002dd2250, 0x182a1500cc221023, 0x321201d820401a71, 0x2522600098101, 0x25623000b034002, 0x5c2160127215024e, 0x2320252240030b25, 0x29b20402262060, 0x20661002e9206021, 0x2215023320600fdf, 0x3001612040255216, 0x254215012610002, 0x26212021f105024f, 0x216020c20401d820, 0x601f921302d1a450, 0x1c9104001c204023, 0xb206011921202472, 0x16003e22101c4104], fw [0x280104038026001, 0x4e10002541000366, 0x3600317303009b20, 0x5029921602771030, 0x329215029621600a, 0x3216021f104021a2, 0x60021e2030280100, 0x2bb232024f36002, 0x38360004c2140054, 0x221034410001ea36, 0x2db34001372040, 0x13a206016b710023, 0xc204028625001642, 0x3200e820501fa205, 0x10cb02004010001, 0x5a20600c2100019a, 0x3600143360013321, 0x6014fb31020a1040, 0x2541050080750037, 0x7330020610501362, 0x21012721602ff226, 0x10b206018920500, 0x4834000e37400308, 0x25000a3215034534, 0x1f425001922400, 0x1d02050304a1502f, 0x6215021b22300fde, 0x20020a1000233213], fw [0xe720502a110502, 0x8061202d22160280, 0x21201f522100e375, 0xa1a05029b2600, 0x17100008e250036, 0x221500d722102fb2, 0x2102b622500d1221, 0x19975000b933001, 0x9b214011d212025d, 0x22601db210022236, 0x19e215028f2210, 0x32520502b921200a, 0x172401ff25001266, 0x1303522150368750, 0x338a15033165002, 0xb3226028410500a1, 0x1040174231029110, 0x402ac22602801050, 0x71232019622100f, 0xde3002a7215006c2, 0x320098102032c250, 0x277105034ca4503, 0x3c22103373050349, 0xa2502a321602a221, 0x2005b100014fa410, 0x1632210151000025, 0x4615029322103422, 0x40017b2120368100], fw [0xdc23200cd20403, 0x4222100d83210151, 0x10102a7615014e10, 0x2030421503032260, 0x23c205023320400e, 0x922402a710002eaa, 0x40027f306010b205, 0x2f206018721600, 0x6d20300d720302d1, 0x1040017a1502be10, 0x5027710402f62160, 0x2ab204029b205001, 0x7a450010a1302f23, 0x5001dd2210294206, 0xd720402ba22100, 0xbb2210186221028f, 0x3300010a45010cb0, 0x1010f10002cca500, 0x1c8360037a21500f, 0xdf40028626002e02, 0x3101b3350001e100, 0x2a110000ad31200, 0x98a3400b03500194, 0x203019e216028c20, 0x302f6350005c2400, 0x2a7105005e20400b, 0xc10002f0a40028d2, 0x2100e821201a2221], fw [0x14fb4102bf20602, 0x4d20502aa3300086, 0x2210337236029162, 0xa1725013f2160, 0x2b0a15028f360018, 0x2a12026236001ff2, 0x3002a11040345350, 0x4121502f010500, 0x3e35001e6a210293, 0x250031b232024a24, 0x3292160182a130, 0x561000045a2500d, 0xa2401df22602b06, 0x12034ca400323226, 0xcea340040a5101, 0xe4221010e2210315, 0x2160271360016930, 0x3031a23602911050, 0x2f0104003aa41025, 0x2250002f22102ed2, 0x10002e23502d5105, 0x31721602fb20301, 0x8102020420502d1, 0x105002722600a620, 0x6037330300e92230, 0x23330013b240005, 0x330016522102df3, 0x30015225002ab203], fw [0x36e23602ff36003, 0x38105009220602d5, 0x104013a203036921, 0x201f921600c92060, 0x26d214019b215032, 0xe210031f21401511, 0x203046150363100, 0x362216031820400, 0x7ba4502c510001f2, 0x26003041000331a5, 0x6b21302f11000, 0x75210013a20402f, 0xa0301e222101a71, 0x201e6100021d330, 0x31d350035b22103, 0xb20401332140331, 0x105028624002d721, 0x6022c2260108a340, 0x18b10002e7204036, 0x235002e522302ba2, 0x302c02210073221, 0x10750003e34002, 0xf6360016120600e8, 0x206003f221000121, 0x21e20403432160, 0x62350023c260032, 0x5204034a22103041, 0x50347226010da21], fw [0x2dc350018b10200, 0xac2250013206023b, 0x24001f735001aa22, 0x6001921601be1000, 0x182103005036000a, 0x6213001421600062, 0x1001e710302fe205, 0x2a4240000d36003, 0x4a203037e2050347, 0x3610104205008325, 0xd221035e3300, 0xfdf1000a8a25014, 0xfa31019b21602122, 0x16030d2060000206, 0x118203009b21502, 0xe12400338a14017f, 0x2060003216037821, 0x6015625001753500, 0x216031d304032, 0xb1000092221020c2, 0x6027e204034c105, 0x37d226005520500, 0x9da410055206037a, 0x206034910500ba33, 0x98a3501d5a150, 0x23b2210318203033, 0x1620013d23202512, 0x2101433400371216], fw [0x1d0204028c22100, 0x55226004c2160205, 0x33001ca103005321, 0x60194204016d3600, 0xe92150360206001, 0xb10500ce74001c41, 0x200171050248221, 0x4e236025126000, 0x3e33000f0a450298, 0x260001010500f620, 0x600ce10001bc1030, 0x135331018e221004, 0x8236005420303381, 0x4004621600fd100, 0x2f2360004121602, 0xfe2040035a400290, 0x2320331102001710, 0x4034f21601a71030, 0x32d210003c226005, 0xd33001d820500101, 0x4023d2600362360, 0xd0a25003721600, 0xcea35010db51015c, 0xa340351203004135, 0x3421601102600, 0x1220401a7a12015, 0x1a34029f221014ea, 0x340104206005a205], fw [0x8e21601c4a3401, 0x70221008a21600ce, 0xa1502b1221021e20, 0x6004222100862360, 0x19f20101d1330012, 0x922601bca2402ba2, 0x4006c26100ba360, 0x331250012d72000, 0x782310076216028f, 0x3400299223004510, 0x5033c360032f1000, 0x3722500a110001a, 0xca24006120501112, 0x15014d3300062221, 0x63260010d10002, 0xb21601063500063, 0x230010b22502b021, 0x501e710202d47200, 0x2d302030c360014, 0xe750029110000423, 0x3003152150003224, 0x10fa51016320402, 0x1e205007320601c2, 0x710005f21600fde4, 0x108a3500542600, 0xf8221037c204005, 0x424000f6221007ba, 0x400013221018ba34], fw [0x335204025622100, 0xb9216007b1050116, 0x20500b723102fc22, 0x5016b100034b3300, 0x3722100116206015, 0x1a3500b221600fd4, 0x14ea3500e6221, 0xac35002f822102, 0x4324001ff2210149, 0xa1500fdf20032c26, 0x2a533001b01000, 0x34226000e7204002, 0x222102e8206014c2, 0x60142a450096a40, 0x32923200a435002, 0x8b303001b1040010, 0x613029e330017c36, 0x2ca206007c2060, 0x14f10000ff340028, 0xa1202d110002262, 0x1301ac100008e232, 0x9c22602d836000, 0x5b10502d02060338, 0xa120094221020a10, 0x302fe20600932160, 0x3092210041360003, 0x7224009121601c9a, 0x24007720400a8100], fw [0x1c834000f730301, 0x8ba35032d2140325, 0x206021fa3402f010, 0x1320502013010, 0x2cf26000a162102b, 0x61500e921600e82, 0x1600dc26100a8105, 0x11722100d426000, 0x6c241032b22100d4, 0x23000bb230000c26, 0x31d306031d3030, 0x2335000a110501a, 0x7a13029110300cd2, 0x602973500063240, 0x272100022620400, 0x592260098105013b, 0x221020aa24005a20, 0x4031921500101000, 0x3122260206a1501f, 0xa221001836001c02, 0x2100b422400f0a40, 0x2de22100bb24002, 0x1223202e72210054, 0x250015ca3500be21, 0x6013b25000981030, 0x29820502ab20600d, 0x9610003b34000801, 0x5020c22102e1231], fw [0xc920501caa4500, 0x4c21502ba2050132, 0x20601c9a250126a1, 0x301b823101c4a350, 0x483500365221030, 0xb206036422102892, 0x5000112240010213, 0x1ae22500e310500, 0xcd221011025001bc, 0xa25035b206008620, 0x5030121601233020, 0x1162160080104022, 0xa360009a20601b0a, 0x4502522210104204, 0xd010501aca2501, 0x1520601c21000111, 0x21600ce105022e35, 0x2f826000f9a400, 0x18920602d5740034, 0x536002cf20301052, 0x21019ca150279701, 0x199a450198a1503, 0x1521303192160161, 0x20500ce103015733, 0x16a20602a22060, 0x5c2500378210028, 0xf350020c20300732, 0x30057221010fa50], fw [0x37e221001c20501, 0x492150289206013d, 0x26102b1303013620, 0x40178221006c2510, 0x286221014323602b, 0xa206020c25000ce2, 0x15013921601a9303, 0xc231008620401, 0x2da20008b3600137, 0x20600d4240027f22, 0x102fa35001e7a450, 0x367213006325001e, 0x6a41010c10501262, 0x130108105032b621, 0x1c9100016823203, 0xd205037c2030291, 0x102036c21402c922, 0x1004235000a11020, 0x28a21002f0a0200f, 0xb3600070360010c6, 0x1500e8213005c260, 0x12921601b221003, 0x1f21601e82210118, 0x20400bb250037920, 0x50108103029a2210, 0x3182060098104002, 0x1214033633000f01, 0x50142a4001d5215], fw [0xd, 0x104000121600691, 0xed25000cc360, 0xce104032a21001, 0xc100015a221012e, 0x3300199100015721, 0x6011e10502916300, 0x277a34007e260015, 0x2206032ba21014c2, 0x2600c210501a2203]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0x6f05000c10000, 0x6504001f4000010, 0x1000014230002860, 0x50004a010026a520, 0x131060012105002, 0x5a25000ca0500247, 0x3001db400023606, 0x12f34002b10400, 0x1da560014a400025, 0x1000018400002fb5, 0x6402002c7600, 0x34000011106002, 0xc61000076020000f, 0x1000311030018e35, 0x6e04001ca3500, 0x131040006f310012, 0x10300291030024a4, 0x50020a5000262210, 0x1ce200007a40002, 0x3a450006f320004b, 0x4100316210031221, 0x11105000d10500, 0x5100001db60000f, 0xb600008606001fe2, 0x50007b01000e7060, 0x281040004a41000, 0x46060021a5200111, 0xc1050026a50], fw [0x32103001d76000, 0x1310500117040012, 0x1040002f02001510, 0x600277160006f250, 0x2ca150031104000, 0x3e300006f01001ce, 0x3500146600000e25, 0x11102000040500, 0x2672600146300011, 0xb500006e25000520, 0x6000470400017060, 0x216040015104001, 0xea600004b2100231, 0x3f350014a50, 0x2ba25002770500, 0x2fa51001a7060000, 0x7400008b400008a2, 0x10003e35001cf050, 0x1fa150006f30000, 0xf150029a45002f1, 0x2000ca060032602, 0x32606002e10400, 0x1ea51000ba03001d, 0xa60002b7060023b5, 0x2ea5000076030, 0x28a25000b205002, 0x8606001cf45000b1, 0x1c5030014260], fw [0xe450032a4500, 0x25a26001e2210003, 0xf150018e010020a4, 0x10018e0500277060, 0x1603000b605001, 0xa2100124030031a, 0x52001fe150020a30, 0x1a1040003e2000, 0x14a60002ca300012, 0xe410010a500015b5, 0xc2050024a460, 0x1db500023a46000, 0xe300028a0400191, 0x600262500007a01, 0x22a51001ce4000, 0x14240002ca500032, 0xb400012f21001250, 0x121000021a560, 0x181050009606001, 0x2f350021a500018f, 0x34002fa450006e42, 0x4040023a4000, 0x26a210001a060004, 0xa31002ea25000e60, 0x200125050032b300, 0x1ff03000e610002, 0xa46001bb400031a, 0x2100116060018103], fw [0x2ae40001250400, 0x1f21500064050024, 0x6060018505001c10, 0x50018f200024a420, 0x1cf340027703002, 0x2b30001d10500065, 0x20032a300018104, 0x2fb30001a60600, 0x2eb4000016050029, 0xa460005606000ca2, 0x10024b4000287060, 0x247060012402000, 0x3e25001c1030023a, 0x2100034050003f01, 0x23623002f76000, 0x760500146400017, 0xb400028a26002a10, 0x276060012f310, 0x9b400015105000, 0x7716000b6030004a, 0x610000f40000b203, 0xc206000822100, 0x12f3200081000027, 0xa260026a06000b70, 0x60024750002cb300, 0x1a1060007701001, 0xcf200026a5600007, 0x5000046020024100], fw [0x28a05002fa4000, 0x146500006e45002a, 0xf200032b41000ba0, 0x400156060018f320, 0x12f250026604000, 0xc604000ca0300077, 0x200301000007b21, 0xc6060017a4100, 0x1f10500327100009, 0x7060012e250001a2, 0x1001b100000ca040, 0x10221000e616000, 0x4b31002fa460000f, 0x50000c6050018403, 0x2ea26002c21500, 0x20b50001e621001a, 0x1050032a510030b6, 0x14b410000f250, 0x7b400002f40003, 0xb61002ca1600064, 0x40028a210023706, 0x173600003f3000, 0x14250002b2250018, 0xf300032b31000710, 0x20006101001d1060, 0xe100018f35002, 0x3b40000f10000077, 0x6002ba260006e15], fw [0x17b50002310600, 0x22b6000106040017, 0xb600008605001c40, 0x30003f250002e020, 0x2b625002e606002, 0x46160032b5000091, 0x40004a21001cf40, 0x21106002410400, 0x7a5100231040027, 0x226000c706002fa4, 0x2001ea400028a060, 0x177600031100002, 0xd660001ff040000e, 0x1500287050008102, 0x18504000710300, 0x2010600061020021, 0x105001cf35000760, 0x1002cb20002fa410, 0x30b400018e20001, 0x2400001d102001ab, 0x5000120000023621, 0x1f615002322100, 0x206260003f400032, 0xa46001c505001f10, 0x31a04000ea400, 0x201040018402001, 0x2e42001fe02001c1, 0x40031a56002a400], fw [0xaa05000120600, 0xc603000c2030018, 0xe4200201050012e1, 0x5002bb5000124050, 0x9a52000e702003, 0x2a500024a4000281, 0x6002c2160026204, 0x29104002b10000, 0x15602000c2040026, 0x6210028621001d62, 0x40002e4000282210, 0x47030012502000, 0x2e0300271060018f, 0x25001e1000008a45, 0x26106000c10400, 0x7a450006a340028, 0x1020021603002120, 0x3002c3500018e250, 0x6f04001ff15001, 0x5b4100251060006f, 0x150000f300014a31, 0x2c6150012f0500, 0x1a621001f505001a, 0x221000fb400015b4, 0x1571000261050, 0x6f020010621001, 0xd100000ea30000c2, 0x2100241060025102], fw [0x18f15000ea5100, 0x15616002e1060003, 0xe05001ff02002610, 0x200327020006e210, 0x1e6030012f10000, 0x7b3100251050004b, 0x61002f104002c106, 0x5604000da4500, 0x32706002e1020007, 0x616002ca400000e5, 0x18f4000232500, 0x1e240002eb30000, 0x6f42000eb400002f, 0x1001fe050002f05, 0xca25002410500, 0xf4500004000023, 0x1050009703000ba2, 0x5001ab30002b1060, 0x14a300001221000, 0x7a210003e1500124, 0x40027626001ab40, 0x32610002110200, 0x22b4000271000026, 0x6030026203000b20, 0x4002b60600291060, 0x1a260013102001, 0x2101001c504002e2, 0x26002b102001ff05], fw [0x9b50000162100, 0xe7160026706001f, 0xf45002c1050006e3, 0x1002ca200004b500, 0x184040003e40001, 0xfe45002fb4000157, 0x20008a460007a46, 0x6a35002ba5000, 0x64010005a210032, 0x1060012e40000eb5, 0x2b10500156100, 0x20b400009100003, 0x11060004a5100326, 0x1600131030018405, 0x121020007b4100, 0x2e6260018e400021, 0x621002e7060003a4, 0x5003210400016040, 0x291050001606001, 0x85020015a5100266, 0x500010a600006e34, 0x2cb50003110500, 0x2c6160006f410028, 0x1050028203001ce0, 0x50006e3200157160, 0x2c3600017a61003, 0xb5000216060012e, 0x45002f1060006e05], fw [0x261000007b5100, 0xea560006e350008, 0xa060012e10000010, 0x5000ba0600181020, 0x2c7150032105001, 0x4a21003160400142, 0x21001ce25001c405, 0x2e100000da4600, 0x311020003e450002, 0xa400002e05001ce0, 0x1002eb50001c4000, 0x1bb50002ae50000, 0xca26002fa600007a, 0x310018e450020b30, 0xba26002570600, 0x86210007a410032, 0xa400010603002d60, 0x5002cb60001d6260, 0x18f010013a45001, 0x2a34001a102001cf, 0x150006f450007705, 0x65030023a5000, 0x1cf30001ea21002f, 0x1050012f15002d60, 0x40018f050011a520, 0xaa06002e105002, 0x5a50002070600077, 0x30009a560028604], fw [0x2f723000010400, 0x14621000b621001e, 0x6400012f300004a5, 0x460400316060, 0x10a51002cb40001, 0x5a400012e340003f, 0x500211000005221, 0x18e30002a50000, 0xe606001f5000012, 0xf41000fa510025b5, 0x1ce450018a340, 0x12e320024a41003, 0x27160031a50000fb, 0x5000282040007606, 0x1a100001fe3500, 0x1f405001a1030031, 0x706002af50000ba2, 0x100217060012e210, 0x15a450005605002, 0xbb400012f2000046, 0x3002f360002da60, 0x281000012e0500, 0x3f200012f420020, 0xa420001106000870, 0x50006501001aa300, 0x1ff25001d103000, 0x3a40001c40400171, 0x1bb600021221], fw [0x2ca60002770400, 0x11703000c621001c, 0xf250032a310024a5, 0x20012f4500231030, 0x12503002ae20003, 0x16030017b300000e, 0x20000b2060024350, 0x91050018e1500, 0x81060007106000e, 0xa5000061050006f3, 0x40004b510018f420, 0x47020021a21002, 0x3603000470600201, 0x2fb600027616, 0x24626001cf0100, 0x12e310006e010025, 0x6060002400001170, 0x60000e4000081040, 0x71040006103002, 0x62060020102001aa, 0x450031204002c716, 0x14b61001d10400, 0x6e300003105000e, 0xb510025704002af3, 0x13a460012a350, 0x12401002d221001, 0x5a3000005050011a, 0x560021a030002f03], fw [0x26606002010300, 0xd1060001100001d, 0xb300003e01000350, 0x5000b221001fe040, 0x17a510012f40000, 0x5a060012e35001ea, 0x50001d360002d621, 0x8206000c10600, 0x281030030b30002d, 0x260000b106001aa4, 0x15a46002b7030, 0xd104000c705000, 0x56030018e340024a, 0x5000087060004b01, 0x26a03002fa5000, 0x141000002e010023, 0x650001fe03000c10, 0x20032b51001da520, 0x22100000b102002, 0xa400018e3200056, 0x21001aa500008603, 0x157060014a5100, 0xb7050012e20001d, 0x723000a1060000f2, 0x25703001aa210, 0x2c710002f100001, 0xca340012e300006e, 0x20026a040009106], fw [0x1ce300000f3500, 0x1ce3400267240015, 0xb300008a40002af4, 0xb1050030a610, 0x6403001bb30002, 0xf103002fa5200261, 0x40020a450000e35, 0x6e41002e10300, 0xe7100028a030015, 0xa41001aa460022b5, 0x102040024b500, 0x20606002d100001, 0x8f45002820600185, 0x3000a1050006f21, 0x6400002f62600, 0x2410200091020006, 0xf350023102000eb3, 0x15a50000b6060, 0x10a04001ce15000, 0xe10600065050032a, 0x410015b510019a56, 0x8105000710500, 0x2da2100061040020, 0xa510003f45002820, 0x5002d603002c7500, 0xb604002ae30001, 0x8a35000ba05001ff, 0x3500125010000504], 0x28603000fb30]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0x5, 0x10000f400000e35, 0xe200000e3000, 0xf4500005030000, 0xe310000a35000040, 0x10000f300000e340, 0xf410000e32000, 0xe210000f200000e, 0x50000f420000e10, 0xa340000f1500, 0xe4000001020000, 0xe450000f10000040, 0x400001010000e150, 0x4050000502000, 0xf05000040000000, 0xe420000f25, 0xe25000050400, 0x4020000f310000, 0xf3200004030000e4, 0x10000f2100005000, 0x1000000f35000, 0x505000010400001, 0x50000f340000103]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 50 (Sgen 50 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_4 : span (Z 3) 4 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 4 0 = true := h_3_0_4
set_option maxRecDepth 1000000 in
theorem h_4_0_16 : span (Z 4) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_16_7 : span (Z 4) 7 16 = true := by decide +kernel
theorem j_4_0_23 : span (Z 4) 23 0 = true := @span_join (Z 4) 16 0 7 h_4_0_16 h_4_16_7
theorem z_4 : span (Z 4) 23 0 = true := j_4_0_23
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
theorem h_5_176_16 : span (Z 5) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_16 : span (Z 5) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_208_16 : span (Z 5) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_224_16 : span (Z 5) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_16 : span (Z 5) 16 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_256_16 : span (Z 5) 16 256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_272_10 : span (Z 5) 10 272 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_32 : span (Z 5) 32 96 = true := @span_join (Z 5) 16 96 16 h_5_96_16 h_5_112_16
theorem j_5_128_32 : span (Z 5) 32 128 = true := @span_join (Z 5) 16 128 16 h_5_128_16 h_5_144_16
theorem j_5_160_32 : span (Z 5) 32 160 = true := @span_join (Z 5) 16 160 16 h_5_160_16 h_5_176_16
theorem j_5_192_32 : span (Z 5) 32 192 = true := @span_join (Z 5) 16 192 16 h_5_192_16 h_5_208_16
theorem j_5_224_32 : span (Z 5) 32 224 = true := @span_join (Z 5) 16 224 16 h_5_224_16 h_5_240_16
theorem j_5_256_26 : span (Z 5) 26 256 = true := @span_join (Z 5) 16 256 10 h_5_256_16 h_5_272_10
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_64 : span (Z 5) 64 64 = true := @span_join (Z 5) 32 64 32 j_5_64_32 j_5_96_32
theorem j_5_128_64 : span (Z 5) 64 128 = true := @span_join (Z 5) 32 128 32 j_5_128_32 j_5_160_32
theorem j_5_192_64 : span (Z 5) 64 192 = true := @span_join (Z 5) 32 192 32 j_5_192_32 j_5_224_32
theorem j_5_0_128 : span (Z 5) 128 0 = true := @span_join (Z 5) 64 0 64 j_5_0_64 j_5_64_64
theorem j_5_128_128 : span (Z 5) 128 128 = true := @span_join (Z 5) 64 128 64 j_5_128_64 j_5_192_64
theorem j_5_0_256 : span (Z 5) 256 0 = true := @span_join (Z 5) 128 0 128 j_5_0_128 j_5_128_128
theorem j_5_0_282 : span (Z 5) 282 0 = true := @span_join (Z 5) 256 0 26 j_5_0_256 j_5_256_26
theorem z_5 : span (Z 5) 282 0 = true := j_5_0_282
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
theorem h_6_1136_16 : span (Z 6) 16 1136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_16 : span (Z 6) 16 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1168_5 : span (Z 6) 5 1168 = true := by decide +kernel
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
theorem j_6_1120_32 : span (Z 6) 32 1120 = true := @span_join (Z 6) 16 1120 16 h_6_1120_16 h_6_1136_16
theorem j_6_1152_21 : span (Z 6) 21 1152 = true := @span_join (Z 6) 16 1152 5 h_6_1152_16 h_6_1168_5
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
theorem j_6_1088_64 : span (Z 6) 64 1088 = true := @span_join (Z 6) 32 1088 32 j_6_1088_32 j_6_1120_32
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_128 : span (Z 6) 128 768 = true := @span_join (Z 6) 64 768 64 j_6_768_64 j_6_832_64
theorem j_6_896_128 : span (Z 6) 128 896 = true := @span_join (Z 6) 64 896 64 j_6_896_64 j_6_960_64
theorem j_6_1024_128 : span (Z 6) 128 1024 = true := @span_join (Z 6) 64 1024 64 j_6_1024_64 j_6_1088_64
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_768_256 : span (Z 6) 256 768 = true := @span_join (Z 6) 128 768 128 j_6_768_128 j_6_896_128
theorem j_6_1024_149 : span (Z 6) 149 1024 = true := @span_join (Z 6) 128 1024 21 j_6_1024_128 j_6_1152_21
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_512 : span (Z 6) 512 512 = true := @span_join (Z 6) 256 512 256 j_6_512_256 j_6_768_256
theorem j_6_0_1024 : span (Z 6) 1024 0 = true := @span_join (Z 6) 512 0 512 j_6_0_512 j_6_512_512
theorem j_6_0_1173 : span (Z 6) 1173 0 = true := @span_join (Z 6) 1024 0 149 j_6_0_1024 j_6_1024_149
theorem z_6 : span (Z 6) 1173 0 = true := j_6_0_1173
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
theorem h_7_896_2 : span (Z 7) 2 896 = true := by decide +kernel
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
theorem j_7_768_130 : span (Z 7) 130 768 = true := @span_join (Z 7) 128 768 2 j_7_768_128 h_7_896_2
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_386 : span (Z 7) 386 512 = true := @span_join (Z 7) 256 512 130 j_7_512_256 j_7_768_130
theorem j_7_0_898 : span (Z 7) 898 0 = true := @span_join (Z 7) 512 0 386 j_7_0_512 j_7_512_386
theorem z_7 : span (Z 7) 898 0 = true := j_7_0_898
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
  refine prove_base 6 50 9 f6 rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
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
  essential_drop ⟨3, by decide⟩ true fT f6
    (by decide +kernel)
    (rowVec 7 49) (rowVec 7 57) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 7) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94975__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94975__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1991235640753013224862156992135790463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1991235640753013224862156992135790463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94975__k11.upper, PEqualNP.Outside.V_meta_94975__k11.lower⟩
