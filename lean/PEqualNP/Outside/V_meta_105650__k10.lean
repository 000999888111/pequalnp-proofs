import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105650__k10.Frontier

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/- Frontier framework adapted from willakone, open-goat/pequalnp-proofs L_meta_8695, commit 8cd97d3126d2dd1881a2073f04574d2439f6a8ad, Apache-2.0. -/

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

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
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
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''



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

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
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

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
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

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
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

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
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


theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih



theorem simplify_nonot (op : GateOp) (hop : op ≠ GateOp.not) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op ≠ GateOp.not := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp)
  · exact absurd rfl hop
  · simp at hg
  · simp at hg

theorem elim_nonot (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, g.op ≠ GateOp.not) → (∀ g ∈ acc.2, g.op ≠ GateOp.not) →
    ∀ g ∈ (elim n gs acc).2, g.op ≠ GateOp.not := by
  induction gs with
  | nil => intro acc _ h; exact h
  | cons g gs ih =>
    intro acc hg h
    apply ih (elimStep n acc g) (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_nonot _ (hg g List.mem_cons_self) _ _ g' (by simpa using h1)

theorem exists_clean_m (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (h : ∃ C : Circuit, FanInTwo C ∧ (∀ g ∈ C.gates, g.op ≠ GateOp.not) ∧ C.size ≤ s ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ gs o, CleanL n gs ∧ (∀ (p : ℕ) (g : Gate), gs[p]? = some g → g.op ≠ GateOp.not) ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hC, hsz, hev⟩ := h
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
    refine ⟨acc.2, j, hcl, fun p g hp => elim_nonot n C.gates (initId n, []) hC (fun _ h => by simp at h) g (List.mem_of_getElem? hp), hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

open Classical in
theorem run_live_m (n : ℕ) (inv : BFn n → BFn n) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (hm : ∀ (p : ℕ) (g : Gate), gs[p]? = some g → g.op ≠ GateOp.not) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run inv meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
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
          val gs n (n + p) = (if neg then inv (val gs n j) else val gs n j) →
          Run inv meetF joinF (val gs n o) (d' + 1)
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
      · exact absurd hop (hm p g hg)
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

theorem exists_run_m {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : ∃ C : Circuit, FanInTwo C ∧ (∀ g ∈ C.gates, g.op ≠ GateOp.not) ∧ C.size ≤ s ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (fun a => a) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hm, hlen, ho, hev⟩ := exists_clean_m n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live_m n (fun a => a) gs o hcl hm ho gs.length 0 (by omega)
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




theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩


def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)


def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)


def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen


def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩


def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr



def idx5 (x : Fin 5 → Bool) : ℕ :=
  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +
    (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0)

theorem sum_eq (x : Fin 5 → Bool) : (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) = idx5 x := by
  rw [Fin.sum_univ_five]; rfl


theorem one_le {n : ℕ} (f : BFn n) (hf : f (fun _ => false) = true) :
    ∀ s, HasCircuitSize n f s → 1 ≤ s := by
  intro s hs
  obtain ⟨C, _, hle, hC⟩ := hs
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · exfalso
    have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hle)
    have h1 := hC (fun _ => false)
    rw [hf] at h1
    have e : C.eval (List.ofFn fun _ : Fin n => false) = false := by
      unfold Circuit.eval Circuit.wires
      rw [hg, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      split <;> rfl
    rw [e] at h1
    exact Bool.false_ne_true h1
  · exact hpos


def zv0 : ℕ := 18446744069414584320
def zv1 : ℕ := 18446462603027742720
def zv2 : ℕ := 18374966859414961920
def zv3 : ℕ := 14757395258967641292
def zv4 : ℕ := 17361641481138401520
def zv5 : ℕ := 12297829382473034410
def zv6 : ℕ := 11574427654092267680
def zv7 : ℕ := 17361641479790960800
def zv8 : ℕ := 18446744072277895850
def zv9 : ℕ := 12297641735351828480
def zv10 : ℕ := 12249977906276641280
def zv11 : ℕ := 17216961135462248174
def zv12 : ℕ := 18446727512315658240
def zv13 : ℕ := 18446727516610621680
def zv14 : ℕ := 17361641477096079360
def zv15 : ℕ := 14699973487531969536
def zv16 : ℕ := 281470681808895
def zv17 : ℕ := 17348130476094714048
def zv18 : ℕ := 4294967295
def zv19 : ℕ := 71777214294589695
def zv20 : ℕ := 3689348814741910323
def zv21 : ℕ := 17294086455919964160
def zv22 : ℕ := 18446462603011031040
def zv23 : ℕ := 1085102592571150095
def zv24 : ℕ := 18432388630850633676
def zv25 : ℕ := 18446744072850558156
def zv26 : ℕ := 14757382013288497344
def zv27 : ℕ := 14757170082422194176
def zv28 : ℕ := 18446744073692839680
def zv29 : ℕ := 18446727310116651008
def zv30 : ℕ := 18374686483949813760
def zv31 : ℕ := 18374950366740541440
def zv32 : ℕ := 14757395258954271744
def zv33 : ℕ := 18158790778715962368
def zv34 : ℕ := 18432388629994982604
def zv35 : ℕ := 18432388630837264128
def zv36 : ℕ := 18446462598732840960
def zv37 : ℕ := 18446742978476179200
def zv38 : ℕ := 18229710309516177648
def zv39 : ℕ := 18446687778714209484
def zv40 : ℕ := 6148914691236517205
def zv41 : ℕ := 13889313184910721216
def zv42 : ℕ := 18374966855136706560
def zv43 : ℕ := 18229723555195321596
def zv44 : ℕ := 14757395255531667456
def zv45 : ℕ := 14757395258967588864
def zv46 : ℕ := 18374966859414896640
def zv47 : ℕ := 18446727516357980400
def zv48 : ℕ := 17361376567555522560
def zv49 : ℕ := 18446687779573189836
def zv50 : ℕ := 17063273453090303180
def zv51 : ℕ := 17072280789786094828
def zv52 : ℕ := 17361641481122672640
def zv53 : ℕ := 17361641481138339840
def zv54 : ℕ := 18446742978492890880
def zv55 : ℕ := 18446744073456906480
def zv56 : ℕ := 17072245467975044300
def zv57 : ℕ := 14754017507706719424
def zv58 : ℕ := 18374966859129744896
def zv59 : ℕ := 18446462602741415936
def zv60 : ℕ := 18446744073709486080
def zv61 : ℕ := 11574251045037015040
def zv62 : ℕ := 17149969068787297792
def zv63 : ℕ := 11529390970613309440
def zv64 : ℕ := 18374966857988876800
def zv65 : ℕ := 17361641480868913376
def zv66 : ℕ := 17207390840222969548
def zv67 : ℕ := 17216923606038006988
def zv68 : ℕ := 18442521884633399280
def zv69 : ℕ := 18446744073423220462
def zv70 : ℕ := 16204198715729174752
def zv71 : ℕ := 18446744072109465760
def zv72 : ℕ := 12297829379609722880
def zv73 : ℕ := 18085043209519168250
def zv74 : ℕ := 18422818335611355050
def zv75 : ℕ := 18446650250148948650
def zv76 : ℕ := 12153149036796881064
def zv77 : ℕ := 9838263505978427528
def zv78 : ℕ := 11574515958619894000
def zv79 : ℕ := 12297829382304604320
def zv80 : ℕ := 12297818344407081120
def zv81 : ℕ := 12297829382461893120
def zv82 : ℕ := 12297829382472990720
def zv83 : ℕ := 18446462601596108800
def zv84 : ℕ := 18446650248717314730
def zv85 : ℕ := 17361641479780474880
def zv86 : ℕ := 17361641479790919680
def zv87 : ℕ := 12297923206033637375
def zv88 : ℕ := 12249790989299875840
def zv89 : ℕ := 18085032171453214960
def zv90 : ℕ := 2863311530
def zv91 : ℕ := 2459565876494606882
def zv92 : ℕ := 12288259087233755784
def zv93 : ℕ := 12295014589755599520
def zv94 : ℕ := 12321755120571230975
def zv95 : ℕ := 12659530246663417775
def zv96 : ℕ := 17216698429492559872
def zv97 : ℕ := 17216886076613765802
def zv98 : ℕ := 17216961134316923562
def zv99 : ℕ := 18446744072266754560
def zv100 : ℕ := 18446744072277852160
def zv101 : ℕ := 18085043208171727530
def zv102 : ℕ := 18422818334185269930
def zv103 : ℕ := 17348130476082130944
def zv104 : ℕ := 1431655765
def zv105 : ℕ := 12297791853048793224
def zv106 : ℕ := 12297828652328593920
def zv107 : ℕ := 16927600444109941482
def zv108 : ℕ := 17197820544983690922
def zv109 : ℕ := 17005851681654631424
def zv110 : ℕ := 12297818344238653600
def zv111 : ℕ := 18158777584576425984
def zv112 : ℕ := 14757395258963184776
def zv113 : ℕ := 14757395258967623816
def zv114 : ℕ := 18374966859414940160
def zv115 : ℕ := 18446462603022172160
def zv116 : ℕ := 18216212550151634124
def zv117 : ℕ := 5787213827046133840
def zv118 : ℕ := 6124988953138320640
def zv119 : ℕ := 6148820867675914240
def zv120 : ℕ := 14757395257822316680
def zv121 : ℕ := 18446744073625336570
def zv122 : ℕ := 18446744073703980970
def zv123 : ℕ := 18446744073709529770
def zv124 : ℕ := 18446744070846240085
def zv125 : ℕ := 15987178197214944733
def zv126 : ℕ := 1229782938247303441
def zv127 : ℕ := 6149102338357723135
def zv128 : ℕ := 6196766167432910335
def zv129 : ℕ := 6872316419617283935
def L_ : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
def M_ : ℕ := 18446744073709551615
def Y_ : ℕ := zv29
def XS_ : List ℕ := [zv5,zv3,zv4,zv2,zv1,zv0]
def PD_ : List (ℕ × ℕ) := [(1,9485871480832),(2,14228538785792),(4,17372651978752),(8,16699586510848),(16,16763739761664),(32,335540416)]
def PM_ : List (ℕ × ℕ) := [(0,zv29),(1,zv29),(2,zv29),(3,zv29),(4,zv29),(5,zv29),(6,zv29),(7,zv29),(8,zv29),(9,zv29),(10,zv29),(11,zv29),(12,zv29),(13,zv29),(14,zv29),(15,zv29),(16,zv29),(17,zv29),(18,zv29),(19,zv29),(20,zv29),(21,zv29),(22,zv29),(23,zv29),(24,zv29),(25,zv29),(28,zv29),(32,zv29),(33,zv29),(34,zv29),(35,zv29),(36,zv29),(37,zv29),(40,zv29),(41,zv29),(42,zv29),(43,zv29)]
def G_ : List (List ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [3,zv109,zv17,zv1,zv0] BT.lf) [3,zv50,zv2,zv1,zv12] (BT.nd BT.lf [3,zv56,zv2,zv1,zv12] BT.lf)) [4,zv63,zv3,zv2,zv1,zv12] (BT.nd (BT.nd BT.lf [4,11529479962335703280,zv3,zv2,zv1,zv0] BT.lf) [4,zv61,zv3,zv2,zv1,zv12] BT.lf)) [4,zv6,zv26,zv31,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv6,zv26,zv2,zv1,zv12] BT.lf) [4,zv6,zv3,zv31,zv1,zv12] (BT.nd BT.lf [4,zv6,zv3,zv2,zv1,zv12] BT.lf)) [4,11574515958619873440,zv3,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv78,zv3,zv2,zv1,zv0] BT.lf) [4,11597033956761989360,zv3,zv2,zv1,zv0] BT.lf))) [4,zv76,zv3,zv2,zv1,zv12] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv10,zv15,zv17,zv1,zv0] BT.lf) [4,zv110,zv3,zv2,zv1,zv12] (BT.nd BT.lf [4,zv79,zv3,zv2,zv1,zv12] BT.lf)) [4,zv5,zv15,zv103,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv5,zv26,zv111,zv1,zv0] BT.lf) [4,zv5,zv32,zv103,zv1,zv0] BT.lf)) [4,zv5,zv3,zv17,zv22,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv5,zv3,zv33,zv1,zv12] BT.lf) [4,zv5,zv4,zv34,zv22,zv0] BT.lf) [4,14754017507702525056,zv7,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv57,zv7,zv2,zv1,zv0] BT.lf) [4,14757382013288480896,zv7,zv2,zv1,zv0] BT.lf)))) [4,zv26,zv7,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv32,zv7,zv2,zv1,zv0] BT.lf) [4,zv32,zv4,zv64,zv1,zv0] (BT.nd BT.lf [4,zv112,zv7,zv2,zv1,zv0] BT.lf)) [4,zv45,zv7,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv113,zv7,zv2,zv1,zv0] BT.lf) [4,zv3,zv70,zv31,zv1,zv0] BT.lf)) [4,zv3,zv70,zv2,zv1,zv12] (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,16204216376634700016,zv2,zv1,zv0] BT.lf) [4,zv3,zv51,zv2,zv1,zv12] BT.lf) [4,zv3,zv62,zv17,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,17149987760484974336,zv4,zv1,zv0] BT.lf) [4,zv3,17348130474748321920,zv2,zv1,zv0] BT.lf))) [4,zv3,17348130475826274496,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,17357137811444113568,zv2,zv1,zv0] BT.lf) [4,zv3,17357137812522066144,zv2,zv1,zv0] (BT.nd BT.lf [4,zv3,zv14,zv2,zv1,18446744072098979840] BT.lf)) [4,zv3,17361641477635055648,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,17361641479780433920,zv2,zv1,zv0] BT.lf) [4,zv3,zv85,zv2,zv1,zv0] BT.lf)) [4,zv3,17361641479788863616,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv86,zv2,zv1,zv0] BT.lf) [4,zv3,17361641479790952576,zv2,zv1,zv0] BT.lf) [4,zv3,17361641479790960640,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,zv7,18158790778447522816,zv1,zv0] BT.lf) [4,zv3,zv7,zv33,zv1,zv0] BT.lf))))) [4,zv3,zv7,18374950366740520960,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv7,zv31,zv1,zv0] BT.lf) [4,zv3,zv7,zv58,zv1,zv0] (BT.nd BT.lf [4,zv3,zv7,zv46,zv1,zv0] BT.lf)) [4,zv3,zv7,zv114,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,zv7,zv2,zv59,zv0] BT.lf) [4,zv3,zv7,zv2,zv22,zv0] BT.lf)) [4,zv3,zv7,zv2,zv115,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv7,zv2,zv1,zv12] BT.lf) [4,zv3,zv7,zv2,zv1,zv0] (BT.nd BT.lf [4,zv3,zv7,zv35,zv1,zv0] BT.lf)) [4,zv3,zv7,zv1,zv37,zv0] (BT.nd (BT.nd BT.lf [4,zv3,17361641479790981360,zv2,zv1,zv0] BT.lf) [4,zv3,17361641479796203760,zv2,zv1,zv0] BT.lf))) [4,zv3,17361641480854233088,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,17361641480864719008,zv2,zv1,zv0] BT.lf) [4,zv3,17361641480866816192,zv2,zv1,zv0] (BT.nd BT.lf [4,zv3,17361641480868855808,zv2,zv1,zv0] BT.lf)) [4,zv3,17361641480868896928,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,17361641480868905152,zv2,zv1,zv0] BT.lf) [4,zv3,zv65,zv58,zv1,zv0] BT.lf)) [4,zv3,zv65,zv2,zv59,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv65,zv2,zv1,zv0] BT.lf) [4,zv3,zv4,18158790778447522816,zv1,zv0] BT.lf) [4,zv3,zv4,18302908165580189184,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,zv4,zv64,zv22,zv0] BT.lf) [4,zv3,zv4,18374966859096189952,zv1,zv0] BT.lf)))) [4,zv3,zv4,18374966859129683968,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv4,18374966859129727488,zv1,zv0] BT.lf) [4,zv3,zv4,18374966859129736192,zv1,zv0] (BT.nd BT.lf [4,zv3,zv4,zv58,zv59,zv0] BT.lf)) [4,zv3,zv4,zv58,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv3,zv4,zv2,18446462602707730432,zv0] BT.lf) [4,zv3,zv4,zv2,18446462602725818368,zv0] BT.lf)) [4,zv3,zv4,zv2,18446462602736959488,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv4,zv2,18446462602739187712,zv0] BT.lf) [4,zv3,zv4,zv2,zv59,zv0] BT.lf) [4,zv3,zv4,zv2,zv1,18446744072098938880] (BT.nd (BT.nd BT.lf [4,zv3,18229710308101365920,zv2,zv1,zv0] BT.lf) [4,zv3,18229710309246673056,zv2,zv1,zv0] BT.lf))) [4,zv3,zv2,zv1,zv12,18446727515010539680] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv3,zv2,zv1,zv12,zv71] BT.lf) [4,zv3,zv2,zv1,18446727515010539680,zv0] (BT.nd BT.lf [4,14757395259506617580,zv4,zv2,zv1,zv0] BT.lf)) [4,zv109,zv4,zv24,zv1,zv0] (BT.nd (BT.nd BT.lf [4,17063238268718206156,zv4,zv2,zv1,zv0] BT.lf) [4,zv50,zv17,zv2,zv1,zv0] BT.lf)) [4,zv50,zv14,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv50,zv4,zv33,zv1,zv0] BT.lf) [4,zv50,zv4,zv2,zv1,zv0] BT.lf) [4,zv50,zv2,zv1,zv13,zv0] (BT.nd (BT.nd BT.lf [4,zv56,zv14,zv2,zv1,zv0] BT.lf) [4,zv56,zv4,zv2,zv1,zv0] BT.lf)))))) [4,zv56,zv89,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv56,zv2,zv1,zv13,zv0] BT.lf) [4,17072280652347141324,zv4,zv2,zv1,zv0] (BT.nd BT.lf [4,zv51,zv17,zv2,zv1,zv0] BT.lf)) [4,zv51,zv4,zv35,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv62,zv4,zv116,zv1,zv0] BT.lf) [4,zv62,zv4,zv34,zv1,zv0] BT.lf)) [4,17207390840189414604,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv66,zv4,zv33,zv1,zv0] BT.lf) [4,zv66,zv38,zv2,zv1,zv0] (BT.nd BT.lf [4,17216923606004321484,zv4,zv2,zv1,zv0] BT.lf)) [4,zv67,zv4,zv33,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv67,zv38,zv2,zv1,zv0] BT.lf) [4,17357137812522066144,zv2,zv34,zv1,zv0] BT.lf))) [4,zv7,18216212549883194572,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,zv7,18229670572209261772,zv2,zv1,zv0] BT.lf) [4,zv7,zv2,zv34,zv1,zv0] (BT.nd BT.lf [4,zv7,zv2,zv1,zv39,zv0] BT.lf)) [4,zv4,18216212549883194572,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [4,zv4,18229670572209261772,zv2,zv1,zv0] BT.lf) [4,zv4,zv58,zv34,zv1,zv0] BT.lf)) [4,zv4,zv2,18432388630531861708,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [4,zv4,zv2,zv59,zv39,zv0] BT.lf) [4,zv4,zv2,zv1,18446687779253177548,zv0] BT.lf) [5,572662306,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv104,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,2694881440,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [5,2852170240,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2863267840,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv90,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,4008636142,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,zv18,zv3,zv7,zv2,zv1] (BT.nd (BT.nd BT.lf [5,zv18,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,187649984473770,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,225179981368524,zv5,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,264913582878960,zv6,zv3,zv2,zv1,zv0] BT.lf) [5,264917625139440,zv5,zv3,zv2,zv1,zv0] BT.lf) [5,280379743338240,zv5,zv3,zv4,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv16,zv78,zv3,zv2,zv1,zv0] BT.lf) [5,zv16,zv78,zv3,zv2,zv0] BT.lf))) [5,zv16,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv16,zv3,zv7,zv2,zv0] BT.lf) [5,47851479048563370,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,57421774858276044,zv5,zv4,zv2,zv1,zv0] BT.lf)) [5,zv19,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv19,zv3,zv7,zv1,zv0] BT.lf) [5,723401731075648170,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,zv23,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,1085102593918590815,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,1085102593918590815,zv3,zv2,zv1,zv0] BT.lf) [5,2314885530818453536,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,2449995581255328256,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,2459528347070365696,zv3,zv4,zv2,zv1,zv0] BT.lf))))) [5,zv91,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2459565878785256106,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,2459715994191571626,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,2497847057451721386,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,3038287259199220266,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,3472540227093983472,zv5,zv3,zv2,zv1,zv0] BT.lf) [5,3674993375305596672,zv5,zv3,zv4,zv1,zv0] BT.lf)) [5,3689348814455579170,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv20,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,zv20,zv7,zv2,zv1,zv0] (BT.nd BT.lf [5,zv117,zv6,zv3,zv2,zv1,zv0] BT.lf)) [5,zv118,zv10,zv3,zv4,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv119,zv9,zv3,zv4,zv2,zv0] BT.lf) [5,zv40,zv3,zv7,zv2,zv1,zv0] BT.lf))) [5,zv77,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,9838263506551089834,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,11529215048752824320,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv63,zv3,zv14,zv2,zv1,zv0] BT.lf)) [5,zv63,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv63,zv3,zv2,zv1,zv13,zv0] BT.lf) [5,zv63,zv50,zv4,zv2,zv1,zv0] BT.lf)) [5,11565420317396476032,zv3,zv17,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,11565420317396476032,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv61,zv3,zv14,zv2,zv1,zv0] BT.lf) [5,zv61,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv61,zv3,zv89,zv2,zv1,zv0] BT.lf) [5,zv61,zv3,zv2,zv1,zv13,zv0] BT.lf)))) [5,zv61,zv56,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,11574392332281217152,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,11574426966897500160,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,11574427654081781760,zv3,zv52,zv2,zv1,zv0] BT.lf)) [5,11574427654081781760,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,11574427654092226560,zv3,zv53,zv2,zv1,zv0] BT.lf) [5,11574427654092226560,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,zv6,zv5,zv3,zv2,zv1,zv12] (BT.nd (BT.nd (BT.nd BT.lf [5,zv6,zv57,zv4,zv2,zv1,zv0] BT.lf) [5,zv6,zv26,zv4,zv2,zv1,zv0] BT.lf) [5,zv6,zv26,zv2,zv1,zv13,zv0] (BT.nd (BT.nd BT.lf [5,zv6,zv32,zv4,zv2,zv1,zv0] BT.lf) [5,zv6,zv45,zv4,zv2,zv1,zv0] BT.lf))) [5,zv6,zv3,zv17,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv14,zv2,zv36,zv1] BT.lf) [5,zv6,zv3,zv14,zv2,zv1,zv0] (BT.nd BT.lf [5,zv6,zv3,zv7,zv2,zv1,zv0] BT.lf)) [5,zv6,zv3,17361641480329937088,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv52,zv2,zv1,zv0] BT.lf) [5,zv6,zv3,zv53,zv2,zv1,zv0] BT.lf)) [5,zv6,zv3,zv4,zv33,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv4,zv31,zv1,zv0] BT.lf) [5,zv6,zv3,zv4,zv46,zv1,zv0] BT.lf) [5,zv6,zv3,zv4,zv2,zv22,zv0] (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv4,zv2,zv1,zv12] BT.lf) [5,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf))))))) [5,zv6,zv3,zv4,zv35,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv4,zv1,zv37,zv0] BT.lf) [5,zv6,zv3,17361641481391046655,zv2,zv1,zv0] (BT.nd BT.lf [5,zv6,zv3,zv89,zv2,zv1,zv0] BT.lf)) [5,zv6,zv3,zv38,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv31,zv1,zv13,zv0] BT.lf) [5,zv6,zv3,zv2,18442505391958978800,zv1,zv0] BT.lf)) [5,zv6,zv3,zv2,zv1,zv12] (BT.nd (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv2,zv1,zv12,zv13] BT.lf) [5,zv6,zv3,zv2,zv1,zv12,zv0] (BT.nd BT.lf [5,zv6,zv3,zv2,zv1,zv47,zv0] BT.lf)) [5,zv6,zv3,zv2,zv1,18446727516610560000,zv0] (BT.nd (BT.nd BT.lf [5,zv6,zv3,zv2,zv1,zv13,zv0] BT.lf) [5,zv6,zv50,zv4,zv2,zv1,zv0] BT.lf))) [5,zv6,zv56,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv6,zv4,zv2,zv34,zv1,zv0] BT.lf) [5,zv6,zv4,zv2,zv1,zv39,zv0] (BT.nd BT.lf [5,11574427654260697770,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,11574438692158220970,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv78,zv5,zv3,zv2,zv1,zv0] BT.lf) [5,zv78,zv87,zv3,zv2,zv1,zv0] BT.lf)) [5,zv78,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv78,zv3,zv2,zv1,zv0] BT.lf) [5,11574532515718823935,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,11577242446809702570,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,11596945995831746800,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,11601168184907899135,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [5,11719107999768421026,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12105860519143974912,zv3,zv4,zv33,zv1,zv0] BT.lf) [5,12105860519143974912,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12144141700101089416,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12150897202622933152,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12152963597288865792,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12153113714985830536,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12153140206344118432,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12153140206344118432,zv3,zv38,zv2,zv1,zv0] BT.lf) [5,12153149036662136992,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv76,zv3,zv14,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv76,zv3,zv4,zv33,zv1,zv0] BT.lf) [5,zv76,zv3,zv4,zv2,zv1,zv0] BT.lf))) [5,zv76,zv3,zv2,zv1,zv13,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv88,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12249940522881288192,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12249966911160360960,zv3,zv4,zv31,zv1,zv0] BT.lf)) [5,12249966911160360960,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12249977906108866560,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12249977906276597760,zv3,zv4,zv46,zv1,zv0] BT.lf)) [5,12249977906276597760,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv10,zv15,zv4,zv24,zv1,zv0] BT.lf) [5,zv10,zv57,zv4,zv2,zv1,zv0] BT.lf) [5,zv10,zv26,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv10,zv32,zv4,zv2,zv1,zv0] BT.lf) [5,zv10,zv45,zv4,zv2,zv1,zv0] BT.lf))))) [5,zv10,zv3,zv17,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv10,zv3,zv85,zv2,zv1,zv0] BT.lf) [5,zv10,zv3,zv7,zv2,zv1,zv0] (BT.nd BT.lf [5,zv10,zv3,zv52,zv2,zv1,zv0] BT.lf)) [5,zv10,zv3,zv53,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv10,zv3,zv4,zv33,zv1,zv0] BT.lf) [5,zv10,zv3,zv4,zv31,zv1,zv0] BT.lf)) [5,zv10,zv3,zv4,18374966858559310848,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv10,zv3,zv4,zv46,zv1,zv0] BT.lf) [5,zv10,zv3,zv4,zv2,zv22,zv0] (BT.nd BT.lf [5,zv10,zv3,zv4,zv2,zv1,zv12] BT.lf)) [5,zv10,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv10,zv3,zv4,zv35,zv1,zv0] BT.lf) [5,zv10,zv3,zv4,zv1,zv37,zv0] BT.lf))) [5,zv10,zv3,zv38,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv10,zv3,zv2,zv1,zv47,zv0] BT.lf) [5,zv10,zv50,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv10,17207390839652535500,zv4,zv2,zv1,zv0] BT.lf)) [5,zv10,zv4,zv2,zv34,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv10,zv4,zv2,zv1,zv39,zv0] BT.lf) [5,12249977906287782570,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12249978636421081770,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12250071364765024000,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12250072459981684735,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12252792698994076170,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12259548201515919906,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12286007253059807872,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [5,12288071586141437952,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12288221703838402696,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12288258503118203392,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12288259087224842752,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12288259087224842752,zv3,zv4,zv35,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv92,zv3,zv17,zv2,zv1,zv0] BT.lf) [5,zv92,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12294826985584066560,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12295003594639319200,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12295013902560832000,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12295014589587824800,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12295014589745113600,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv93,zv57,zv4,zv2,zv1,zv0] BT.lf))) [5,zv93,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297266423929547432,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297641735183400960,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12297641735340687360,zv3,zv4,zv2,zv22,zv0] BT.lf)) [5,12297641735340687360,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv9,zv57,zv4,zv2,zv1,zv0] BT.lf) [5,zv9,zv26,zv4,zv2,zv1,zv0] BT.lf)) [5,zv9,zv32,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv9,zv45,zv4,zv2,zv1,zv0] BT.lf) [5,zv9,zv3,zv17,zv2,zv1,zv0] BT.lf) [5,zv9,zv3,zv86,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv9,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,zv9,zv3,zv52,zv2,zv1,zv0] BT.lf)))))) [5,zv9,zv3,zv53,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv9,zv3,zv4,zv33,zv1,zv0] BT.lf) [5,zv9,zv3,zv4,zv31,zv1,zv0] (BT.nd BT.lf [5,zv9,zv3,zv4,zv46,zv1,zv0] BT.lf)) [5,zv9,zv3,zv4,zv2,18446462602168762368,zv0] (BT.nd (BT.nd BT.lf [5,zv9,zv3,zv4,zv2,zv22,zv0] BT.lf) [5,zv9,zv3,zv4,zv2,zv1,zv12] BT.lf)) [5,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv9,zv3,zv4,18422817605455773440,zv1,zv0] BT.lf) [5,zv9,zv3,zv4,zv35,zv1,zv0] (BT.nd BT.lf [5,zv9,zv3,zv4,zv1,zv37,zv0] BT.lf)) [5,zv9,zv3,17940354033390252272,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv9,zv3,18085032171284787440,zv2,zv1,zv0] BT.lf) [5,zv9,zv3,zv38,zv2,zv1,zv0] BT.lf))) [5,zv9,zv3,zv2,zv1,zv47,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv9,zv56,zv4,zv2,zv1,zv0] BT.lf) [5,zv9,17216923605465353420,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv9,zv4,zv2,zv34,zv1,zv0] BT.lf)) [5,zv9,zv4,zv2,zv1,zv39,zv0] (BT.nd (BT.nd BT.lf [5,12297641735351872170,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297642465496268970,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12297652773417781770,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12297679264776069666,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297783022596030592,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297791268933240832,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12297791853048758272,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv105,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [5,12297817657212313600,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv110,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv110,zv3,zv2,zv1,zv47,zv0] (BT.nd BT.lf [5,12297818344407040000,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,zv80,zv26,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv80,zv3,zv4,zv31,zv1,zv0] BT.lf) [5,zv80,zv3,zv4,zv2,zv1,zv12] BT.lf)) [5,zv80,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12297827174859843752,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297828652317452800,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297828652317452800,zv3,zv4,zv1,zv37,zv0] (BT.nd (BT.nd BT.lf [5,12297828652328550400,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv106,zv3,zv4,zv2,zv1,zv0] BT.lf))) [5,12297829236444146312,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829339523361440,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv72,zv3,zv7,zv2,zv1,zv0] (BT.nd BT.lf [5,12297829380182385186,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12297829382294118400,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12297829382304563200,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,zv79,zv3,zv14,zv2,zv1,zv0] BT.lf)) [5,zv79,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv79,zv3,zv2,zv1,zv13,zv0] BT.lf) [5,12297829382439348392,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297829382461849600,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv81,zv32,zv4,zv2,zv1,zv0] BT.lf) [5,zv81,zv3,zv52,zv2,zv1,zv0] BT.lf))))) [5,zv81,zv3,zv4,zv2,zv22,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv81,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297829382470806152,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12297829382472379040,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,zv82,zv45,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv82,zv3,zv53,zv2,zv1,zv0] BT.lf) [5,zv82,zv3,zv4,zv46,zv1,zv0] BT.lf)) [5,zv82,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473025672,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297829382473031840,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297829382473034240,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv41,zv15,zv21,zv1,zv0] BT.lf) [5,zv5,13889313185112837324,zv4,zv2,zv1,zv0] BT.lf))) [5,zv5,zv15,zv17,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv15,zv17,zv1,zv0] BT.lf) [5,zv5,zv15,zv4,zv35,zv1,zv0] (BT.nd BT.lf [5,zv5,14699974363705298124,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,14754004313567183040,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,14754017507694136320,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,zv57,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,14756269341880667336,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv27,zv17,zv2,zv1,zv0] BT.lf) [5,zv5,zv27,zv4,zv35,zv1,zv0] BT.lf) [5,zv5,14757170958595522764,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,14757382013288448000,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,zv26,zv21,zv2,zv1,zv0] BT.lf)))) [5,zv5,zv26,zv4,zv31,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv26,zv4,zv2,zv1,zv12] BT.lf) [5,zv5,zv26,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv5,zv26,zv38,zv2,zv1,zv0] BT.lf)) [5,zv5,14757390843741259976,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,14757395207428033728,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,14757395258954219520,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,zv32,zv21,zv4,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv32,zv52,zv2,zv1,zv0] BT.lf) [5,zv5,zv32,zv4,zv2,zv22,zv0] BT.lf) [5,zv5,zv32,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv32,zv4,zv35,zv1,zv0] BT.lf) [5,zv5,zv112,zv4,zv2,zv1,zv0] BT.lf))) [5,zv5,14757395258966854848,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv45,zv53,zv2,zv1,zv0] BT.lf) [5,zv5,zv45,zv4,zv46,zv1,zv0] (BT.nd BT.lf [5,zv5,zv45,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,zv113,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,14757395258967638208,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,14757395258967641088,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,zv3,zv21,zv4,zv22,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv21,zv2,zv1,zv12] BT.lf) [5,zv5,zv3,17294086456171626240,zv4,zv1,zv0] BT.lf) [5,zv5,zv3,17294087486712115440,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv103,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,zv103,zv35,zv1,zv0] BT.lf)))))))) [5,zv5,zv3,zv17,zv30,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv17,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,zv17,zv1,zv0,zv28] (BT.nd BT.lf [5,zv5,zv3,17357137812790505696,zv2,zv1,zv0] BT.lf)) [5,zv5,zv3,zv48,zv2,zv1,zv12] (BT.nd (BT.nd BT.lf [5,zv5,zv3,17361641274979971264,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,zv14,zv33,zv1,zv0] BT.lf)) [5,zv5,zv3,17361641477904543792,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv85,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,zv86,zv2,zv1,zv0] (BT.nd BT.lf [5,zv5,zv3,zv7,zv2,zv1,zv0] BT.lf)) [5,zv5,zv3,zv65,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,17361641481122611200,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,zv52,zv2,zv22,zv0] BT.lf))) [5,zv5,zv3,zv52,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,17361641481133158560,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,17361641481135255744,zv2,zv1,zv0] (BT.nd BT.lf [5,zv5,zv3,zv53,zv46,zv1,zv0] BT.lf)) [5,zv5,zv3,zv53,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,17361641481138380960,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,17361641481138389184,zv2,zv1,zv0] BT.lf)) [5,zv5,zv3,17361641481138401280,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv111,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,zv33,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,18302908165848628736,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv30,18446726485818470400,zv0] BT.lf) [5,zv5,zv3,zv4,18374742559042843392,zv1,zv0] BT.lf)))) [5,zv5,zv3,zv4,18374950366740480000,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv31,zv1,zv12] BT.lf) [5,zv5,zv3,zv4,zv31,zv1,zv0] (BT.nd BT.lf [5,zv5,zv3,zv4,18374961361856821760,zv1,zv0] BT.lf)) [5,zv5,zv3,zv4,18374963560880077824,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv42,zv22,zv0] BT.lf) [5,zv5,zv3,zv4,zv58,zv1,zv0] BT.lf)) [5,zv5,zv3,zv4,18374966859364629504,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv46,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,zv114,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,18374966859414948864,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,18374966859414958080,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,zv2,zv59,zv0] BT.lf))) [5,zv5,zv3,zv4,zv2,18446462602977214464,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv2,zv22,zv0] BT.lf) [5,zv5,zv3,zv4,zv2,zv115,zv0] (BT.nd BT.lf [5,zv5,zv3,zv4,zv2,18446462603024400384,zv0] BT.lf)) [5,zv5,zv3,zv4,zv2,18446462603026759680,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv2,zv1,zv12] BT.lf) [5,zv5,zv3,zv4,zv2,zv1,18446738550381608960] BT.lf)) [5,zv5,zv3,zv4,zv2,zv1,18446740757994799104] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv2,zv1,18446743850371252224] BT.lf) [5,zv5,zv3,zv4,zv2,zv1,18446744004990074880] BT.lf) [5,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv2,zv1,18446744069414588175] BT.lf) [5,zv5,zv3,zv4,zv2,zv1,18446744072837136384] BT.lf))))) [5,zv5,zv3,zv4,zv2,18446462603027742975,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv2,18446674533893996544,zv0] BT.lf) [5,zv5,zv3,zv4,zv2,18446726485818408960,zv0] (BT.nd BT.lf [5,zv5,zv3,zv4,18374966859414962175,zv1,zv0] BT.lf)) [5,zv5,zv3,zv4,18374966923839471375,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,18374967735588290508,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,18375811297230192387,zv1,zv0] BT.lf)) [5,zv5,zv3,zv4,18379189048490131200,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,18413248040363163392,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,18422817605455773440,zv1,zv0] (BT.nd BT.lf [5,zv5,zv3,zv4,18429010879577128704,zv1,zv0] BT.lf)) [5,zv5,zv3,zv4,18432387754663935744,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv35,zv1,zv0] BT.lf) [5,zv5,zv3,zv4,zv24,zv22,zv0] BT.lf))) [5,zv5,zv3,zv4,18442520853825519360,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv4,zv22,zv37,zv0] BT.lf) [5,zv5,zv3,zv4,zv22,zv54,zv0] (BT.nd BT.lf [5,zv5,zv3,zv4,zv1,zv37,zv0] BT.lf)) [5,zv5,zv3,zv4,zv1,18446743854649507584,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,17361641481138405375,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,17361641481139384575,zv2,zv1,zv0] BT.lf)) [5,zv5,zv3,17361641481222616565,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,17361641481340517628,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,17362485918953631987,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,17365863605790044400,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,17723336826295808240,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,17940354033390252272,zv2,zv1,zv0] BT.lf)))) [5,zv5,zv3,18085032171284787440,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv111,zv38,zv1,zv0] BT.lf) [5,zv5,zv3,zv33,zv1,zv13,zv0] (BT.nd BT.lf [5,zv5,zv3,18226332609794863344,zv2,zv1,zv0] BT.lf)) [5,zv5,zv3,18229710309314064624,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv38,zv2,zv1,zv0] BT.lf) [5,zv5,zv3,zv43,zv2,zv1,zv12] BT.lf)) [5,zv5,zv3,zv2,18442505391707320560,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv2,zv1,zv12,zv47] BT.lf) [5,zv5,zv3,zv2,zv1,zv12,zv55] BT.lf) [5,zv5,zv3,zv2,zv1,zv47,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv3,zv2,zv1,18446727516560093424,zv0] BT.lf) [5,zv5,zv3,zv1,zv47,zv37,zv0] BT.lf))) [5,zv5,14757395258967654399,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,14757395258970983679,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,14757398570387427279,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv5,14757451334060670924,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,14758239696782871759,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,14771750482783227084,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,14974415777431342284,zv4,zv2,zv1,zv0] BT.lf)) [5,zv5,zv50,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv56,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,17207390839652535500,zv4,zv2,zv1,zv0] BT.lf) [5,zv5,17216923605465353420,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv17,zv2,zv1,zv0,zv25] BT.lf) [5,zv5,zv4,18216212549346315468,zv2,zv1,zv0] BT.lf)))))) [5,zv5,zv4,18229670571670293708,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv4,zv30,zv34,zv1,zv0] BT.lf) [5,zv5,zv4,zv2,18432332554901966028,zv1,zv0] (BT.nd BT.lf [5,zv5,zv4,zv2,zv34,zv1,zv0] BT.lf)) [5,zv5,zv4,zv2,zv1,zv39,zv0] (BT.nd (BT.nd BT.lf [5,zv5,zv4,zv2,zv1,18446743853807226060,zv0] BT.lf) [5,zv5,zv4,zv34,zv1,zv0,zv28] BT.lf)) [5,zv5,zv4,zv35,zv1,zv0,zv25] (BT.nd (BT.nd (BT.nd BT.lf [5,zv5,zv4,zv1,zv39,zv37,zv0] BT.lf) [5,zv5,zv2,zv1,zv39,zv47,zv0] (BT.nd BT.lf [5,12297829382473056255,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12297829382478605055,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12297829382557249455,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297829383618359022,zv3,zv4,zv2,zv1,zv0] BT.lf))) [5,12297829747545254655,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297834901506011055,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297848147185155003,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12297904441321516782,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12297917687000660730,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12297922840961417130,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12297923206033615530,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,zv87,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12299236778831751855,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12302614530092673723,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12316969972951591662,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12320347724212513530,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12321567108377804800,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [5,12321568203594465535,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12321754755499010730,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12321755120565660330,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv94,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12321848579059613695,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12370169555311111083,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12587190073825341102,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,12610271374108307200,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,12614493563184459535,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12658122850304700330,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12659337080509235200,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,12659353637608165135,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12659524727630441130,zv3,zv4,zv2,zv1,zv0] BT.lf))) [5,12659530246579202730,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv95,zv3,zv4,zv2,zv1,zv0] BT.lf) [5,12659618551191044095,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,12682048588402896895,zv3,zv4,zv2,zv1,zv0] BT.lf)) [5,13527612320434006698,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,13889313183832768640,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,zv41,zv3,zv7,zv2,zv1,zv0] BT.lf)) [5,zv41,zv51,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv15,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,zv15,zv3,zv4,zv64,zv1,zv0] BT.lf) [5,zv15,zv66,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv15,zv67,zv4,zv2,zv1,zv0] BT.lf) [5,zv57,17215835218375274218,zv4,zv2,zv1,zv0] BT.lf))))) [5,zv57,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv57,zv4,zv2,zv1,zv0,zv8] BT.lf) [5,zv27,zv3,zv7,zv2,zv1,zv0] (BT.nd BT.lf [5,zv27,zv3,zv4,zv2,zv83,zv0] BT.lf)) [5,zv27,zv66,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv27,zv67,zv4,zv2,zv1,zv0] BT.lf) [5,zv26,17216956720235866858,zv4,zv2,zv1,zv0] BT.lf)) [5,zv26,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv26,zv4,zv2,zv1,zv0,zv8] BT.lf) [5,zv44,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,zv44,zv51,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv120,zv3,zv7,zv2,zv1,zv0] BT.lf) [5,zv32,17216961135457791658,zv4,zv2,zv1,zv0] BT.lf))) [5,zv32,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv32,zv4,zv2,zv1,zv0,zv8] BT.lf) [5,zv112,zv4,zv2,zv1,zv0,zv8] (BT.nd BT.lf [5,zv45,17216961135462230698,zv4,zv2,zv1,zv0] BT.lf)) [5,zv45,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv45,zv4,zv2,zv1,zv0,zv8] BT.lf) [5,zv113,zv4,zv2,zv1,zv0,zv8] BT.lf)) [5,zv3,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,14757395259540303598,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16141147358858633216,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16186184042337591456,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,16195191379033383104,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16203951463051821056,zv4,zv2,zv1,zv0] BT.lf)))) [5,zv3,16204128072107073696,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,16204163393918124224,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16204198714651222176,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv70,zv21,zv2,zv1,zv0] BT.lf)) [5,zv3,zv70,zv14,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv70,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv70,zv2,zv1,zv13,zv0] BT.lf)) [5,zv3,16861734294521965056,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,16909585770718358186,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16915778314696714944,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16927342153366634496,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,16927529800487840426,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,16927554084232937664,zv4,zv2,zv1,zv0] BT.lf))) [5,zv3,16927600443031988906,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv107,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv109,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,17050888365133589664,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,zv50,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,17072020291429597184,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17072196900484849824,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,zv56,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17072280788506026144,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv51,zv14,zv2,zv1,zv0] BT.lf) [5,zv3,zv51,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv51,zv2,zv1,zv13,zv0] BT.lf) [5,zv3,17149707385019826176,zv4,zv2,zv1,zv0] BT.lf))))))) [5,zv3,17149894301996591616,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17149931685391944704,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17149969067646429696,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv62,zv21,zv4,zv1,zv0] BT.lf)) [5,zv3,zv62,zv4,zv42,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv62,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv62,zv4,zv24,zv1,zv0] BT.lf)) [5,zv3,zv62,zv4,zv1,zv54,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17197558131071778816,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17197745778192984746,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,17197782431443897344,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,17197820543842822826,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv108,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17207128280282169344,zv4,zv2,zv1,zv0] BT.lf))) [5,zv3,17207315197258934784,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17207353456827616460,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17207390839068731904,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv66,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,17213020425657839328,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,17215835218375274218,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17216398176918761196,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,17216698428347252736,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv96,zv4,zv2,zv36,zv0] BT.lf) [5,zv3,zv96,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17216886075468458666,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv97,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv97,zv38,zv2,zv1,zv0] BT.lf)))) [5,zv3,17216923604892647424,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv67,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17216945682169913568,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,17216956720235866858,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,17216958927849057516,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,17216960113260031488,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17216960843404471978,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,17216960989433360076,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv98,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv98,zv4,zv35,zv1,zv0] BT.lf) [5,zv3,17216961135226446048,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,17216961135394876138,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17216961135428562156,zv4,zv2,zv1,zv0] BT.lf))) [5,zv3,17216961135446650368,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17216961135457791658,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17216961135460019916,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,17216961135462187008,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,17216961135462230698,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,17216961135462239436,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv11,zv17,zv2,zv1,zv0] BT.lf)) [5,zv3,zv11,17357137812790505696,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv11,zv7,zv2,zv1,zv0] BT.lf) [5,zv3,zv11,zv65,zv2,zv1,zv0] BT.lf) [5,zv3,zv11,zv52,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv11,zv53,zv2,zv1,zv0] BT.lf) [5,zv3,zv11,zv4,zv33,zv1,zv0] BT.lf))))) [5,zv3,zv11,zv4,18302908165848628736,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv11,zv4,zv31,zv1,zv0] BT.lf) [5,zv3,zv11,zv4,zv58,zv1,zv0] (BT.nd BT.lf [5,zv3,zv11,zv4,zv46,zv1,zv0] BT.lf)) [5,zv3,zv11,zv4,zv2,zv59,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv11,zv4,zv2,zv22,zv0] BT.lf) [5,zv3,zv11,zv4,zv2,zv1,zv12] BT.lf)) [5,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv11,zv4,zv35,zv1,zv0] BT.lf) [5,zv3,zv11,zv4,zv1,zv37,zv0] (BT.nd BT.lf [5,zv3,zv11,zv38,zv2,zv1,zv0] BT.lf)) [5,zv3,zv11,zv2,zv1,zv47,zv0] (BT.nd (BT.nd BT.lf [5,zv3,17216979900174368767,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,17221746283081887487,zv4,zv2,zv1,zv0] BT.lf))) [5,zv3,17289301308300324847,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17294086454577766400,zv7,zv2,zv1,zv0] BT.lf) [5,zv3,17294086454577766400,zv4,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv21,zv7,zv2,zv1,zv0] BT.lf)) [5,zv3,17339123138056724640,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv17,zv2,zv1,zv0,zv8] BT.lf) [5,zv3,17361376566208102400,zv7,zv2,zv1,zv0] BT.lf)) [5,zv3,17361376566208102400,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv48,zv7,zv2,zv1,zv0] BT.lf) [5,zv3,17361553175263355040,zv4,zv2,zv1,zv0] BT.lf) [5,zv3,zv14,zv7,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv14,zv2,zv1,zv0,zv71] BT.lf) [5,zv3,zv14,zv2,zv1,zv71] BT.lf)))) [5,zv3,zv85,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv85,zv2,zv1,zv0] BT.lf) [5,zv3,zv85,zv2,zv1,zv0,zv99] (BT.nd BT.lf [5,zv3,zv86,zv4,zv2,zv1,zv0] BT.lf)) [5,zv3,zv86,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv86,zv2,zv1,zv0,zv100] BT.lf) [5,zv3,zv7,zv7,zv2,zv1,zv0] BT.lf)) [5,zv3,zv7,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv101,zv2,zv1,zv0] BT.lf) [5,zv3,zv7,zv73,zv2,zv1,zv0] BT.lf) [5,zv3,zv7,18229723554925833452,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv43,zv2,zv1,zv0] BT.lf) [5,zv3,zv7,zv30,zv2,zv1,zv0] BT.lf))) [5,zv3,zv7,zv42,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv64,zv2,zv1,zv0] BT.lf) [5,zv3,zv7,zv2,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv7,zv2,zv74,zv1,zv0] BT.lf)) [5,zv3,zv7,zv2,zv24,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,18442521884628156320,zv1,zv0] BT.lf) [5,zv3,zv7,zv2,zv68,zv1,zv0] BT.lf)) [5,zv3,zv7,zv2,zv36,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,zv83,zv1,zv0] BT.lf) [5,zv3,zv7,zv2,zv1,zv1,zv0] BT.lf) [5,zv3,zv7,zv2,zv1,zv75,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv49,zv0] BT.lf) [5,zv3,zv7,zv2,zv1,18446727516610601120,zv0] BT.lf)))))) [5,zv3,zv7,zv2,zv1,zv13,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv54,zv0] BT.lf) [5,zv3,zv7,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv0,zv0] BT.lf)) [5,zv3,zv7,zv2,zv1,zv0,zv71] (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv0,zv8] BT.lf) [5,zv3,zv7,zv2,zv1,zv0,zv25] BT.lf)) [5,zv3,zv7,zv2,zv1,zv0,zv69] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv0,zv55] BT.lf) [5,zv3,zv7,zv2,zv1,zv0,zv121] (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv0,zv28] BT.lf)) [5,zv3,zv7,zv2,zv1,zv0,zv122] (BT.nd (BT.nd BT.lf [5,zv3,zv7,zv2,zv1,zv0,zv60] BT.lf) [5,zv3,zv7,zv2,zv1,zv0,zv123] BT.lf))) [5,zv3,zv65,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv65,zv2,zv1,zv0] BT.lf) [5,zv3,zv65,zv2,zv1,zv0,zv8] (BT.nd BT.lf [5,zv3,zv65,zv2,zv1,zv0,zv25] BT.lf)) [5,zv3,zv65,zv2,zv1,zv0,zv69] (BT.nd (BT.nd BT.lf [5,zv3,zv52,zv2,zv1,zv0,zv8] BT.lf) [5,zv3,17361641481133158560,zv2,zv1,zv0,zv8] BT.lf)) [5,zv3,zv53,zv2,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,17361641481138380960,zv2,zv1,zv0,zv8] BT.lf) [5,zv3,zv4,18014673390241098240,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,18062524866437491370,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv4,18082228415443806720,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,18084767256522915840,zv2,zv1,zv0] BT.lf)))) [5,zv3,zv4,18084954903644121770,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,18085032170105733120,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,zv101,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv4,18085043209249680106,zv2,zv1,zv0] BT.lf)) [5,zv3,zv4,zv33,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [5,zv3,zv4,18229723553780508840,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,18229723554925833452,zv2,zv1,zv0] BT.lf)) [5,zv3,zv4,18374403899456662186,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,18374403900601986798,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,18374686482523750400,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,zv30,zv64,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv30,zv2,zv83,zv0] BT.lf) [5,zv3,zv4,18374873399500515840,zv2,zv1,zv0] BT.lf))) [5,zv3,zv4,zv31,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,18374966857821102080,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,18374966857988833280,zv2,zv1,zv0] (BT.nd BT.lf [5,zv3,zv4,zv64,zv2,zv1,zv0] BT.lf)) [5,zv3,zv4,zv64,zv1,zv0,zv28] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv58,zv2,zv1,zv0] BT.lf) [5,zv3,zv4,zv58,zv1,zv0] BT.lf)) [5,zv3,zv4,zv58,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv58,zv1,zv0,zv25] BT.lf) [5,zv3,zv4,zv58,zv1,zv0,zv69] BT.lf) [5,zv3,zv4,zv46,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv114,zv1,zv0,zv8] BT.lf) [5,zv3,zv4,zv2,18420003541300060320,zv1,zv0] BT.lf))))) [5,zv3,zv4,zv2,18422537228575703040,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,18422724875696908970,zv1,zv0] BT.lf) [5,zv3,zv4,zv2,18422817604040785920,zv1,zv0] (BT.nd BT.lf [5,zv3,zv4,zv2,zv102,zv1,zv0] BT.lf)) [5,zv3,zv4,zv2,18422818335326138026,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,18432388629420092040,zv1,zv0] BT.lf) [5,zv3,zv4,zv2,18432388630565416652,zv1,zv0] BT.lf)) [5,zv3,zv4,zv2,18441958924659370666,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,18441958925804695278,zv1,zv0] BT.lf) [5,zv3,zv4,zv2,18442521883202071200,zv1,zv0] BT.lf) [5,zv3,zv4,zv2,18445336675919506090,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,18446462601427681280,zv1,zv0] BT.lf) [5,zv3,zv4,zv2,18446462601584967680,zv1,zv0] BT.lf))) [5,zv3,zv4,zv2,zv83,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv59,zv1,zv0] BT.lf) [5,zv3,zv4,zv2,zv59,zv0] (BT.nd BT.lf [5,zv3,zv4,zv2,zv59,zv0,zv8] BT.lf)) [5,zv3,zv4,zv2,zv59,zv0,zv25] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv59,zv0,zv69] BT.lf) [5,zv3,zv4,zv2,zv22,zv0,zv8] BT.lf)) [5,zv3,zv4,zv2,zv115,zv0,zv8] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,18446639210482933920,zv0] BT.lf) [5,zv3,zv4,zv2,zv1,18446649518561733120,zv0] BT.lf) [5,zv3,zv4,zv2,zv1,zv84,zv0] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,18446650249862621866,zv0] BT.lf) [5,zv3,zv4,zv2,zv1,18446687778141538440,zv0] BT.lf)))) [5,zv3,zv4,zv2,zv1,18446687779286863052,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,18446725307565779626,zv0] BT.lf) [5,zv3,zv4,zv2,zv1,18446725308711104238,zv0] (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv12,18446738553244920490] BT.lf)) [5,zv3,zv4,zv2,zv1,zv12,zv8] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,18446727515178967200,zv0] BT.lf) [5,zv3,zv4,zv2,zv1,18446738553244920490,zv0] BT.lf)) [5,zv3,zv4,zv2,zv1,18446742977061235200,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,18446743707205675690,zv0] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744069987246626] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744072098979840] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744072109424640] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,zv71] BT.lf))) [5,zv3,zv4,zv2,zv1,zv0,18446744072244209832] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744072266711040] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,zv99] (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744072275667592] BT.lf)) [5,zv3,zv4,zv2,zv1,zv0,18446744072277240480] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,zv100] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744072277887112] BT.lf)) [5,zv3,zv4,zv2,zv1,zv0,18446744072277893280] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744072277895680] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744072277917695] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744072283466495] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744072362110895] BT.lf))))))))) [5,zv3,zv4,zv2,zv1,zv0,18446744073187418336] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744073355848426] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744073389534444] (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744073407622656] BT.lf)) [5,zv3,zv4,zv2,zv1,zv0,18446744073418763946] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744073420992204] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,18446744073423159296] BT.lf)) [5,zv3,zv4,zv2,zv1,zv0,18446744073423202986] (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv0,18446744073423211724] BT.lf) [5,zv3,zv4,zv2,zv1,zv0,zv69] (BT.nd BT.lf [5,zv3,zv4,zv2,zv1,zv124,zv8] BT.lf)) [5,zv3,zv4,zv35,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [5,zv3,zv4,zv1,zv84,zv37,zv0] BT.lf) [5,zv3,zv4,zv1,zv37,zv0,zv8] BT.lf))) [5,zv3,17361641481222616565,zv2,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv3,zv38,zv2,zv1,zv0,zv8] BT.lf) [5,zv3,zv2,zv1,zv84,zv47,zv0] (BT.nd BT.lf [5,zv3,zv2,zv1,zv47,zv0,zv8] BT.lf)) [5,zv3,zv2,zv1,zv13,zv0,zv71] (BT.nd (BT.nd BT.lf [5,zv125,zv11,zv4,zv2,zv1,zv0] BT.lf) [5,zv50,zv21,zv4,zv2,zv1,zv0] BT.lf)) [5,zv50,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv56,zv48,zv4,zv2,zv1,zv0] BT.lf) [5,zv56,zv4,zv2,zv1,zv0] BT.lf) [5,zv51,zv4,zv2,zv24,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv51,zv4,zv2,zv1,zv49,zv0] BT.lf) [5,zv66,zv4,zv43,zv2,zv1,zv0] BT.lf)))) [5,zv66,zv4,zv2,zv1,zv0,zv25] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,zv67,zv4,zv43,zv2,zv1,zv0] BT.lf) [5,zv67,zv4,zv2,zv1,zv0,zv25] (BT.nd BT.lf [5,zv11,zv4,zv116,zv2,zv1,zv0] BT.lf)) [5,zv11,zv4,18229670572478745804,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [5,zv11,zv4,zv2,zv34,zv1,zv0] BT.lf) [5,zv11,zv4,zv2,zv1,zv39,zv0] BT.lf)) [5,zv4,zv2,zv102,zv34,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [5,zv4,zv2,zv34,18441958925804695278,zv1,zv0] BT.lf) [5,zv4,zv2,zv34,zv1,zv0,zv8] BT.lf) [5,zv4,zv2,zv1,zv84,zv39,zv0] (BT.nd (BT.nd BT.lf [5,zv4,zv2,zv1,zv39,18446725308711104238,zv0] BT.lf) [5,zv4,zv2,zv1,zv39,zv0,zv8] BT.lf))) [6,0,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,16711935,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,252645135,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,858993459,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv104,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv104,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv104,zv3,zv4,zv2,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd BT.lf [6,zv90,zv18,zv3,zv4,zv2,zv1] BT.lf) [6,zv90,zv18,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv90,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv90,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,3435973836,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf))))) [6,4042322160,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,4278255360,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,4294901760,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv18,zv16,zv5,zv3,zv4,zv2] BT.lf)) [6,zv18,zv19,zv5,zv3,zv4,zv1] (BT.nd (BT.nd BT.lf [6,zv18,zv23,zv5,zv3,zv2,zv1] BT.lf) [6,zv18,zv20,zv5,zv4,zv2,zv1] BT.lf)) [6,zv18,zv40,zv3,zv4,zv2,zv1] (BT.nd (BT.nd (BT.nd BT.lf [6,zv18,zv6,zv3,zv4,zv2,zv1] BT.lf) [6,zv18,zv6,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv18,zv10,zv3,zv4,zv2,zv1] BT.lf)) [6,zv18,zv10,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv18,zv9,zv3,zv4,zv2,zv1] BT.lf) [6,zv18,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf))) [6,zv18,zv5,zv3,zv4,zv2,zv1] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv18,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv18,zv3,zv11,zv4,zv2,zv1] (BT.nd BT.lf [6,zv18,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf)) [6,zv18,zv3,zv4,zv2,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv18,zv3,zv4,zv2,zv1,zv8] BT.lf) [6,1095216660735,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,16557098929935,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,56294136361779,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,93823560602965,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,187647121205930,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,225176545447116,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,264913582878960,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [6,280375465148160,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,281470681743360,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv16,zv19,zv5,zv3,zv4,zv0] (BT.nd BT.lf [6,zv16,zv23,zv5,zv3,zv2,zv0] BT.lf)) [6,zv16,zv20,zv5,zv4,zv2,zv0] (BT.nd (BT.nd BT.lf [6,zv16,zv40,zv3,zv4,zv2,zv0] BT.lf) [6,zv16,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv16,zv6,zv3,zv4,zv2,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv16,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv16,zv10,zv3,zv4,zv2,zv0] BT.lf) [6,zv16,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv16,zv9,zv3,zv4,zv2,zv0] BT.lf) [6,zv16,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf))) [6,zv16,zv5,zv3,zv4,zv2,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv16,zv87,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv16,zv87,zv3,zv4,zv2,zv0] (BT.nd BT.lf [6,zv16,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf)) [6,zv16,zv3,zv11,zv4,zv2,zv0] (BT.nd (BT.nd BT.lf [6,zv16,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv16,zv3,zv4,zv2,zv0,zv8] BT.lf)) [6,281474976710655,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,4222189076152335,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,14355442858917939,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,23925738098196565,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,47851476196393130,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,57421771435671756,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)))))) [6,67555025218437360,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,71776119077928960,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,71777214277877760,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv19,zv23,zv5,zv3,zv1,zv0] BT.lf)) [6,zv19,zv20,zv5,zv4,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv19,zv40,zv3,zv4,zv1,zv0] BT.lf) [6,zv19,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv19,zv6,zv3,zv4,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv19,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv19,zv10,zv3,zv4,zv1,zv0] (BT.nd BT.lf [6,zv19,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv19,zv9,zv3,zv4,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv19,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv19,zv5,zv3,zv4,zv1,zv0] BT.lf))) [6,zv19,zv94,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv19,zv94,zv3,zv4,zv1,zv0] BT.lf) [6,zv19,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv19,zv3,zv11,zv4,zv1,zv0] BT.lf)) [6,zv19,zv3,zv4,zv2,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv19,zv3,zv4,zv1,zv0,zv8] BT.lf) [6,71777218572845055,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,72057589759737855,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,217020518514230019,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,361700864190383365,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,723401728380766730,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,868082074056920076,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,1080880403494997760,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [6,1085086035472220160,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,1085102592318504960,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv23,zv20,zv5,zv2,zv1,zv0] (BT.nd BT.lf [6,zv23,zv40,zv3,zv2,zv1,zv0] BT.lf)) [6,zv23,zv6,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv23,zv6,zv3,zv2,zv1,zv0] BT.lf) [6,zv23,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv23,zv10,zv3,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv23,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv23,zv9,zv3,zv2,zv1,zv0] BT.lf) [6,zv23,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv23,zv5,zv3,zv2,zv1,zv0] BT.lf) [6,zv23,zv95,zv3,zv4,zv2,zv1,zv0] BT.lf))) [6,zv23,zv95,zv3,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv23,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv23,zv3,zv11,zv2,zv1,zv0] (BT.nd BT.lf [6,zv23,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf)) [6,zv23,zv3,zv2,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,1085102596613472255,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,1085367506154029055,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,1152657617789587455,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv126,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv126,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv126,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv91,zv20,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv91,zv20,zv4,zv2,zv1,zv0] BT.lf))))) [6,zv91,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv91,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,3472328296227680304,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,3674993371882992384,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,3689292520605548544,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,3689348813882916864,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv20,zv40,zv4,zv2,zv1,zv0] BT.lf)) [6,zv20,zv6,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv20,zv6,zv4,zv2,zv1,zv0] BT.lf) [6,zv20,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv20,zv10,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv20,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv20,zv9,zv4,zv2,zv1,zv0] BT.lf))) [6,zv20,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv20,zv5,zv4,zv2,zv1,zv0] BT.lf) [6,zv20,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv20,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf)) [6,zv20,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv20,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,3689348818177884159,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,3689573991287357439,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,3746770586177582079,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,4557430888798830399,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,4919131752989213764,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv117,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv117,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [6,zv118,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv118,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv119,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv119,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,6148914689804861440,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv40,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv40,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv40,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv40,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv40,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv40,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv40,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,6148914694099828735,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf))) [6,zv127,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv127,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv127,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv128,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv128,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv128,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv129,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv129,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv129,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,8608480567731124087,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,9259542123273814144,zv6,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,9259542123273814144,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,9799982325021313024,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf))))))) [6,9799982325021313024,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,9838113388281462784,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,9838113388281462784,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,9838263503687778304,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv77,zv6,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv77,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv77,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv77,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv77,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv77,zv3,zv4,zv2,zv1,zv0,zv8] (BT.nd BT.lf [6,zv63,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv63,zv10,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv63,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv63,zv3,zv21,zv4,zv2,zv1,zv0] BT.lf))) [6,zv63,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv61,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv61,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv61,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv61,zv3,zv48,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv61,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,11574427651397386240,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,11574427651397386240,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv6,zv72,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv5,zv3,zv14,zv2,zv1,zv0] BT.lf)))) [6,zv6,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv5,zv3,zv2,zv1,zv13,zv0] BT.lf) [6,zv6,zv41,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv6,zv15,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv6,zv27,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv6,zv44,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv6,zv3,zv51,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv21,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv48,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv14,zv4,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv14,zv2,zv1,zv0] BT.lf))) [6,zv6,zv3,zv4,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv73,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv4,zv43,zv2,zv1,zv0] (BT.nd BT.lf [6,zv6,zv3,zv4,zv30,zv2,zv1,zv0] BT.lf)) [6,zv6,zv3,zv4,zv42,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv4,zv2,18420003542893920160,zv1,zv0] BT.lf)) [6,zv6,zv3,zv4,zv2,zv74,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv24,zv1,zv0] BT.lf) [6,zv6,zv3,zv4,zv2,zv68,zv1,zv0] BT.lf) [6,zv6,zv3,zv4,zv2,zv36,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv1,zv1,zv0] BT.lf) [6,zv6,zv3,zv4,zv2,zv1,18446639212082995360,zv0] BT.lf))))) [6,zv6,zv3,zv4,zv2,zv1,zv75,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv1,zv49,zv0] BT.lf) [6,zv6,zv3,zv4,zv2,zv1,zv13,zv0] (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv1,zv54,zv0] BT.lf)) [6,zv6,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv1,zv0,zv0] BT.lf) [6,zv6,zv3,zv4,zv2,zv1,zv0,zv71] BT.lf)) [6,zv6,zv3,zv4,zv2,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv1,zv0,zv25] BT.lf) [6,zv6,zv3,zv4,zv2,zv1,zv0,zv55] (BT.nd BT.lf [6,zv6,zv3,zv4,zv2,zv1,zv0,zv28] BT.lf)) [6,zv6,zv3,zv4,zv2,zv1,zv0,zv60] (BT.nd (BT.nd BT.lf [6,zv6,zv3,zv73,zv2,zv1,zv0] BT.lf) [6,zv6,zv3,zv2,zv1,zv13,zv0] BT.lf))) [6,zv76,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv76,zv3,zv4,zv43,zv2,zv1,zv0] BT.lf) [6,zv76,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv88,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv88,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv88,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv88,zv3,zv4,zv30,zv2,zv1,zv0] BT.lf)) [6,zv88,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,12249977903424471040,zv10,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,12249977903424471040,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv10,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv10,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv72,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [6,zv10,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv10,zv41,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv15,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv10,zv27,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv10,zv44,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv3,zv66,zv4,zv2,zv1,zv0] BT.lf)) [6,zv10,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv21,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv3,zv48,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv3,zv14,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv4,zv2,zv1,zv0] BT.lf) [6,zv10,zv3,zv4,18082228416801733360,zv2,zv1,zv0] BT.lf))) [6,zv10,zv3,zv4,zv73,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv43,zv2,zv1,zv0] BT.lf) [6,zv10,zv3,zv4,zv30,zv2,zv1,zv0] (BT.nd BT.lf [6,zv10,zv3,zv4,zv42,zv2,zv1,zv0] BT.lf)) [6,zv10,zv3,zv4,zv2,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv74,zv1,zv0] BT.lf) [6,zv10,zv3,zv4,zv2,zv24,zv1,zv0] BT.lf)) [6,zv10,zv3,zv4,zv2,zv68,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv36,zv1,zv0] BT.lf) [6,zv10,zv3,zv4,zv2,zv1,zv1,zv0] BT.lf) [6,zv10,zv3,zv4,zv2,zv1,18446649520004508160,zv0] (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv1,zv75,zv0] BT.lf) [6,zv10,zv3,zv4,zv2,zv1,zv49,zv0] BT.lf)))))) [6,zv10,zv3,zv4,zv2,zv1,zv13,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv1,zv54,zv0] BT.lf) [6,zv10,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv1,zv0,zv0] BT.lf)) [6,zv10,zv3,zv4,zv2,zv1,zv0,zv99] (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv10,zv3,zv4,zv2,zv1,zv0,zv25] BT.lf)) [6,zv10,zv3,zv4,zv2,zv1,zv0,zv55] (BT.nd (BT.nd (BT.nd BT.lf [6,zv10,zv3,zv4,zv2,zv1,zv0,zv28] BT.lf) [6,zv10,zv3,zv4,zv2,zv1,zv0,zv60] (BT.nd BT.lf [6,zv10,zv3,zv4,zv74,zv1,zv0] BT.lf)) [6,zv92,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv92,zv3,zv4,zv2,zv24,zv1,zv0] BT.lf) [6,zv92,zv3,zv4,zv2,zv1,zv0] BT.lf))) [6,zv93,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv93,zv3,zv4,zv2,zv68,zv1,zv0] BT.lf) [6,zv93,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,12297641732488560640,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,12297641732488560640,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv9,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv72,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv9,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv9,zv41,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv15,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv27,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv9,zv44,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [6,zv9,zv3,zv67,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv21,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv9,zv3,zv48,zv4,zv2,zv1,zv0] BT.lf)) [6,zv9,zv3,zv14,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv4,zv89,zv2,zv1,zv0] BT.lf)) [6,zv9,zv3,zv4,zv73,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv43,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv4,zv30,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv4,zv42,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv4,zv2,18422817605466914560,zv1,zv0] BT.lf))) [6,zv9,zv3,zv4,zv2,zv74,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv24,zv1,zv0] BT.lf) [6,zv9,zv3,zv4,zv2,zv68,zv1,zv0] (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv36,zv1,zv0] BT.lf)) [6,zv9,zv3,zv4,zv2,zv1,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv1,zv75,zv0] BT.lf) [6,zv9,zv3,zv4,zv2,zv1,zv49,zv0] BT.lf)) [6,zv9,zv3,zv4,zv2,zv1,zv13,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv1,zv54,zv0] BT.lf) [6,zv9,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv9,zv3,zv4,zv2,zv1,zv0,zv0] (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv1,zv0,zv100] BT.lf) [6,zv9,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf))))) [6,zv9,zv3,zv4,zv2,zv1,zv0,zv25] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv1,zv0,zv55] BT.lf) [6,zv9,zv3,zv4,zv2,zv1,zv0,zv28] (BT.nd BT.lf [6,zv9,zv3,zv4,zv2,zv1,zv0,zv60] BT.lf)) [6,zv9,zv3,zv4,zv2,zv75,zv0] (BT.nd (BT.nd BT.lf [6,zv105,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv105,zv3,zv4,zv2,zv1,zv49,zv0] BT.lf)) [6,zv105,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv80,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv80,zv3,zv4,zv2,zv1,zv13,zv0] BT.lf) [6,zv80,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv106,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv106,zv3,zv4,zv2,zv1,zv54,zv0] BT.lf))) [6,zv106,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv72,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv72,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv72,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf)) [6,zv72,zv3,zv4,zv2,zv1,zv8] (BT.nd (BT.nd BT.lf [6,12297829381900372104,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv79,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv79,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv79,zv3,zv4,zv2,zv1,zv0,zv55] BT.lf) [6,zv81,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv81,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv81,zv3,zv4,zv2,zv1,zv0,zv28] BT.lf) [6,zv82,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)))) [6,zv82,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv82,zv3,zv4,zv2,zv1,zv0,zv60] BT.lf) [6,zv5,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,12297829383904690175,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv87,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv94,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv95,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,13527612320720337851,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,13835269164735971328,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,13889101254044418048,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,13889313181676863488,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv41,zv15,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv41,zv27,zv4,zv2,zv1,zv0] BT.lf))) [6,zv5,zv41,zv3,zv21,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv41,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv41,zv4,zv2,zv1,zv0,zv25] (BT.nd BT.lf [6,zv5,14468034567615334600,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,14699749187159851008,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,14699973484109365248,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv15,zv44,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv15,zv3,zv21,zv4,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv15,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv15,zv4,zv2,zv24,zv1,zv0] BT.lf) [6,zv5,zv15,zv4,zv2,zv1,zv49,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv15,zv4,zv24,zv1,zv0] BT.lf) [6,zv5,14738254668489084040,zv3,zv4,zv2,zv1,zv0] BT.lf)))))))) [6,zv5,zv57,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv57,zv4,zv2,zv68,zv1,zv0] BT.lf) [6,zv5,zv57,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,14757170078986272768,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv27,zv44,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv27,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv27,zv3,zv38,zv2,zv1,zv0] BT.lf)) [6,zv5,zv27,zv4,zv2,zv24,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv27,zv4,zv2,zv1,zv49,zv0] BT.lf) [6,zv5,zv27,zv4,zv2,zv49,zv0] (BT.nd BT.lf [6,zv5,14757320200119158920,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv26,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv26,zv4,zv2,zv1,zv13,zv0] BT.lf) [6,zv5,zv26,zv4,zv2,zv1,zv0] BT.lf))) [6,zv5,14757394382794312704,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv44,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv44,zv3,zv4,zv35,zv1,zv0] (BT.nd BT.lf [6,zv5,zv44,zv4,zv2,zv1,zv0,zv25] BT.lf)) [6,zv5,zv44,zv4,zv2,zv1,zv25] (BT.nd (BT.nd BT.lf [6,zv5,zv120,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,14757395258765525184,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv32,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv32,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv32,zv4,zv2,zv1,zv0,zv28] BT.lf) [6,zv5,zv45,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv45,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv45,zv4,zv2,zv1,zv0,zv60] BT.lf)))) [6,zv5,zv3,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,14757395259826634751,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,14757451553104003071,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,14771750701826559231,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,14974415777481871311,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv125,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv70,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv107,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv51,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv62,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv108,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv66,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv96,zv4,zv2,zv1,zv0] BT.lf))) [6,zv5,zv3,zv97,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv67,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,17216961131453612032,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv98,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,17216961134889585868,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,17293822573129236480,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,17294086451893370880,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv21,zv14,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv21,zv4,zv30,zv1,zv0] BT.lf) [6,zv5,zv3,zv21,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv21,zv4,zv1,zv0,zv28] BT.lf) [6,zv5,zv3,zv21,zv2,zv1,zv13,zv0] BT.lf))))) [6,zv5,zv3,17339123139398922400,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv17,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv17,zv2,zv24,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv17,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,17361376563513262080,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv48,zv14,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv48,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv48,zv2,zv1,zv13,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv48,zv2,zv13,zv0] BT.lf) [6,zv5,zv3,17361553176610775200,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,17361588498421825728,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,17361640450346250240,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv14,zv4,zv2,zv36,zv1] BT.lf) [6,zv5,zv3,zv14,zv4,zv2,zv1,zv0] BT.lf))) [6,zv5,zv3,zv14,zv43,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv14,zv2,zv1,zv0,zv55] BT.lf) [6,zv5,zv3,zv14,zv2,zv1,zv55] (BT.nd BT.lf [6,zv5,zv3,zv7,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv7,zv2,zv1,zv0,zv8] BT.lf) [6,zv5,zv3,17361641480329937088,zv4,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv52,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv52,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv52,zv2,zv1,zv0,zv28] BT.lf) [6,zv5,zv3,zv53,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv53,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv53,zv2,zv1,zv0,zv60] BT.lf)))) [6,zv5,zv3,zv4,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,17361641481391046655,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,17361658038237331455,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,17365863670214553855,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,17578661999652631539,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,17723342345328784885,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,17940362863843014904,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,18014673391583296000,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,18062524867779689130,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18082228416801733360,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18084767257870336000,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,18084954904991541930,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv89,zv2,zv1,zv0] BT.lf))) [6,zv5,zv3,zv4,18085043205308416000,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv101,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18085043209350738160,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv73,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv33,zv43,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv33,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv33,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv116,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,18226345803934399728,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18229445395933298688,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18229670572478745804,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv38,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18229723550950883328,zv2,zv1,zv0] BT.lf)))))) [6,zv5,zv3,zv4,18229723554386857164,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,18229723554993205488,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv43,zv2,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,18374403900871474942,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,18374686479671623680,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv30,zv42,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv30,zv2,zv36,zv0] BT.lf)) [6,zv5,zv3,zv4,zv30,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv30,zv24,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv30,zv1,zv54,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,18374873400926579200,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,18374910784321932288,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv31,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv31,zv1,zv13,zv0] BT.lf))) [6,zv5,zv3,zv4,zv31,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv42,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv42,zv1,zv0,zv28] (BT.nd BT.lf [6,zv5,zv3,zv4,zv42,zv1,zv28] BT.lf)) [6,zv5,zv3,zv4,zv64,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,18374966858559310848,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,18374966859163299840,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv46,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv46,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv46,zv1,zv0,zv60] BT.lf) [6,zv5,zv3,zv4,zv2,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18374966859431673855,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18374967954631622655,zv1,zv0] BT.lf)))) [6,zv5,zv3,zv4,zv2,18379189048491114255,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18389322302273879859,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18398892597513158485,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18413248040372076424,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,18420003542893920160,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18422537230001766400,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18422724877122972330,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,18422817605466914560,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18422818331321958400,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv102,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18422818335600213760,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv74,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18429010879589711808,zv1,zv0] BT.lf))) [6,zv5,zv3,zv4,zv2,18432107379212156928,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18432332555757604044,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18432387754677305088,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18432388626559008768,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv34,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv35,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv24,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,18441958926089912302,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18442240478376099840,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18442505391958978800,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18442520853841248000,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18442521880339415040,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18442521884381737200,zv1,zv0] BT.lf))))) [6,zv5,zv3,zv4,zv2,18442521884617670400,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv68,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18445336677350834170,zv1,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,18445899635894321148,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv36,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv83,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,18446462602168762368,zv1,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,18446462602775101440,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv22,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv22,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv22,zv0,zv28] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446462603027808255,zv0] BT.lf))) [6,zv5,zv3,zv4,zv2,zv1,18446463698244403455,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446479160126672655,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446518897164104499,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446556426588345685,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,18446612720724707464,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446639212082995360,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446649520004508160,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,18446650245854003200,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv84,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446650250148904960,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv75,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446674533894045888,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446686903399861248,zv0] BT.lf)))) [6,zv5,zv3,zv4,zv2,zv1,18446687775278235648,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv39,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446687779573137408,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv49,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,18446725308997431022,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446726485818470400,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv12] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv12,zv13] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv12,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv47,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446727516610560000,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv13,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446738554676574970,zv0] BT.lf))) [6,zv5,zv3,zv4,zv2,zv1,18446740762289765628,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446742974197923840,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv37,zv0] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446742978492825600,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv54,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,18446743708637331370,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,18446743854666219468,zv0] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,18446744009285042160,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv0] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744069414649855] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744069431296255] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744069667229455] BT.lf))))))) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744070273577779] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv124] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744071705233544] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv71] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv99] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv100] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744072648442048] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744072837188608] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744072850505728] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv25] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv69] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073441177600] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073456844800] BT.lf))) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv55] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv121] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073659022588] (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073692774400] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv28] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv122] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073706209228] BT.lf)) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073708568560] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,zv60] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,zv123] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709538508] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709547760] BT.lf) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709551360] BT.lf)))) [6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709551615] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv35,zv1,zv0] BT.lf) [6,zv5,zv3,zv4,zv24,zv1,zv0,zv28] (BT.nd BT.lf [6,zv5,zv3,zv4,zv36,zv1,zv37,zv0] BT.lf)) [6,zv5,zv3,zv4,zv1,zv37,zv0] (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv4,zv1,zv54,zv0,zv28] BT.lf) [6,zv5,zv3,zv38,zv2,zv1,zv0] BT.lf)) [6,zv5,zv3,zv43,zv2,zv1,zv13,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv3,zv2,zv36,zv1,zv47,zv0] BT.lf) [6,zv5,zv3,zv2,zv1,zv47,zv0] BT.lf) [6,zv5,zv3,zv2,zv1,zv13,zv0,zv55] (BT.nd (BT.nd BT.lf [6,zv5,zv4,zv42,zv2,zv34,zv1,zv0] BT.lf) [6,zv5,zv4,zv2,zv34,zv1,zv0] BT.lf))) [6,zv5,zv4,zv2,zv24,zv1,zv0,zv25] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv5,zv4,zv2,zv36,zv1,zv39,zv0] BT.lf) [6,zv5,zv4,zv2,zv1,zv39,zv0] (BT.nd BT.lf [6,zv5,zv4,zv2,zv1,zv49,zv0,zv25] BT.lf)) [6,zv87,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv94,zv3,zv4,zv2,zv1,zv0] BT.lf) [6,zv95,zv3,zv4,zv2,zv1,zv0] BT.lf)) [6,zv41,zv3,zv107,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv41,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv41,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv15,zv3,zv108,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv15,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv15,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf))))) [6,zv27,zv3,zv97,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv27,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv27,zv3,zv4,zv2,zv1,zv0,zv8] (BT.nd BT.lf [6,zv44,zv3,zv98,zv4,zv2,zv1,zv0] BT.lf)) [6,zv44,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv44,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv120,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf)) [6,zv3,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv125,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv3,zv70,zv11,zv4,zv2,zv1,zv0] BT.lf)) [6,zv3,zv70,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv3,zv107,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv51,zv4,zv2,zv1,zv0] BT.lf))) [6,zv3,zv62,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv62,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv108,zv4,zv2,zv1,zv0] (BT.nd BT.lf [6,zv3,zv66,zv4,zv2,zv1,zv0] BT.lf)) [6,zv3,zv96,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv3,zv96,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv97,zv4,zv2,zv1,zv0] BT.lf)) [6,zv3,zv67,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,17216961131453612032,zv11,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv98,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv11,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv21,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv11,zv48,zv4,zv2,zv1,zv0] BT.lf)))) [6,zv3,zv11,zv14,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv11,zv4,zv73,zv2,zv1,zv0] (BT.nd BT.lf [6,zv3,zv11,zv4,zv43,zv2,zv1,zv0] BT.lf)) [6,zv3,zv11,zv4,18374403900871474942,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv30,zv2,zv1,zv0] BT.lf) [6,zv3,zv11,zv4,zv42,zv2,zv1,zv0] BT.lf)) [6,zv3,zv11,zv4,zv2,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv74,zv1,zv0] BT.lf) [6,zv3,zv11,zv4,zv2,zv24,zv1,zv0] BT.lf) [6,zv3,zv11,zv4,zv2,18441958926089912302,zv1,zv0] (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv68,zv1,zv0] BT.lf) [6,zv3,zv11,zv4,zv2,zv36,zv1,zv0] BT.lf))) [6,zv3,zv11,zv4,zv2,zv1,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv1,zv75,zv0] BT.lf) [6,zv3,zv11,zv4,zv2,zv1,zv49,zv0] (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv1,18446725308997431022,zv0] BT.lf)) [6,zv3,zv11,zv4,zv2,zv1,zv13,zv0] (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv1,zv54,zv0] BT.lf) [6,zv3,zv11,zv4,zv2,zv1,zv0] BT.lf)) [6,zv3,zv11,zv4,zv2,zv1,zv0,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv11,zv4,zv2,zv1,zv0,zv25] BT.lf) [6,zv3,zv11,zv4,zv2,zv1,zv0,zv69] (BT.nd (BT.nd BT.lf [6,zv3,zv11,zv4,zv2,zv1,zv0,zv55] BT.lf) [6,zv3,zv11,zv4,zv2,zv1,zv0,zv28] BT.lf)))))) [6,zv3,zv11,zv4,zv2,zv1,zv0,zv60] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv21,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv48,zv4,zv2,zv1,zv0,zv8] (BT.nd BT.lf [6,zv3,zv14,zv4,zv101,zv2,zv1,zv0] BT.lf)) [6,zv3,zv14,zv4,zv2,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv3,zv7,zv4,zv2,zv1,zv0] BT.lf) [6,zv3,zv7,zv4,zv2,zv1,zv0,zv8] BT.lf)) [6,zv3,zv7,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv7,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv4,zv4,zv2,zv1,zv0,zv8] (BT.nd BT.lf [6,zv3,zv4,zv101,zv2,zv1,zv0] BT.lf)) [6,zv3,zv4,zv73,zv2,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv43,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv4,zv30,zv2,zv1,zv0,zv8] BT.lf))) [6,zv3,zv4,zv42,zv2,zv102,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv42,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv4,zv64,zv2,zv1,zv0] (BT.nd BT.lf [6,zv3,zv4,zv64,zv2,zv1,zv0,zv8] BT.lf)) [6,zv3,zv4,zv2,zv2,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv102,zv1,zv0] BT.lf) [6,zv3,zv4,zv2,zv74,zv1,zv0,zv8] BT.lf)) [6,zv3,zv4,zv2,zv24,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv68,zv1,zv0,zv8] BT.lf) [6,zv3,zv4,zv2,zv36,zv1,zv84,zv0] BT.lf) [6,zv3,zv4,zv2,zv36,zv1,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv83,zv1,zv0] BT.lf) [6,zv3,zv4,zv2,zv83,zv1,zv0,zv8] BT.lf)))) [6,zv3,zv4,zv2,zv1,zv1,zv0,zv8] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv84,zv0] BT.lf) [6,zv3,zv4,zv2,zv1,zv75,zv0,zv8] (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv49,zv0,zv8] BT.lf)) [6,zv3,zv4,zv2,zv1,zv13,zv0,zv8] (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv54,zv0,zv8] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv0,zv8] BT.lf)) [6,zv3,zv4,zv2,zv1,zv0,zv124] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv0,zv71] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv99] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv100] (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv8,zv8] BT.lf))) [6,zv3,zv4,zv2,zv1,zv0,zv8,zv25] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv0,zv8,zv69] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv8,zv55] (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv0,zv8,zv121] BT.lf)) [6,zv3,zv4,zv2,zv1,zv0,zv8,zv28] (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv0,zv8,zv122] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv8,zv60] BT.lf)) [6,zv3,zv4,zv2,zv1,zv0,zv8,zv123] (BT.nd (BT.nd (BT.nd BT.lf [6,zv3,zv4,zv2,zv1,zv0,zv25,zv69] BT.lf) [6,zv3,zv4,zv2,zv1,zv0,zv69] BT.lf) [7,zv18,zv5,zv3,zv4,zv2,zv1] (BT.nd (BT.nd BT.lf [7,zv18,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv16,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf))))) [7,zv16,zv5,zv3,zv4,zv2,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,zv19,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv19,zv5,zv3,zv4,zv1,zv0] (BT.nd BT.lf [7,zv23,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [7,zv23,zv5,zv3,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv20,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv20,zv5,zv4,zv2,zv1,zv0] BT.lf)) [7,zv40,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [7,zv40,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv77,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv6,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv6,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv10,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf))) [7,zv10,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,zv9,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv9,zv3,zv4,zv2,zv1,zv0] (BT.nd BT.lf [7,zv72,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [7,zv5,zv5,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv5,zv41,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv5,zv15,zv3,zv4,zv2,zv1,zv0] BT.lf)) [7,zv5,zv27,zv3,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [7,zv5,zv44,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv5,zv3,zv3,zv4,zv2,zv1,zv0] BT.lf) [7,zv5,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv21,zv4,zv2,zv1,zv0] BT.lf) [7,zv5,zv3,zv48,zv4,zv2,zv1,zv0] BT.lf)))) [7,zv5,zv3,zv14,zv4,zv2,zv1,zv0] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv4,zv2,zv1,zv0] BT.lf) [7,zv5,zv3,zv4,zv73,zv2,zv1,zv0] (BT.nd BT.lf [7,zv5,zv3,zv4,zv43,zv2,zv1,zv0] BT.lf)) [7,zv5,zv3,zv4,zv30,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv42,zv2,zv1,zv0] BT.lf) [7,zv5,zv3,zv4,zv2,zv2,zv1,zv0] BT.lf)) [7,zv5,zv3,zv4,zv2,zv74,zv1,zv0] (BT.nd (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv2,zv24,zv1,zv0] BT.lf) [7,zv5,zv3,zv4,zv2,zv68,zv1,zv0] BT.lf) [7,zv5,zv3,zv4,zv2,zv36,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv2,zv1,zv1,zv0] BT.lf) [7,zv5,zv3,zv4,zv2,zv1,zv75,zv0] BT.lf))) [7,zv5,zv3,zv4,zv2,zv1,zv49,zv0] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv2,zv1,zv13,zv0] BT.lf) [7,zv5,zv3,zv4,zv2,zv1,zv54,zv0] (BT.nd BT.lf [7,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf)) [7,zv5,zv3,zv4,zv2,zv1,zv0,zv0] (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [7,zv5,zv3,zv4,zv2,zv1,zv0,zv25] BT.lf)) [7,zv5,zv3,zv4,zv2,zv1,zv0,zv55] (BT.nd (BT.nd (BT.nd BT.lf [7,zv5,zv3,zv4,zv2,zv1,zv0,zv28] BT.lf) [7,zv5,zv3,zv4,zv2,zv1,zv0,zv60] BT.lf) [7,zv3,zv11,zv4,zv2,zv1,zv0] (BT.nd (BT.nd BT.lf [7,zv3,zv4,zv2,zv1,zv0,zv8] BT.lf) [8,zv5,zv3,zv4,zv2,zv1,zv0] BT.lf))))))))))
def K_0 : List (List ℕ × List (ℕ × ℕ)) := [([3,zv109,zv17,zv1,zv0],[]),([3,zv50,zv2,zv1,zv12],[]),([3,zv56,zv2,zv1,zv12],[]),([4,zv63,zv3,zv2,zv1,zv12],[]),([4,11529479962335703280,zv3,zv2,zv1,zv0],[]),([4,zv61,zv3,zv2,zv1,zv12],[]),([4,zv6,zv26,zv31,zv1,zv0],[]),([4,zv6,zv26,zv2,zv1,zv12],[]),([4,zv6,zv3,zv31,zv1,zv12],[]),([4,zv6,zv3,zv2,zv1,zv12],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_1 : List (List ℕ × List (ℕ × ℕ)) := [([4,11574515958619873440,zv3,zv2,zv1,zv0],[]),([4,zv78,zv3,zv2,zv1,zv0],[]),([4,11597033956761989360,zv3,zv2,zv1,zv0],[]),([4,zv76,zv3,zv2,zv1,zv12],[]),([4,zv10,zv15,zv17,zv1,zv0],[]),([4,zv110,zv3,zv2,zv1,zv12],[]),([4,zv79,zv3,zv2,zv1,zv12],[]),([4,zv5,zv15,zv103,zv1,zv0],[]),([4,zv5,zv26,zv111,zv1,zv0],[]),([4,zv5,zv32,zv103,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_2 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv5,zv3,zv17,zv22,zv0],[]),([4,zv5,zv3,zv33,zv1,zv12],[]),([4,zv5,zv4,zv34,zv22,zv0],[]),([4,14754017507702525056,zv7,zv2,zv1,zv0],[]),([4,zv57,zv7,zv2,zv1,zv0],[]),([4,14757382013288480896,zv7,zv2,zv1,zv0],[]),([4,zv26,zv7,zv2,zv1,zv0],[]),([4,zv32,zv7,zv2,zv1,zv0],[]),([4,zv32,zv4,zv64,zv1,zv0],[]),([4,zv112,zv7,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_3 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv45,zv7,zv2,zv1,zv0],[]),([4,zv113,zv7,zv2,zv1,zv0],[]),([4,zv3,zv70,zv31,zv1,zv0],[]),([4,zv3,zv70,zv2,zv1,zv12],[]),([4,zv3,16204216376634700016,zv2,zv1,zv0],[]),([4,zv3,zv51,zv2,zv1,zv12],[]),([4,zv3,zv62,zv17,zv1,zv0],[]),([4,zv3,17149987760484974336,zv4,zv1,zv0],[]),([4,zv3,17348130474748321920,zv2,zv1,zv0],[]),([4,zv3,17348130475826274496,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_3 : K_3.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_4 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv3,17357137811444113568,zv2,zv1,zv0],[]),([4,zv3,17357137812522066144,zv2,zv1,zv0],[]),([4,zv3,zv14,zv2,zv1,18446744072098979840],[]),([4,zv3,17361641477635055648,zv2,zv1,zv0],[]),([4,zv3,17361641479780433920,zv2,zv1,zv0],[]),([4,zv3,zv85,zv2,zv1,zv0],[]),([4,zv3,17361641479788863616,zv2,zv1,zv0],[]),([4,zv3,zv86,zv2,zv1,zv0],[]),([4,zv3,17361641479790952576,zv2,zv1,zv0],[]),([4,zv3,17361641479790960640,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_4 : K_4.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_5 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv3,zv7,18158790778447522816,zv1,zv0],[]),([4,zv3,zv7,zv33,zv1,zv0],[]),([4,zv3,zv7,18374950366740520960,zv1,zv0],[]),([4,zv3,zv7,zv31,zv1,zv0],[]),([4,zv3,zv7,zv58,zv1,zv0],[]),([4,zv3,zv7,zv46,zv1,zv0],[]),([4,zv3,zv7,zv114,zv1,zv0],[]),([4,zv3,zv7,zv2,zv59,zv0],[]),([4,zv3,zv7,zv2,zv22,zv0],[]),([4,zv3,zv7,zv2,zv115,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_5 : K_5.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_6 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv3,zv7,zv2,zv1,zv12],[]),([4,zv3,zv7,zv2,zv1,zv0],[]),([4,zv3,zv7,zv35,zv1,zv0],[]),([4,zv3,zv7,zv1,zv37,zv0],[]),([4,zv3,17361641479790981360,zv2,zv1,zv0],[]),([4,zv3,17361641479796203760,zv2,zv1,zv0],[]),([4,zv3,17361641480854233088,zv2,zv1,zv0],[]),([4,zv3,17361641480864719008,zv2,zv1,zv0],[]),([4,zv3,17361641480866816192,zv2,zv1,zv0],[]),([4,zv3,17361641480868855808,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_6 : K_6.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_7 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv3,17361641480868896928,zv2,zv1,zv0],[]),([4,zv3,17361641480868905152,zv2,zv1,zv0],[]),([4,zv3,zv65,zv58,zv1,zv0],[]),([4,zv3,zv65,zv2,zv59,zv0],[]),([4,zv3,zv65,zv2,zv1,zv0],[]),([4,zv3,zv4,18158790778447522816,zv1,zv0],[]),([4,zv3,zv4,18302908165580189184,zv1,zv0],[]),([4,zv3,zv4,zv64,zv22,zv0],[]),([4,zv3,zv4,18374966859096189952,zv1,zv0],[]),([4,zv3,zv4,18374966859129683968,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_7 : K_7.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_8 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv3,zv4,18374966859129727488,zv1,zv0],[]),([4,zv3,zv4,18374966859129736192,zv1,zv0],[]),([4,zv3,zv4,zv58,zv59,zv0],[]),([4,zv3,zv4,zv58,zv1,zv0],[]),([4,zv3,zv4,zv2,18446462602707730432,zv0],[]),([4,zv3,zv4,zv2,18446462602725818368,zv0],[]),([4,zv3,zv4,zv2,18446462602736959488,zv0],[]),([4,zv3,zv4,zv2,18446462602739187712,zv0],[]),([4,zv3,zv4,zv2,zv59,zv0],[]),([4,zv3,zv4,zv2,zv1,18446744072098938880],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_8 : K_8.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_9 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv3,18229710308101365920,zv2,zv1,zv0],[]),([4,zv3,18229710309246673056,zv2,zv1,zv0],[]),([4,zv3,zv2,zv1,zv12,18446727515010539680],[]),([4,zv3,zv2,zv1,zv12,zv71],[]),([4,zv3,zv2,zv1,18446727515010539680,zv0],[]),([4,14757395259506617580,zv4,zv2,zv1,zv0],[]),([4,zv109,zv4,zv24,zv1,zv0],[]),([4,17063238268718206156,zv4,zv2,zv1,zv0],[]),([4,zv50,zv17,zv2,zv1,zv0],[]),([4,zv50,zv14,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_9 : K_9.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_10 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv50,zv4,zv33,zv1,zv0],[]),([4,zv50,zv4,zv2,zv1,zv0],[]),([4,zv50,zv2,zv1,zv13,zv0],[]),([4,zv56,zv14,zv2,zv1,zv0],[]),([4,zv56,zv4,zv2,zv1,zv0],[]),([4,zv56,zv89,zv2,zv1,zv0],[]),([4,zv56,zv2,zv1,zv13,zv0],[]),([4,17072280652347141324,zv4,zv2,zv1,zv0],[]),([4,zv51,zv17,zv2,zv1,zv0],[]),([4,zv51,zv4,zv35,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_10 : K_10.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_11 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv62,zv4,zv116,zv1,zv0],[]),([4,zv62,zv4,zv34,zv1,zv0],[]),([4,17207390840189414604,zv4,zv2,zv1,zv0],[]),([4,zv66,zv4,zv33,zv1,zv0],[]),([4,zv66,zv38,zv2,zv1,zv0],[]),([4,17216923606004321484,zv4,zv2,zv1,zv0],[]),([4,zv67,zv4,zv33,zv1,zv0],[]),([4,zv67,zv38,zv2,zv1,zv0],[]),([4,17357137812522066144,zv2,zv34,zv1,zv0],[]),([4,zv7,18216212549883194572,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_11 : K_11.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_12 : List (List ℕ × List (ℕ × ℕ)) := [([4,zv7,18229670572209261772,zv2,zv1,zv0],[]),([4,zv7,zv2,zv34,zv1,zv0],[]),([4,zv7,zv2,zv1,zv39,zv0],[]),([4,zv4,18216212549883194572,zv2,zv1,zv0],[]),([4,zv4,18229670572209261772,zv2,zv1,zv0],[]),([4,zv4,zv58,zv34,zv1,zv0],[]),([4,zv4,zv2,18432388630531861708,zv1,zv0],[]),([4,zv4,zv2,zv59,zv39,zv0],[]),([4,zv4,zv2,zv1,18446687779253177548,zv0],[]),([5,572662306,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_12 : K_12.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_13 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv104,zv3,zv7,zv2,zv1,zv0],[]),([5,2694881440,zv3,zv4,zv2,zv1,zv0],[]),([5,2852170240,zv3,zv4,zv2,zv1,zv0],[]),([5,2863267840,zv3,zv4,zv2,zv1,zv0],[]),([5,zv90,zv3,zv4,zv2,zv1,zv0],[]),([5,4008636142,zv3,zv4,zv2,zv1,zv0],[]),([5,zv18,zv3,zv7,zv2,zv1],[]),([5,zv18,zv3,zv7,zv2,zv1,zv0],[]),([5,187649984473770,zv3,zv4,zv2,zv1,zv0],[]),([5,225179981368524,zv5,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_13 : K_13.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_14 : List (List ℕ × List (ℕ × ℕ)) := [([5,264913582878960,zv6,zv3,zv2,zv1,zv0],[]),([5,264917625139440,zv5,zv3,zv2,zv1,zv0],[]),([5,280379743338240,zv5,zv3,zv4,zv1,zv0],[]),([5,zv16,zv78,zv3,zv2,zv1,zv0],[]),([5,zv16,zv78,zv3,zv2,zv0],[]),([5,zv16,zv3,zv7,zv2,zv1,zv0],[]),([5,zv16,zv3,zv7,zv2,zv0],[]),([5,47851479048563370,zv3,zv4,zv2,zv1,zv0],[]),([5,57421774858276044,zv5,zv4,zv2,zv1,zv0],[]),([5,zv19,zv3,zv7,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_14 : K_14.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_15 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv19,zv3,zv7,zv1,zv0],[]),([5,723401731075648170,zv3,zv4,zv2,zv1,zv0],[]),([5,zv23,zv3,zv7,zv2,zv1,zv0],[]),([5,1085102593918590815,zv3,zv7,zv2,zv1,zv0],[]),([5,1085102593918590815,zv3,zv2,zv1,zv0],[]),([5,2314885530818453536,zv3,zv4,zv2,zv1,zv0],[]),([5,2449995581255328256,zv3,zv4,zv2,zv1,zv0],[]),([5,2459528347070365696,zv3,zv4,zv2,zv1,zv0],[]),([5,zv91,zv3,zv4,zv2,zv1,zv0],[]),([5,2459565878785256106,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_15 : K_15.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_16 : List (List ℕ × List (ℕ × ℕ)) := [([5,2459715994191571626,zv3,zv4,zv2,zv1,zv0],[]),([5,2497847057451721386,zv3,zv4,zv2,zv1,zv0],[]),([5,3038287259199220266,zv3,zv4,zv2,zv1,zv0],[]),([5,3472540227093983472,zv5,zv3,zv2,zv1,zv0],[]),([5,3674993375305596672,zv5,zv3,zv4,zv1,zv0],[]),([5,3689348814455579170,zv3,zv4,zv2,zv1,zv0],[]),([5,zv20,zv3,zv7,zv2,zv1,zv0],[]),([5,zv20,zv7,zv2,zv1,zv0],[]),([5,zv117,zv6,zv3,zv2,zv1,zv0],[]),([5,zv118,zv10,zv3,zv4,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_16 : K_16.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_17 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv119,zv9,zv3,zv4,zv2,zv0],[]),([5,zv40,zv3,zv7,zv2,zv1,zv0],[]),([5,zv77,zv3,zv7,zv2,zv1,zv0],[]),([5,9838263506551089834,zv3,zv4,zv2,zv1,zv0],[]),([5,11529215048752824320,zv3,zv4,zv2,zv1,zv0],[]),([5,zv63,zv3,zv14,zv2,zv1,zv0],[]),([5,zv63,zv3,zv4,zv2,zv1,zv0],[]),([5,zv63,zv3,zv2,zv1,zv13,zv0],[]),([5,zv63,zv50,zv4,zv2,zv1,zv0],[]),([5,11565420317396476032,zv3,zv17,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_17 : K_17.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_18 : List (List ℕ × List (ℕ × ℕ)) := [([5,11565420317396476032,zv3,zv4,zv2,zv1,zv0],[]),([5,zv61,zv3,zv14,zv2,zv1,zv0],[]),([5,zv61,zv3,zv4,zv2,zv1,zv0],[]),([5,zv61,zv3,zv89,zv2,zv1,zv0],[]),([5,zv61,zv3,zv2,zv1,zv13,zv0],[]),([5,zv61,zv56,zv4,zv2,zv1,zv0],[]),([5,11574392332281217152,zv3,zv4,zv2,zv1,zv0],[]),([5,11574426966897500160,zv3,zv4,zv2,zv1,zv0],[]),([5,11574427654081781760,zv3,zv52,zv2,zv1,zv0],[]),([5,11574427654081781760,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_18 : K_18.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_19 : List (List ℕ × List (ℕ × ℕ)) := [([5,11574427654092226560,zv3,zv53,zv2,zv1,zv0],[]),([5,11574427654092226560,zv3,zv4,zv2,zv1,zv0],[]),([5,zv6,zv5,zv3,zv2,zv1,zv12],[]),([5,zv6,zv57,zv4,zv2,zv1,zv0],[]),([5,zv6,zv26,zv4,zv2,zv1,zv0],[]),([5,zv6,zv26,zv2,zv1,zv13,zv0],[]),([5,zv6,zv32,zv4,zv2,zv1,zv0],[]),([5,zv6,zv45,zv4,zv2,zv1,zv0],[]),([5,zv6,zv3,zv17,zv2,zv1,zv0],[]),([5,zv6,zv3,zv14,zv2,zv36,zv1],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_19 : K_19.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_20 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv6,zv3,zv14,zv2,zv1,zv0],[]),([5,zv6,zv3,zv7,zv2,zv1,zv0],[]),([5,zv6,zv3,17361641480329937088,zv2,zv1,zv0],[]),([5,zv6,zv3,zv52,zv2,zv1,zv0],[]),([5,zv6,zv3,zv53,zv2,zv1,zv0],[]),([5,zv6,zv3,zv4,zv33,zv1,zv0],[]),([5,zv6,zv3,zv4,zv31,zv1,zv0],[]),([5,zv6,zv3,zv4,zv46,zv1,zv0],[]),([5,zv6,zv3,zv4,zv2,zv22,zv0],[]),([5,zv6,zv3,zv4,zv2,zv1,zv12],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_20 : K_20.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_21 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv6,zv3,zv4,zv2,zv1,zv0],[]),([5,zv6,zv3,zv4,zv35,zv1,zv0],[]),([5,zv6,zv3,zv4,zv1,zv37,zv0],[]),([5,zv6,zv3,17361641481391046655,zv2,zv1,zv0],[]),([5,zv6,zv3,zv89,zv2,zv1,zv0],[]),([5,zv6,zv3,zv38,zv2,zv1,zv0],[]),([5,zv6,zv3,zv31,zv1,zv13,zv0],[]),([5,zv6,zv3,zv2,18442505391958978800,zv1,zv0],[]),([5,zv6,zv3,zv2,zv1,zv12],[]),([5,zv6,zv3,zv2,zv1,zv12,zv13],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_21 : K_21.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_22 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv6,zv3,zv2,zv1,zv12,zv0],[]),([5,zv6,zv3,zv2,zv1,zv47,zv0],[]),([5,zv6,zv3,zv2,zv1,18446727516610560000,zv0],[]),([5,zv6,zv3,zv2,zv1,zv13,zv0],[]),([5,zv6,zv50,zv4,zv2,zv1,zv0],[]),([5,zv6,zv56,zv4,zv2,zv1,zv0],[]),([5,zv6,zv4,zv2,zv34,zv1,zv0],[]),([5,zv6,zv4,zv2,zv1,zv39,zv0],[]),([5,11574427654260697770,zv3,zv4,zv2,zv1,zv0],[]),([5,11574438692158220970,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_22 : K_22.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_23 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv78,zv5,zv3,zv2,zv1,zv0],[]),([5,zv78,zv87,zv3,zv2,zv1,zv0],[]),([5,zv78,zv3,zv4,zv2,zv1,zv0],[]),([5,zv78,zv3,zv2,zv1,zv0],[]),([5,11574532515718823935,zv3,zv4,zv2,zv1,zv0],[]),([5,11577242446809702570,zv3,zv4,zv2,zv1,zv0],[]),([5,11596945995831746800,zv3,zv4,zv2,zv1,zv0],[]),([5,11601168184907899135,zv3,zv4,zv2,zv1,zv0],[]),([5,11719107999768421026,zv3,zv4,zv2,zv1,zv0],[]),([5,12105860519143974912,zv3,zv4,zv33,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_23 : K_23.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_24 : List (List ℕ × List (ℕ × ℕ)) := [([5,12105860519143974912,zv3,zv4,zv2,zv1,zv0],[]),([5,12144141700101089416,zv3,zv4,zv2,zv1,zv0],[]),([5,12150897202622933152,zv3,zv4,zv2,zv1,zv0],[]),([5,12152963597288865792,zv3,zv4,zv2,zv1,zv0],[]),([5,12153113714985830536,zv3,zv4,zv2,zv1,zv0],[]),([5,12153140206344118432,zv3,zv4,zv2,zv1,zv0],[]),([5,12153140206344118432,zv3,zv38,zv2,zv1,zv0],[]),([5,12153149036662136992,zv3,zv4,zv2,zv1,zv0],[]),([5,zv76,zv3,zv14,zv2,zv1,zv0],[]),([5,zv76,zv3,zv4,zv33,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_24 : K_24.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_25 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv76,zv3,zv4,zv2,zv1,zv0],[]),([5,zv76,zv3,zv2,zv1,zv13,zv0],[]),([5,zv88,zv3,zv4,zv2,zv1,zv0],[]),([5,12249940522881288192,zv3,zv4,zv2,zv1,zv0],[]),([5,12249966911160360960,zv3,zv4,zv31,zv1,zv0],[]),([5,12249966911160360960,zv3,zv4,zv2,zv1,zv0],[]),([5,12249977906108866560,zv3,zv4,zv2,zv1,zv0],[]),([5,12249977906276597760,zv3,zv4,zv46,zv1,zv0],[]),([5,12249977906276597760,zv3,zv4,zv2,zv1,zv0],[]),([5,zv10,zv15,zv4,zv24,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_25 : K_25.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_26 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv10,zv57,zv4,zv2,zv1,zv0],[]),([5,zv10,zv26,zv4,zv2,zv1,zv0],[]),([5,zv10,zv32,zv4,zv2,zv1,zv0],[]),([5,zv10,zv45,zv4,zv2,zv1,zv0],[]),([5,zv10,zv3,zv17,zv2,zv1,zv0],[]),([5,zv10,zv3,zv85,zv2,zv1,zv0],[]),([5,zv10,zv3,zv7,zv2,zv1,zv0],[]),([5,zv10,zv3,zv52,zv2,zv1,zv0],[]),([5,zv10,zv3,zv53,zv2,zv1,zv0],[]),([5,zv10,zv3,zv4,zv33,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_26 : K_26.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_27 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv10,zv3,zv4,zv31,zv1,zv0],[]),([5,zv10,zv3,zv4,18374966858559310848,zv1,zv0],[]),([5,zv10,zv3,zv4,zv46,zv1,zv0],[]),([5,zv10,zv3,zv4,zv2,zv22,zv0],[]),([5,zv10,zv3,zv4,zv2,zv1,zv12],[]),([5,zv10,zv3,zv4,zv2,zv1,zv0],[]),([5,zv10,zv3,zv4,zv35,zv1,zv0],[]),([5,zv10,zv3,zv4,zv1,zv37,zv0],[]),([5,zv10,zv3,zv38,zv2,zv1,zv0],[]),([5,zv10,zv3,zv2,zv1,zv47,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_27 : K_27.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_28 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv10,zv50,zv4,zv2,zv1,zv0],[]),([5,zv10,17207390839652535500,zv4,zv2,zv1,zv0],[]),([5,zv10,zv4,zv2,zv34,zv1,zv0],[]),([5,zv10,zv4,zv2,zv1,zv39,zv0],[]),([5,12249977906287782570,zv3,zv4,zv2,zv1,zv0],[]),([5,12249978636421081770,zv3,zv4,zv2,zv1,zv0],[]),([5,12250071364765024000,zv3,zv4,zv2,zv1,zv0],[]),([5,12250072459981684735,zv3,zv4,zv2,zv1,zv0],[]),([5,12252792698994076170,zv3,zv4,zv2,zv1,zv0],[]),([5,12259548201515919906,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_28 : K_28.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_29 : List (List ℕ × List (ℕ × ℕ)) := [([5,12286007253059807872,zv3,zv4,zv2,zv1,zv0],[]),([5,12288071586141437952,zv3,zv4,zv2,zv1,zv0],[]),([5,12288221703838402696,zv3,zv4,zv2,zv1,zv0],[]),([5,12288258503118203392,zv3,zv4,zv2,zv1,zv0],[]),([5,12288259087224842752,zv3,zv4,zv2,zv1,zv0],[]),([5,12288259087224842752,zv3,zv4,zv35,zv1,zv0],[]),([5,zv92,zv3,zv17,zv2,zv1,zv0],[]),([5,zv92,zv3,zv4,zv2,zv1,zv0],[]),([5,12294826985584066560,zv3,zv4,zv2,zv1,zv0],[]),([5,12295003594639319200,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_29 : K_29.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_30 : List (List ℕ × List (ℕ × ℕ)) := [([5,12295013902560832000,zv3,zv4,zv2,zv1,zv0],[]),([5,12295014589587824800,zv3,zv4,zv2,zv1,zv0],[]),([5,12295014589745113600,zv3,zv4,zv2,zv1,zv0],[]),([5,zv93,zv57,zv4,zv2,zv1,zv0],[]),([5,zv93,zv3,zv4,zv2,zv1,zv0],[]),([5,12297266423929547432,zv3,zv4,zv2,zv1,zv0],[]),([5,12297641735183400960,zv3,zv4,zv2,zv1,zv0],[]),([5,12297641735340687360,zv3,zv4,zv2,zv22,zv0],[]),([5,12297641735340687360,zv3,zv4,zv2,zv1,zv0],[]),([5,zv9,zv57,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_30 : K_30.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_31 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv9,zv26,zv4,zv2,zv1,zv0],[]),([5,zv9,zv32,zv4,zv2,zv1,zv0],[]),([5,zv9,zv45,zv4,zv2,zv1,zv0],[]),([5,zv9,zv3,zv17,zv2,zv1,zv0],[]),([5,zv9,zv3,zv86,zv2,zv1,zv0],[]),([5,zv9,zv3,zv7,zv2,zv1,zv0],[]),([5,zv9,zv3,zv52,zv2,zv1,zv0],[]),([5,zv9,zv3,zv53,zv2,zv1,zv0],[]),([5,zv9,zv3,zv4,zv33,zv1,zv0],[]),([5,zv9,zv3,zv4,zv31,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_31 : K_31.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_32 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv9,zv3,zv4,zv46,zv1,zv0],[]),([5,zv9,zv3,zv4,zv2,18446462602168762368,zv0],[]),([5,zv9,zv3,zv4,zv2,zv22,zv0],[]),([5,zv9,zv3,zv4,zv2,zv1,zv12],[]),([5,zv9,zv3,zv4,zv2,zv1,zv0],[]),([5,zv9,zv3,zv4,18422817605455773440,zv1,zv0],[]),([5,zv9,zv3,zv4,zv35,zv1,zv0],[]),([5,zv9,zv3,zv4,zv1,zv37,zv0],[]),([5,zv9,zv3,17940354033390252272,zv2,zv1,zv0],[]),([5,zv9,zv3,18085032171284787440,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_32 : K_32.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_33 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv9,zv3,zv38,zv2,zv1,zv0],[]),([5,zv9,zv3,zv2,zv1,zv47,zv0],[]),([5,zv9,zv56,zv4,zv2,zv1,zv0],[]),([5,zv9,17216923605465353420,zv4,zv2,zv1,zv0],[]),([5,zv9,zv4,zv2,zv34,zv1,zv0],[]),([5,zv9,zv4,zv2,zv1,zv39,zv0],[]),([5,12297641735351872170,zv3,zv4,zv2,zv1,zv0],[]),([5,12297642465496268970,zv3,zv4,zv2,zv1,zv0],[]),([5,12297652773417781770,zv3,zv4,zv2,zv1,zv0],[]),([5,12297679264776069666,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_33 : K_33.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_34 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297783022596030592,zv3,zv4,zv2,zv1,zv0],[]),([5,12297791268933240832,zv3,zv4,zv2,zv1,zv0],[]),([5,12297791853048758272,zv3,zv4,zv2,zv1,zv0],[]),([5,zv105,zv3,zv4,zv2,zv1,zv0],[]),([5,12297817657212313600,zv3,zv4,zv2,zv1,zv0],[]),([5,zv110,zv3,zv4,zv2,zv1,zv0],[]),([5,zv110,zv3,zv2,zv1,zv47,zv0],[]),([5,12297818344407040000,zv3,zv4,zv2,zv1,zv0],[]),([5,zv80,zv26,zv4,zv2,zv1,zv0],[]),([5,zv80,zv3,zv4,zv31,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_34 : K_34.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_35 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv80,zv3,zv4,zv2,zv1,zv12],[]),([5,zv80,zv3,zv4,zv2,zv1,zv0],[]),([5,12297827174859843752,zv3,zv4,zv2,zv1,zv0],[]),([5,12297828652317452800,zv3,zv4,zv2,zv1,zv0],[]),([5,12297828652317452800,zv3,zv4,zv1,zv37,zv0],[]),([5,12297828652328550400,zv3,zv4,zv2,zv1,zv0],[]),([5,zv106,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829236444146312,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829339523361440,zv3,zv4,zv2,zv1,zv0],[]),([5,zv72,zv3,zv7,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_35 : K_35.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_36 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829380182385186,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382294118400,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382304563200,zv3,zv4,zv2,zv1,zv0],[]),([5,zv79,zv3,zv14,zv2,zv1,zv0],[]),([5,zv79,zv3,zv4,zv2,zv1,zv0],[]),([5,zv79,zv3,zv2,zv1,zv13,zv0],[]),([5,12297829382439348392,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382461849600,zv3,zv4,zv2,zv1,zv0],[]),([5,zv81,zv32,zv4,zv2,zv1,zv0],[]),([5,zv81,zv3,zv52,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_36 : K_36.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_37 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv81,zv3,zv4,zv2,zv22,zv0],[]),([5,zv81,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382470806152,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382472379040,zv3,zv4,zv2,zv1,zv0],[]),([5,zv82,zv45,zv4,zv2,zv1,zv0],[]),([5,zv82,zv3,zv53,zv2,zv1,zv0],[]),([5,zv82,zv3,zv4,zv46,zv1,zv0],[]),([5,zv82,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382473025672,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382473031840,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_37 : K_37.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_38 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034240,zv3,zv4,zv2,zv1,zv0],[]),([5,zv5,zv41,zv15,zv21,zv1,zv0],[]),([5,zv5,13889313185112837324,zv4,zv2,zv1,zv0],[]),([5,zv5,zv15,zv17,zv2,zv1,zv0],[]),([5,zv5,zv15,zv17,zv1,zv0],[]),([5,zv5,zv15,zv4,zv35,zv1,zv0],[]),([5,zv5,14699974363705298124,zv4,zv2,zv1,zv0],[]),([5,zv5,14754004313567183040,zv4,zv2,zv1,zv0],[]),([5,zv5,14754017507694136320,zv4,zv2,zv1,zv0],[]),([5,zv5,zv57,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_38 : K_38.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_39 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,14756269341880667336,zv4,zv2,zv1,zv0],[]),([5,zv5,zv27,zv17,zv2,zv1,zv0],[]),([5,zv5,zv27,zv4,zv35,zv1,zv0],[]),([5,zv5,14757170958595522764,zv4,zv2,zv1,zv0],[]),([5,zv5,14757382013288448000,zv4,zv2,zv1,zv0],[]),([5,zv5,zv26,zv21,zv2,zv1,zv0],[]),([5,zv5,zv26,zv4,zv31,zv1,zv0],[]),([5,zv5,zv26,zv4,zv2,zv1,zv12],[]),([5,zv5,zv26,zv4,zv2,zv1,zv0],[]),([5,zv5,zv26,zv38,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_39 : K_39.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_40 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,14757390843741259976,zv4,zv2,zv1,zv0],[]),([5,zv5,14757395207428033728,zv4,zv2,zv1,zv0],[]),([5,zv5,14757395258954219520,zv4,zv2,zv1,zv0],[]),([5,zv5,zv32,zv21,zv4,zv1,zv0],[]),([5,zv5,zv32,zv52,zv2,zv1,zv0],[]),([5,zv5,zv32,zv4,zv2,zv22,zv0],[]),([5,zv5,zv32,zv4,zv2,zv1,zv0],[]),([5,zv5,zv32,zv4,zv35,zv1,zv0],[]),([5,zv5,zv112,zv4,zv2,zv1,zv0],[]),([5,zv5,14757395258966854848,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_40 : K_40.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_41 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv45,zv53,zv2,zv1,zv0],[]),([5,zv5,zv45,zv4,zv46,zv1,zv0],[]),([5,zv5,zv45,zv4,zv2,zv1,zv0],[]),([5,zv5,zv113,zv4,zv2,zv1,zv0],[]),([5,zv5,14757395258967638208,zv4,zv2,zv1,zv0],[]),([5,zv5,14757395258967641088,zv4,zv2,zv1,zv0],[]),([5,zv5,zv3,zv21,zv4,zv22,zv0],[]),([5,zv5,zv3,zv21,zv2,zv1,zv12],[]),([5,zv5,zv3,17294086456171626240,zv4,zv1,zv0],[]),([5,zv5,zv3,17294087486712115440,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_41 : K_41.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_42 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv103,zv2,zv1,zv0],[]),([5,zv5,zv3,zv103,zv35,zv1,zv0],[]),([5,zv5,zv3,zv17,zv30,zv1,zv0],[]),([5,zv5,zv3,zv17,zv2,zv1,zv0],[]),([5,zv5,zv3,zv17,zv1,zv0,zv28],[]),([5,zv5,zv3,17357137812790505696,zv2,zv1,zv0],[]),([5,zv5,zv3,zv48,zv2,zv1,zv12],[]),([5,zv5,zv3,17361641274979971264,zv2,zv1,zv0],[]),([5,zv5,zv3,zv14,zv33,zv1,zv0],[]),([5,zv5,zv3,17361641477904543792,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_42 : K_42.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_43 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv85,zv2,zv1,zv0],[]),([5,zv5,zv3,zv86,zv2,zv1,zv0],[]),([5,zv5,zv3,zv7,zv2,zv1,zv0],[]),([5,zv5,zv3,zv65,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481122611200,zv2,zv1,zv0],[]),([5,zv5,zv3,zv52,zv2,zv22,zv0],[]),([5,zv5,zv3,zv52,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481133158560,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481135255744,zv2,zv1,zv0],[]),([5,zv5,zv3,zv53,zv46,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_43 : K_43.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_44 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv53,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481138380960,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481138389184,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481138401280,zv2,zv1,zv0],[]),([5,zv5,zv3,zv4,zv111,zv1,zv0],[]),([5,zv5,zv3,zv4,zv33,zv1,zv0],[]),([5,zv5,zv3,zv4,18302908165848628736,zv1,zv0],[]),([5,zv5,zv3,zv4,zv30,18446726485818470400,zv0],[]),([5,zv5,zv3,zv4,18374742559042843392,zv1,zv0],[]),([5,zv5,zv3,zv4,18374950366740480000,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_44 : K_44.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_45 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv4,zv31,zv1,zv12],[]),([5,zv5,zv3,zv4,zv31,zv1,zv0],[]),([5,zv5,zv3,zv4,18374961361856821760,zv1,zv0],[]),([5,zv5,zv3,zv4,18374963560880077824,zv1,zv0],[]),([5,zv5,zv3,zv4,zv42,zv22,zv0],[]),([5,zv5,zv3,zv4,zv58,zv1,zv0],[]),([5,zv5,zv3,zv4,18374966859364629504,zv1,zv0],[]),([5,zv5,zv3,zv4,zv46,zv1,zv0],[]),([5,zv5,zv3,zv4,zv114,zv1,zv0],[]),([5,zv5,zv3,zv4,18374966859414948864,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_45 : K_45.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_46 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv4,18374966859414958080,zv1,zv0],[]),([5,zv5,zv3,zv4,zv2,zv59,zv0],[]),([5,zv5,zv3,zv4,zv2,18446462602977214464,zv0],[]),([5,zv5,zv3,zv4,zv2,zv22,zv0],[]),([5,zv5,zv3,zv4,zv2,zv115,zv0],[]),([5,zv5,zv3,zv4,zv2,18446462603024400384,zv0],[]),([5,zv5,zv3,zv4,zv2,18446462603026759680,zv0],[]),([5,zv5,zv3,zv4,zv2,zv1,zv12],[]),([5,zv5,zv3,zv4,zv2,zv1,18446738550381608960],[]),([5,zv5,zv3,zv4,zv2,zv1,18446740757994799104],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_46 : K_46.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_47 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv4,zv2,zv1,18446743850371252224],[]),([5,zv5,zv3,zv4,zv2,zv1,18446744004990074880],[]),([5,zv5,zv3,zv4,zv2,zv1,zv0],[]),([5,zv5,zv3,zv4,zv2,zv1,18446744069414588175],[]),([5,zv5,zv3,zv4,zv2,zv1,18446744072837136384],[]),([5,zv5,zv3,zv4,zv2,18446462603027742975,zv0],[]),([5,zv5,zv3,zv4,zv2,18446674533893996544,zv0],[]),([5,zv5,zv3,zv4,zv2,18446726485818408960,zv0],[]),([5,zv5,zv3,zv4,18374966859414962175,zv1,zv0],[]),([5,zv5,zv3,zv4,18374966923839471375,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_47 : K_47.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_48 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv4,18374967735588290508,zv1,zv0],[]),([5,zv5,zv3,zv4,18375811297230192387,zv1,zv0],[]),([5,zv5,zv3,zv4,18379189048490131200,zv1,zv0],[]),([5,zv5,zv3,zv4,18413248040363163392,zv1,zv0],[]),([5,zv5,zv3,zv4,18422817605455773440,zv1,zv0],[]),([5,zv5,zv3,zv4,18429010879577128704,zv1,zv0],[]),([5,zv5,zv3,zv4,18432387754663935744,zv1,zv0],[]),([5,zv5,zv3,zv4,zv35,zv1,zv0],[]),([5,zv5,zv3,zv4,zv24,zv22,zv0],[]),([5,zv5,zv3,zv4,18442520853825519360,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_48 : K_48.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_49 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv4,zv22,zv37,zv0],[]),([5,zv5,zv3,zv4,zv22,zv54,zv0],[]),([5,zv5,zv3,zv4,zv1,zv37,zv0],[]),([5,zv5,zv3,zv4,zv1,18446743854649507584,zv0],[]),([5,zv5,zv3,17361641481138405375,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481139384575,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481222616565,zv2,zv1,zv0],[]),([5,zv5,zv3,17361641481340517628,zv2,zv1,zv0],[]),([5,zv5,zv3,17362485918953631987,zv2,zv1,zv0],[]),([5,zv5,zv3,17365863605790044400,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_49 : K_49.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_50 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,17723336826295808240,zv2,zv1,zv0],[]),([5,zv5,zv3,17940354033390252272,zv2,zv1,zv0],[]),([5,zv5,zv3,18085032171284787440,zv2,zv1,zv0],[]),([5,zv5,zv3,zv111,zv38,zv1,zv0],[]),([5,zv5,zv3,zv33,zv1,zv13,zv0],[]),([5,zv5,zv3,18226332609794863344,zv2,zv1,zv0],[]),([5,zv5,zv3,18229710309314064624,zv2,zv1,zv0],[]),([5,zv5,zv3,zv38,zv2,zv1,zv0],[]),([5,zv5,zv3,zv43,zv2,zv1,zv12],[]),([5,zv5,zv3,zv2,18442505391707320560,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_50 : K_50.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_51 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv3,zv2,zv1,zv12,zv47],[]),([5,zv5,zv3,zv2,zv1,zv12,zv55],[]),([5,zv5,zv3,zv2,zv1,zv47,zv0],[]),([5,zv5,zv3,zv2,zv1,18446727516560093424,zv0],[]),([5,zv5,zv3,zv1,zv47,zv37,zv0],[]),([5,zv5,14757395258967654399,zv4,zv2,zv1,zv0],[]),([5,zv5,14757395258970983679,zv4,zv2,zv1,zv0],[]),([5,zv5,14757398570387427279,zv4,zv2,zv1,zv0],[]),([5,zv5,14757451334060670924,zv4,zv2,zv1,zv0],[]),([5,zv5,14758239696782871759,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_51 : K_51.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_52 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,14771750482783227084,zv4,zv2,zv1,zv0],[]),([5,zv5,14974415777431342284,zv4,zv2,zv1,zv0],[]),([5,zv5,zv50,zv4,zv2,zv1,zv0],[]),([5,zv5,zv56,zv4,zv2,zv1,zv0],[]),([5,zv5,17207390839652535500,zv4,zv2,zv1,zv0],[]),([5,zv5,17216923605465353420,zv4,zv2,zv1,zv0],[]),([5,zv5,zv17,zv2,zv1,zv0,zv25],[]),([5,zv5,zv4,18216212549346315468,zv2,zv1,zv0],[]),([5,zv5,zv4,18229670571670293708,zv2,zv1,zv0],[]),([5,zv5,zv4,zv30,zv34,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_52 : K_52.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_53 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv5,zv4,zv2,18432332554901966028,zv1,zv0],[]),([5,zv5,zv4,zv2,zv34,zv1,zv0],[]),([5,zv5,zv4,zv2,zv1,zv39,zv0],[]),([5,zv5,zv4,zv2,zv1,18446743853807226060,zv0],[]),([5,zv5,zv4,zv34,zv1,zv0,zv28],[]),([5,zv5,zv4,zv35,zv1,zv0,zv25],[]),([5,zv5,zv4,zv1,zv39,zv37,zv0],[]),([5,zv5,zv2,zv1,zv39,zv47,zv0],[]),([5,12297829382473056255,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829382478605055,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_53 : K_53.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_54 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382557249455,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829383618359022,zv3,zv4,zv2,zv1,zv0],[]),([5,12297829747545254655,zv3,zv4,zv2,zv1,zv0],[]),([5,12297834901506011055,zv3,zv4,zv2,zv1,zv0],[]),([5,12297848147185155003,zv3,zv4,zv2,zv1,zv0],[]),([5,12297904441321516782,zv3,zv4,zv2,zv1,zv0],[]),([5,12297917687000660730,zv3,zv4,zv2,zv1,zv0],[]),([5,12297922840961417130,zv3,zv4,zv2,zv1,zv0],[]),([5,12297923206033615530,zv3,zv4,zv2,zv1,zv0],[]),([5,zv87,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_54 : K_54.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_55 : List (List ℕ × List (ℕ × ℕ)) := [([5,12299236778831751855,zv3,zv4,zv2,zv1,zv0],[]),([5,12302614530092673723,zv3,zv4,zv2,zv1,zv0],[]),([5,12316969972951591662,zv3,zv4,zv2,zv1,zv0],[]),([5,12320347724212513530,zv3,zv4,zv2,zv1,zv0],[]),([5,12321567108377804800,zv3,zv4,zv2,zv1,zv0],[]),([5,12321568203594465535,zv3,zv4,zv2,zv1,zv0],[]),([5,12321754755499010730,zv3,zv4,zv2,zv1,zv0],[]),([5,12321755120565660330,zv3,zv4,zv2,zv1,zv0],[]),([5,zv94,zv3,zv4,zv2,zv1,zv0],[]),([5,12321848579059613695,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_55 : K_55.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_56 : List (List ℕ × List (ℕ × ℕ)) := [([5,12370169555311111083,zv3,zv4,zv2,zv1,zv0],[]),([5,12587190073825341102,zv3,zv4,zv2,zv1,zv0],[]),([5,12610271374108307200,zv3,zv4,zv2,zv1,zv0],[]),([5,12614493563184459535,zv3,zv4,zv2,zv1,zv0],[]),([5,12658122850304700330,zv3,zv4,zv2,zv1,zv0],[]),([5,12659337080509235200,zv3,zv4,zv2,zv1,zv0],[]),([5,12659353637608165135,zv3,zv4,zv2,zv1,zv0],[]),([5,12659524727630441130,zv3,zv4,zv2,zv1,zv0],[]),([5,12659530246579202730,zv3,zv4,zv2,zv1,zv0],[]),([5,zv95,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_56 : K_56.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_57 : List (List ℕ × List (ℕ × ℕ)) := [([5,12659618551191044095,zv3,zv4,zv2,zv1,zv0],[]),([5,12682048588402896895,zv3,zv4,zv2,zv1,zv0],[]),([5,13527612320434006698,zv3,zv4,zv2,zv1,zv0],[]),([5,13889313183832768640,zv3,zv7,zv2,zv1,zv0],[]),([5,zv41,zv3,zv7,zv2,zv1,zv0],[]),([5,zv41,zv51,zv4,zv2,zv1,zv0],[]),([5,zv15,zv3,zv7,zv2,zv1,zv0],[]),([5,zv15,zv3,zv4,zv64,zv1,zv0],[]),([5,zv15,zv66,zv4,zv2,zv1,zv0],[]),([5,zv15,zv67,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_57 : K_57.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_58 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv57,17215835218375274218,zv4,zv2,zv1,zv0],[]),([5,zv57,zv11,zv4,zv2,zv1,zv0],[]),([5,zv57,zv4,zv2,zv1,zv0,zv8],[]),([5,zv27,zv3,zv7,zv2,zv1,zv0],[]),([5,zv27,zv3,zv4,zv2,zv83,zv0],[]),([5,zv27,zv66,zv4,zv2,zv1,zv0],[]),([5,zv27,zv67,zv4,zv2,zv1,zv0],[]),([5,zv26,17216956720235866858,zv4,zv2,zv1,zv0],[]),([5,zv26,zv11,zv4,zv2,zv1,zv0],[]),([5,zv26,zv4,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_58 : K_58.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_59 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv44,zv3,zv7,zv2,zv1,zv0],[]),([5,zv44,zv51,zv4,zv2,zv1,zv0],[]),([5,zv120,zv3,zv7,zv2,zv1,zv0],[]),([5,zv32,17216961135457791658,zv4,zv2,zv1,zv0],[]),([5,zv32,zv11,zv4,zv2,zv1,zv0],[]),([5,zv32,zv4,zv2,zv1,zv0,zv8],[]),([5,zv112,zv4,zv2,zv1,zv0,zv8],[]),([5,zv45,17216961135462230698,zv4,zv2,zv1,zv0],[]),([5,zv45,zv11,zv4,zv2,zv1,zv0],[]),([5,zv45,zv4,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_59 : K_59.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_60 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv113,zv4,zv2,zv1,zv0,zv8],[]),([5,zv3,zv3,zv7,zv2,zv1,zv0],[]),([5,zv3,14757395259540303598,zv4,zv2,zv1,zv0],[]),([5,zv3,16141147358858633216,zv4,zv2,zv1,zv0],[]),([5,zv3,16186184042337591456,zv4,zv2,zv1,zv0],[]),([5,zv3,16195191379033383104,zv4,zv2,zv1,zv0],[]),([5,zv3,16203951463051821056,zv4,zv2,zv1,zv0],[]),([5,zv3,16204128072107073696,zv4,zv2,zv1,zv0],[]),([5,zv3,16204163393918124224,zv4,zv2,zv1,zv0],[]),([5,zv3,16204198714651222176,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_60 : K_60.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_61 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv70,zv21,zv2,zv1,zv0],[]),([5,zv3,zv70,zv14,zv2,zv1,zv0],[]),([5,zv3,zv70,zv4,zv2,zv1,zv0],[]),([5,zv3,zv70,zv2,zv1,zv13,zv0],[]),([5,zv3,16861734294521965056,zv4,zv2,zv1,zv0],[]),([5,zv3,16909585770718358186,zv4,zv2,zv1,zv0],[]),([5,zv3,16915778314696714944,zv4,zv2,zv1,zv0],[]),([5,zv3,16927342153366634496,zv4,zv2,zv1,zv0],[]),([5,zv3,16927529800487840426,zv4,zv2,zv1,zv0],[]),([5,zv3,16927554084232937664,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_61 : K_61.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_62 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,16927600443031988906,zv4,zv2,zv1,zv0],[]),([5,zv3,zv107,zv4,zv2,zv1,zv0],[]),([5,zv3,zv109,zv4,zv2,zv1,zv0],[]),([5,zv3,17050888365133589664,zv4,zv2,zv1,zv0],[]),([5,zv3,zv50,zv4,zv2,zv1,zv0],[]),([5,zv3,17072020291429597184,zv4,zv2,zv1,zv0],[]),([5,zv3,17072196900484849824,zv4,zv2,zv1,zv0],[]),([5,zv3,zv56,zv4,zv2,zv1,zv0],[]),([5,zv3,17072280788506026144,zv4,zv2,zv1,zv0],[]),([5,zv3,zv51,zv14,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_62 : K_62.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_63 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv51,zv4,zv2,zv1,zv0],[]),([5,zv3,zv51,zv2,zv1,zv13,zv0],[]),([5,zv3,17149707385019826176,zv4,zv2,zv1,zv0],[]),([5,zv3,17149894301996591616,zv4,zv2,zv1,zv0],[]),([5,zv3,17149931685391944704,zv4,zv2,zv1,zv0],[]),([5,zv3,17149969067646429696,zv4,zv2,zv1,zv0],[]),([5,zv3,zv62,zv21,zv4,zv1,zv0],[]),([5,zv3,zv62,zv4,zv42,zv1,zv0],[]),([5,zv3,zv62,zv4,zv2,zv1,zv0],[]),([5,zv3,zv62,zv4,zv24,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_63 : K_63.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_64 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv62,zv4,zv1,zv54,zv0],[]),([5,zv3,17197558131071778816,zv4,zv2,zv1,zv0],[]),([5,zv3,17197745778192984746,zv4,zv2,zv1,zv0],[]),([5,zv3,17197782431443897344,zv4,zv2,zv1,zv0],[]),([5,zv3,17197820543842822826,zv4,zv2,zv1,zv0],[]),([5,zv3,zv108,zv4,zv2,zv1,zv0],[]),([5,zv3,17207128280282169344,zv4,zv2,zv1,zv0],[]),([5,zv3,17207315197258934784,zv4,zv2,zv1,zv0],[]),([5,zv3,17207353456827616460,zv4,zv2,zv1,zv0],[]),([5,zv3,17207390839068731904,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_64 : K_64.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_65 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv66,zv4,zv2,zv1,zv0],[]),([5,zv3,17213020425657839328,zv4,zv2,zv1,zv0],[]),([5,zv3,17215835218375274218,zv4,zv2,zv1,zv0],[]),([5,zv3,17216398176918761196,zv4,zv2,zv1,zv0],[]),([5,zv3,17216698428347252736,zv4,zv2,zv1,zv0],[]),([5,zv3,zv96,zv4,zv2,zv36,zv0],[]),([5,zv3,zv96,zv4,zv2,zv1,zv0],[]),([5,zv3,17216886075468458666,zv4,zv2,zv1,zv0],[]),([5,zv3,zv97,zv4,zv2,zv1,zv0],[]),([5,zv3,zv97,zv38,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_65 : K_65.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_66 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,17216923604892647424,zv4,zv2,zv1,zv0],[]),([5,zv3,zv67,zv4,zv2,zv1,zv0],[]),([5,zv3,17216945682169913568,zv4,zv2,zv1,zv0],[]),([5,zv3,17216956720235866858,zv4,zv2,zv1,zv0],[]),([5,zv3,17216958927849057516,zv4,zv2,zv1,zv0],[]),([5,zv3,17216960113260031488,zv4,zv2,zv1,zv0],[]),([5,zv3,17216960843404471978,zv4,zv2,zv1,zv0],[]),([5,zv3,17216960989433360076,zv4,zv2,zv1,zv0],[]),([5,zv3,zv98,zv4,zv2,zv1,zv0],[]),([5,zv3,zv98,zv4,zv35,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_66 : K_66.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_67 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,17216961135226446048,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135394876138,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135428562156,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135446650368,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135457791658,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135460019916,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135462187008,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135462230698,zv4,zv2,zv1,zv0],[]),([5,zv3,17216961135462239436,zv4,zv2,zv1,zv0],[]),([5,zv3,zv11,zv17,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_67 : K_67.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_68 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv11,17357137812790505696,zv2,zv1,zv0],[]),([5,zv3,zv11,zv7,zv2,zv1,zv0],[]),([5,zv3,zv11,zv65,zv2,zv1,zv0],[]),([5,zv3,zv11,zv52,zv2,zv1,zv0],[]),([5,zv3,zv11,zv53,zv2,zv1,zv0],[]),([5,zv3,zv11,zv4,zv33,zv1,zv0],[]),([5,zv3,zv11,zv4,18302908165848628736,zv1,zv0],[]),([5,zv3,zv11,zv4,zv31,zv1,zv0],[]),([5,zv3,zv11,zv4,zv58,zv1,zv0],[]),([5,zv3,zv11,zv4,zv46,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_68 : K_68.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_69 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv11,zv4,zv2,zv59,zv0],[]),([5,zv3,zv11,zv4,zv2,zv22,zv0],[]),([5,zv3,zv11,zv4,zv2,zv1,zv12],[]),([5,zv3,zv11,zv4,zv2,zv1,zv0],[]),([5,zv3,zv11,zv4,zv35,zv1,zv0],[]),([5,zv3,zv11,zv4,zv1,zv37,zv0],[]),([5,zv3,zv11,zv38,zv2,zv1,zv0],[]),([5,zv3,zv11,zv2,zv1,zv47,zv0],[]),([5,zv3,17216979900174368767,zv4,zv2,zv1,zv0],[]),([5,zv3,17221746283081887487,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_69 : K_69.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_70 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,17289301308300324847,zv4,zv2,zv1,zv0],[]),([5,zv3,17294086454577766400,zv7,zv2,zv1,zv0],[]),([5,zv3,17294086454577766400,zv4,zv2,zv1,zv0],[]),([5,zv3,zv21,zv7,zv2,zv1,zv0],[]),([5,zv3,17339123138056724640,zv4,zv2,zv1,zv0],[]),([5,zv3,zv17,zv2,zv1,zv0,zv8],[]),([5,zv3,17361376566208102400,zv7,zv2,zv1,zv0],[]),([5,zv3,17361376566208102400,zv4,zv2,zv1,zv0],[]),([5,zv3,zv48,zv7,zv2,zv1,zv0],[]),([5,zv3,17361553175263355040,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_70 : K_70.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_71 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv14,zv7,zv2,zv1,zv0],[]),([5,zv3,zv14,zv2,zv1,zv0,zv71],[]),([5,zv3,zv14,zv2,zv1,zv71],[]),([5,zv3,zv85,zv4,zv2,zv1,zv0],[]),([5,zv3,zv85,zv2,zv1,zv0],[]),([5,zv3,zv85,zv2,zv1,zv0,zv99],[]),([5,zv3,zv86,zv4,zv2,zv1,zv0],[]),([5,zv3,zv86,zv2,zv1,zv0],[]),([5,zv3,zv86,zv2,zv1,zv0,zv100],[]),([5,zv3,zv7,zv7,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_71 : K_71.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_72 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv7,zv4,zv2,zv1,zv0],[]),([5,zv3,zv7,zv101,zv2,zv1,zv0],[]),([5,zv3,zv7,zv73,zv2,zv1,zv0],[]),([5,zv3,zv7,18229723554925833452,zv2,zv1,zv0],[]),([5,zv3,zv7,zv43,zv2,zv1,zv0],[]),([5,zv3,zv7,zv30,zv2,zv1,zv0],[]),([5,zv3,zv7,zv42,zv2,zv1,zv0],[]),([5,zv3,zv7,zv64,zv2,zv1,zv0],[]),([5,zv3,zv7,zv2,zv2,zv1,zv0],[]),([5,zv3,zv7,zv2,zv74,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_72 : K_72.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_73 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv7,zv2,zv24,zv1,zv0],[]),([5,zv3,zv7,zv2,18442521884628156320,zv1,zv0],[]),([5,zv3,zv7,zv2,zv68,zv1,zv0],[]),([5,zv3,zv7,zv2,zv36,zv1,zv0],[]),([5,zv3,zv7,zv2,zv83,zv1,zv0],[]),([5,zv3,zv7,zv2,zv1,zv1,zv0],[]),([5,zv3,zv7,zv2,zv1,zv75,zv0],[]),([5,zv3,zv7,zv2,zv1,zv49,zv0],[]),([5,zv3,zv7,zv2,zv1,18446727516610601120,zv0],[]),([5,zv3,zv7,zv2,zv1,zv13,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_73 : K_73.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_74 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv7,zv2,zv1,zv54,zv0],[]),([5,zv3,zv7,zv2,zv1,zv0],[]),([5,zv3,zv7,zv2,zv1,zv0,zv0],[]),([5,zv3,zv7,zv2,zv1,zv0,zv71],[]),([5,zv3,zv7,zv2,zv1,zv0,zv8],[]),([5,zv3,zv7,zv2,zv1,zv0,zv25],[]),([5,zv3,zv7,zv2,zv1,zv0,zv69],[]),([5,zv3,zv7,zv2,zv1,zv0,zv55],[]),([5,zv3,zv7,zv2,zv1,zv0,zv121],[]),([5,zv3,zv7,zv2,zv1,zv0,zv28],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_74 : K_74.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_75 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv7,zv2,zv1,zv0,zv122],[]),([5,zv3,zv7,zv2,zv1,zv0,zv60],[]),([5,zv3,zv7,zv2,zv1,zv0,zv123],[]),([5,zv3,zv65,zv4,zv2,zv1,zv0],[]),([5,zv3,zv65,zv2,zv1,zv0],[]),([5,zv3,zv65,zv2,zv1,zv0,zv8],[]),([5,zv3,zv65,zv2,zv1,zv0,zv25],[]),([5,zv3,zv65,zv2,zv1,zv0,zv69],[]),([5,zv3,zv52,zv2,zv1,zv0,zv8],[]),([5,zv3,17361641481133158560,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_75 : K_75.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_76 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv53,zv2,zv1,zv0,zv8],[]),([5,zv3,17361641481138380960,zv2,zv1,zv0,zv8],[]),([5,zv3,zv4,18014673390241098240,zv2,zv1,zv0],[]),([5,zv3,zv4,18062524866437491370,zv2,zv1,zv0],[]),([5,zv3,zv4,18082228415443806720,zv2,zv1,zv0],[]),([5,zv3,zv4,18084767256522915840,zv2,zv1,zv0],[]),([5,zv3,zv4,18084954903644121770,zv2,zv1,zv0],[]),([5,zv3,zv4,18085032170105733120,zv2,zv1,zv0],[]),([5,zv3,zv4,zv101,zv2,zv1,zv0],[]),([5,zv3,zv4,18085043209249680106,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_76 : K_76.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_77 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv33,zv1,zv0,zv8],[]),([5,zv3,zv4,18229723553780508840,zv2,zv1,zv0],[]),([5,zv3,zv4,18229723554925833452,zv2,zv1,zv0],[]),([5,zv3,zv4,18374403899456662186,zv2,zv1,zv0],[]),([5,zv3,zv4,18374403900601986798,zv2,zv1,zv0],[]),([5,zv3,zv4,18374686482523750400,zv2,zv1,zv0],[]),([5,zv3,zv4,zv30,zv64,zv1,zv0],[]),([5,zv3,zv4,zv30,zv2,zv83,zv0],[]),([5,zv3,zv4,18374873399500515840,zv2,zv1,zv0],[]),([5,zv3,zv4,zv31,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_77 : K_77.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_78 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,18374966857821102080,zv2,zv1,zv0],[]),([5,zv3,zv4,18374966857988833280,zv2,zv1,zv0],[]),([5,zv3,zv4,zv64,zv2,zv1,zv0],[]),([5,zv3,zv4,zv64,zv1,zv0,zv28],[]),([5,zv3,zv4,zv58,zv2,zv1,zv0],[]),([5,zv3,zv4,zv58,zv1,zv0],[]),([5,zv3,zv4,zv58,zv1,zv0,zv8],[]),([5,zv3,zv4,zv58,zv1,zv0,zv25],[]),([5,zv3,zv4,zv58,zv1,zv0,zv69],[]),([5,zv3,zv4,zv46,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_78 : K_78.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_79 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv114,zv1,zv0,zv8],[]),([5,zv3,zv4,zv2,18420003541300060320,zv1,zv0],[]),([5,zv3,zv4,zv2,18422537228575703040,zv1,zv0],[]),([5,zv3,zv4,zv2,18422724875696908970,zv1,zv0],[]),([5,zv3,zv4,zv2,18422817604040785920,zv1,zv0],[]),([5,zv3,zv4,zv2,zv102,zv1,zv0],[]),([5,zv3,zv4,zv2,18422818335326138026,zv1,zv0],[]),([5,zv3,zv4,zv2,18432388629420092040,zv1,zv0],[]),([5,zv3,zv4,zv2,18432388630565416652,zv1,zv0],[]),([5,zv3,zv4,zv2,18441958924659370666,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_79 : K_79.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_80 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv2,18441958925804695278,zv1,zv0],[]),([5,zv3,zv4,zv2,18442521883202071200,zv1,zv0],[]),([5,zv3,zv4,zv2,18445336675919506090,zv1,zv0],[]),([5,zv3,zv4,zv2,18446462601427681280,zv1,zv0],[]),([5,zv3,zv4,zv2,18446462601584967680,zv1,zv0],[]),([5,zv3,zv4,zv2,zv83,zv1,zv0],[]),([5,zv3,zv4,zv2,zv59,zv1,zv0],[]),([5,zv3,zv4,zv2,zv59,zv0],[]),([5,zv3,zv4,zv2,zv59,zv0,zv8],[]),([5,zv3,zv4,zv2,zv59,zv0,zv25],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_80 : K_80.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_81 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv2,zv59,zv0,zv69],[]),([5,zv3,zv4,zv2,zv22,zv0,zv8],[]),([5,zv3,zv4,zv2,zv115,zv0,zv8],[]),([5,zv3,zv4,zv2,zv1,18446639210482933920,zv0],[]),([5,zv3,zv4,zv2,zv1,18446649518561733120,zv0],[]),([5,zv3,zv4,zv2,zv1,zv84,zv0],[]),([5,zv3,zv4,zv2,zv1,18446650249862621866,zv0],[]),([5,zv3,zv4,zv2,zv1,18446687778141538440,zv0],[]),([5,zv3,zv4,zv2,zv1,18446687779286863052,zv0],[]),([5,zv3,zv4,zv2,zv1,18446725307565779626,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_81 : K_81.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_82 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv2,zv1,18446725308711104238,zv0],[]),([5,zv3,zv4,zv2,zv1,zv12,18446738553244920490],[]),([5,zv3,zv4,zv2,zv1,zv12,zv8],[]),([5,zv3,zv4,zv2,zv1,18446727515178967200,zv0],[]),([5,zv3,zv4,zv2,zv1,18446738553244920490,zv0],[]),([5,zv3,zv4,zv2,zv1,18446742977061235200,zv0],[]),([5,zv3,zv4,zv2,zv1,18446743707205675690,zv0],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744069987246626],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072098979840],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072109424640],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_82 : K_82.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_83 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv2,zv1,zv0,zv71],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072244209832],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072266711040],[]),([5,zv3,zv4,zv2,zv1,zv0,zv99],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072275667592],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072277240480],[]),([5,zv3,zv4,zv2,zv1,zv0,zv100],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072277887112],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072277893280],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072277895680],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_83 : K_83.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_84 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv2,zv1,zv0,zv8],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072277917695],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072283466495],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744072362110895],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073187418336],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073355848426],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073389534444],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073407622656],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073418763946],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073420992204],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_84 : K_84.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_85 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv4,zv2,zv1,zv0,18446744073423159296],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073423202986],[]),([5,zv3,zv4,zv2,zv1,zv0,18446744073423211724],[]),([5,zv3,zv4,zv2,zv1,zv0,zv69],[]),([5,zv3,zv4,zv2,zv1,zv124,zv8],[]),([5,zv3,zv4,zv35,zv1,zv0,zv8],[]),([5,zv3,zv4,zv1,zv84,zv37,zv0],[]),([5,zv3,zv4,zv1,zv37,zv0,zv8],[]),([5,zv3,17361641481222616565,zv2,zv1,zv0,zv8],[]),([5,zv3,zv38,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_85 : K_85.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_86 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv3,zv2,zv1,zv84,zv47,zv0],[]),([5,zv3,zv2,zv1,zv47,zv0,zv8],[]),([5,zv3,zv2,zv1,zv13,zv0,zv71],[]),([5,zv125,zv11,zv4,zv2,zv1,zv0],[]),([5,zv50,zv21,zv4,zv2,zv1,zv0],[]),([5,zv50,zv4,zv2,zv1,zv0],[]),([5,zv56,zv48,zv4,zv2,zv1,zv0],[]),([5,zv56,zv4,zv2,zv1,zv0],[]),([5,zv51,zv4,zv2,zv24,zv1,zv0],[]),([5,zv51,zv4,zv2,zv1,zv49,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_86 : K_86.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_87 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv66,zv4,zv43,zv2,zv1,zv0],[]),([5,zv66,zv4,zv2,zv1,zv0,zv25],[]),([5,zv67,zv4,zv43,zv2,zv1,zv0],[]),([5,zv67,zv4,zv2,zv1,zv0,zv25],[]),([5,zv11,zv4,zv116,zv2,zv1,zv0],[]),([5,zv11,zv4,18229670572478745804,zv2,zv1,zv0],[]),([5,zv11,zv4,zv2,zv34,zv1,zv0],[]),([5,zv11,zv4,zv2,zv1,zv39,zv0],[]),([5,zv4,zv2,zv102,zv34,zv1,zv0],[]),([5,zv4,zv2,zv34,18441958925804695278,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_87 : K_87.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_88 : List (List ℕ × List (ℕ × ℕ)) := [([5,zv4,zv2,zv34,zv1,zv0,zv8],[]),([5,zv4,zv2,zv1,zv84,zv39,zv0],[]),([5,zv4,zv2,zv1,zv39,18446725308711104238,zv0],[]),([5,zv4,zv2,zv1,zv39,zv0,zv8],[]),([6,0,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,65535,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,16711935,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,252645135,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,858993459,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv104,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_88 : K_88.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_89 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv104,zv3,zv4,zv2,zv1,zv0],[]),([6,zv104,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv90,zv18,zv3,zv4,zv2,zv1],[]),([6,zv90,zv18,zv3,zv4,zv2,zv1,zv0],[]),([6,zv90,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv90,zv3,zv4,zv2,zv1,zv0],[]),([6,3435973836,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,4042322160,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,4278255360,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,4294901760,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_89 : K_89.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_90 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv18,zv16,zv5,zv3,zv4,zv2],[]),([6,zv18,zv19,zv5,zv3,zv4,zv1],[]),([6,zv18,zv23,zv5,zv3,zv2,zv1],[]),([6,zv18,zv20,zv5,zv4,zv2,zv1],[]),([6,zv18,zv40,zv3,zv4,zv2,zv1],[]),([6,zv18,zv6,zv3,zv4,zv2,zv1],[]),([6,zv18,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv18,zv10,zv3,zv4,zv2,zv1],[]),([6,zv18,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv18,zv9,zv3,zv4,zv2,zv1],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_90 : K_90.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_91 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv18,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv18,zv5,zv3,zv4,zv2,zv1],[]),([6,zv18,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv18,zv3,zv11,zv4,zv2,zv1],[]),([6,zv18,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv18,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv18,zv3,zv4,zv2,zv1,zv8],[]),([6,1095216660735,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,16557098929935,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,56294136361779,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_91 : K_91.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_92 : List (List ℕ × List (ℕ × ℕ)) := [([6,93823560602965,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,187647121205930,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,225176545447116,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,264913582878960,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,280375465148160,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,281470681743360,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv16,zv19,zv5,zv3,zv4,zv0],[]),([6,zv16,zv23,zv5,zv3,zv2,zv0],[]),([6,zv16,zv20,zv5,zv4,zv2,zv0],[]),([6,zv16,zv40,zv3,zv4,zv2,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_92 : K_92.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_93 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv16,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv16,zv6,zv3,zv4,zv2,zv0],[]),([6,zv16,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv16,zv10,zv3,zv4,zv2,zv0],[]),([6,zv16,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv16,zv9,zv3,zv4,zv2,zv0],[]),([6,zv16,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv16,zv5,zv3,zv4,zv2,zv0],[]),([6,zv16,zv87,zv3,zv4,zv2,zv1,zv0],[]),([6,zv16,zv87,zv3,zv4,zv2,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_93 : K_93.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_94 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv16,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv16,zv3,zv11,zv4,zv2,zv0],[]),([6,zv16,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv16,zv3,zv4,zv2,zv0,zv8],[]),([6,281474976710655,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,4222189076152335,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,14355442858917939,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,23925738098196565,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,47851476196393130,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,57421771435671756,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_94 : K_94.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_95 : List (List ℕ × List (ℕ × ℕ)) := [([6,67555025218437360,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,71776119077928960,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,71777214277877760,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv19,zv23,zv5,zv3,zv1,zv0],[]),([6,zv19,zv20,zv5,zv4,zv1,zv0],[]),([6,zv19,zv40,zv3,zv4,zv1,zv0],[]),([6,zv19,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv19,zv6,zv3,zv4,zv1,zv0],[]),([6,zv19,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv19,zv10,zv3,zv4,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_95 : K_95.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_96 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv19,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv19,zv9,zv3,zv4,zv1,zv0],[]),([6,zv19,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv19,zv5,zv3,zv4,zv1,zv0],[]),([6,zv19,zv94,zv3,zv4,zv2,zv1,zv0],[]),([6,zv19,zv94,zv3,zv4,zv1,zv0],[]),([6,zv19,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv19,zv3,zv11,zv4,zv1,zv0],[]),([6,zv19,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv19,zv3,zv4,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_96 : K_96.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_97 : List (List ℕ × List (ℕ × ℕ)) := [([6,71777218572845055,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,72057589759737855,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,217020518514230019,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,361700864190383365,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,723401728380766730,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,868082074056920076,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,1080880403494997760,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,1085086035472220160,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,1085102592318504960,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv23,zv20,zv5,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_97 : K_97.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_98 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv23,zv40,zv3,zv2,zv1,zv0],[]),([6,zv23,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv23,zv6,zv3,zv2,zv1,zv0],[]),([6,zv23,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv23,zv10,zv3,zv2,zv1,zv0],[]),([6,zv23,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv23,zv9,zv3,zv2,zv1,zv0],[]),([6,zv23,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv23,zv5,zv3,zv2,zv1,zv0],[]),([6,zv23,zv95,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_98 : K_98.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_99 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv23,zv95,zv3,zv2,zv1,zv0],[]),([6,zv23,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv23,zv3,zv11,zv2,zv1,zv0],[]),([6,zv23,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv23,zv3,zv2,zv1,zv0,zv8],[]),([6,1085102596613472255,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,1085367506154029055,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,1152657617789587455,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv126,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv126,zv3,zv11,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_99 : K_99.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_100 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv126,zv3,zv4,zv2,zv1,zv0],[]),([6,zv91,zv20,zv3,zv4,zv2,zv1,zv0],[]),([6,zv91,zv20,zv4,zv2,zv1,zv0],[]),([6,zv91,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv91,zv3,zv4,zv2,zv1,zv0],[]),([6,3472328296227680304,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,3674993371882992384,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,3689292520605548544,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,3689348813882916864,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv20,zv40,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_100 : K_100.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_101 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv20,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv20,zv6,zv4,zv2,zv1,zv0],[]),([6,zv20,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv20,zv10,zv4,zv2,zv1,zv0],[]),([6,zv20,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv20,zv9,zv4,zv2,zv1,zv0],[]),([6,zv20,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv20,zv5,zv4,zv2,zv1,zv0],[]),([6,zv20,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv20,zv3,zv4,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_101 : K_101.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_102 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv20,zv11,zv4,zv2,zv1,zv0],[]),([6,zv20,zv4,zv2,zv1,zv0,zv8],[]),([6,3689348818177884159,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,3689573991287357439,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,3746770586177582079,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,4557430888798830399,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,4919131752989213764,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv117,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv117,zv3,zv4,zv2,zv1,zv0],[]),([6,zv118,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_102 : K_102.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_103 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv118,zv3,zv4,zv2,zv1,zv0],[]),([6,zv119,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv119,zv3,zv4,zv2,zv1,zv0],[]),([6,6148914689804861440,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv40,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv40,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv40,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv40,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv40,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv40,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_103 : K_103.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_104 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv40,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,6148914694099828735,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv127,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv127,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv127,zv3,zv4,zv2,zv1,zv0],[]),([6,zv128,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv128,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv128,zv3,zv4,zv2,zv1,zv0],[]),([6,zv129,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv129,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_104 : K_104.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_105 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv129,zv3,zv4,zv2,zv1,zv0],[]),([6,8608480567731124087,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,9259542123273814144,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,9259542123273814144,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,9799982325021313024,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,9799982325021313024,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,9838113388281462784,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,9838113388281462784,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,9838263503687778304,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv77,zv6,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_105 : K_105.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_106 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv77,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv77,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv77,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv77,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv77,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv63,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv63,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv63,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv63,zv3,zv21,zv4,zv2,zv1,zv0],[]),([6,zv63,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_106 : K_106.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_107 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv61,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv61,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv61,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv61,zv3,zv48,zv4,zv2,zv1,zv0],[]),([6,zv61,zv3,zv4,zv2,zv1,zv0],[]),([6,11574427651397386240,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,11574427651397386240,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv9,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_107 : K_107.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_108 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv6,zv72,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv5,zv3,zv14,zv2,zv1,zv0],[]),([6,zv6,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv5,zv3,zv2,zv1,zv13,zv0],[]),([6,zv6,zv41,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv15,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv27,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv44,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv51,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_108 : K_108.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_109 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv6,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv21,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv48,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv14,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv14,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv73,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv43,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv30,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv42,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_109 : K_109.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_110 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv6,zv3,zv4,zv2,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,18420003542893920160,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv74,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv24,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv68,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv36,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,18446639212082995360,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv75,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv49,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_110 : K_110.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_111 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv6,zv3,zv4,zv2,zv1,zv13,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv54,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv0],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv71],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv25],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv55],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv28],[]),([6,zv6,zv3,zv4,zv2,zv1,zv0,zv60],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_111 : K_111.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_112 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv6,zv3,zv73,zv2,zv1,zv0],[]),([6,zv6,zv3,zv2,zv1,zv13,zv0],[]),([6,zv76,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv76,zv3,zv4,zv43,zv2,zv1,zv0],[]),([6,zv76,zv3,zv4,zv2,zv1,zv0],[]),([6,zv88,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv88,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv88,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv88,zv3,zv4,zv30,zv2,zv1,zv0],[]),([6,zv88,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_112 : K_112.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_113 : List (List ℕ × List (ℕ × ℕ)) := [([6,12249977903424471040,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,12249977903424471040,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv72,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv41,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv15,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv27,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv44,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_113 : K_113.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_114 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv10,zv3,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv66,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv21,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv48,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv14,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,18082228416801733360,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv73,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv43,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_114 : K_114.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_115 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv10,zv3,zv4,zv30,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv42,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv74,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv24,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv68,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv36,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,18446649520004508160,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv75,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_115 : K_115.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_116 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv10,zv3,zv4,zv2,zv1,zv49,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv13,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv54,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0,zv0],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0,zv99],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0,zv25],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0,zv55],[]),([6,zv10,zv3,zv4,zv2,zv1,zv0,zv28],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_116 : K_116.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_117 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv10,zv3,zv4,zv2,zv1,zv0,zv60],[]),([6,zv10,zv3,zv4,zv74,zv1,zv0],[]),([6,zv92,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv92,zv3,zv4,zv2,zv24,zv1,zv0],[]),([6,zv92,zv3,zv4,zv2,zv1,zv0],[]),([6,zv93,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv93,zv3,zv4,zv2,zv68,zv1,zv0],[]),([6,zv93,zv3,zv4,zv2,zv1,zv0],[]),([6,12297641732488560640,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,12297641732488560640,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_117 : K_117.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_118 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv9,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv72,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv41,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv15,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv27,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv44,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv67,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv11,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_118 : K_118.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_119 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv9,zv3,zv21,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv48,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv14,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv89,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv73,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv43,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv30,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv42,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_119 : K_119.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_120 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv9,zv3,zv4,zv2,18422817605466914560,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv74,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv24,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv68,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv36,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv75,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv49,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv13,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv54,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_120 : K_120.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_121 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv9,zv3,zv4,zv2,zv1,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv0],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv100],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv25],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv55],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv28],[]),([6,zv9,zv3,zv4,zv2,zv1,zv0,zv60],[]),([6,zv9,zv3,zv4,zv2,zv75,zv0],[]),([6,zv105,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_121 : K_121.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_122 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv105,zv3,zv4,zv2,zv1,zv49,zv0],[]),([6,zv105,zv3,zv4,zv2,zv1,zv0],[]),([6,zv80,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv80,zv3,zv4,zv2,zv1,zv13,zv0],[]),([6,zv80,zv3,zv4,zv2,zv1,zv0],[]),([6,zv106,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv106,zv3,zv4,zv2,zv1,zv54,zv0],[]),([6,zv106,zv3,zv4,zv2,zv1,zv0],[]),([6,zv72,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv72,zv3,zv11,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_122 : K_122.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_123 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv72,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv72,zv3,zv4,zv2,zv1,zv8],[]),([6,12297829381900372104,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv79,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv79,zv3,zv4,zv2,zv1,zv0],[]),([6,zv79,zv3,zv4,zv2,zv1,zv0,zv55],[]),([6,zv81,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv81,zv3,zv4,zv2,zv1,zv0],[]),([6,zv81,zv3,zv4,zv2,zv1,zv0,zv28],[]),([6,zv82,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_123 : K_123.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_124 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv82,zv3,zv4,zv2,zv1,zv0],[]),([6,zv82,zv3,zv4,zv2,zv1,zv0,zv60],[]),([6,zv5,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,12297829383904690175,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv87,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv94,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv95,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,13527612320720337851,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,13835269164735971328,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,13889101254044418048,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_124 : K_124.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_125 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,13889313181676863488,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv41,zv15,zv4,zv2,zv1,zv0],[]),([6,zv5,zv41,zv27,zv4,zv2,zv1,zv0],[]),([6,zv5,zv41,zv3,zv21,zv2,zv1,zv0],[]),([6,zv5,zv41,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv41,zv4,zv2,zv1,zv0,zv25],[]),([6,zv5,14468034567615334600,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,14699749187159851008,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,14699973484109365248,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv15,zv44,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_125 : K_125.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_126 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv15,zv3,zv21,zv4,zv1,zv0],[]),([6,zv5,zv15,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv15,zv4,zv2,zv24,zv1,zv0],[]),([6,zv5,zv15,zv4,zv2,zv1,zv49,zv0],[]),([6,zv5,zv15,zv4,zv24,zv1,zv0],[]),([6,zv5,14738254668489084040,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv57,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv57,zv4,zv2,zv68,zv1,zv0],[]),([6,zv5,zv57,zv4,zv2,zv1,zv0],[]),([6,zv5,14757170078986272768,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_126 : K_126.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_127 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv27,zv44,zv4,zv2,zv1,zv0],[]),([6,zv5,zv27,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv27,zv3,zv38,zv2,zv1,zv0],[]),([6,zv5,zv27,zv4,zv2,zv24,zv1,zv0],[]),([6,zv5,zv27,zv4,zv2,zv1,zv49,zv0],[]),([6,zv5,zv27,zv4,zv2,zv49,zv0],[]),([6,zv5,14757320200119158920,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv26,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv26,zv4,zv2,zv1,zv13,zv0],[]),([6,zv5,zv26,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_127 : K_127.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_128 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,14757394382794312704,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv44,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv44,zv3,zv4,zv35,zv1,zv0],[]),([6,zv5,zv44,zv4,zv2,zv1,zv0,zv25],[]),([6,zv5,zv44,zv4,zv2,zv1,zv25],[]),([6,zv5,zv120,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,14757395258765525184,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv32,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv32,zv4,zv2,zv1,zv0],[]),([6,zv5,zv32,zv4,zv2,zv1,zv0,zv28],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_128 : K_128.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_129 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv45,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv45,zv4,zv2,zv1,zv0],[]),([6,zv5,zv45,zv4,zv2,zv1,zv0,zv60],[]),([6,zv5,zv3,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,14757395259826634751,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,14757451553104003071,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,14771750701826559231,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,14974415777481871311,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv125,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv70,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_129 : K_129.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_130 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv107,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv51,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv62,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv108,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv66,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv96,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv97,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv67,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,17216961131453612032,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv98,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_130 : K_130.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_131 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,17216961134889585868,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,17293822573129236480,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,17294086451893370880,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv21,zv14,zv2,zv1,zv0],[]),([6,zv5,zv3,zv21,zv4,zv30,zv1,zv0],[]),([6,zv5,zv3,zv21,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv21,zv4,zv1,zv0,zv28],[]),([6,zv5,zv3,zv21,zv2,zv1,zv13,zv0],[]),([6,zv5,zv3,17339123139398922400,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_131 : K_131.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_132 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv17,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv17,zv2,zv24,zv1,zv0],[]),([6,zv5,zv3,zv17,zv2,zv1,zv0],[]),([6,zv5,zv3,17361376563513262080,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv48,zv14,zv2,zv1,zv0],[]),([6,zv5,zv3,zv48,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv48,zv2,zv1,zv13,zv0],[]),([6,zv5,zv3,zv48,zv2,zv13,zv0],[]),([6,zv5,zv3,17361553176610775200,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,17361588498421825728,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_132 : K_132.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_133 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,17361640450346250240,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv14,zv4,zv2,zv36,zv1],[]),([6,zv5,zv3,zv14,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv14,zv43,zv2,zv1,zv0],[]),([6,zv5,zv3,zv14,zv2,zv1,zv0,zv55],[]),([6,zv5,zv3,zv14,zv2,zv1,zv55],[]),([6,zv5,zv3,zv7,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv7,zv2,zv1,zv0],[]),([6,zv5,zv3,zv7,zv2,zv1,zv0,zv8],[]),([6,zv5,zv3,17361641480329937088,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_133 : K_133.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_134 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv52,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv52,zv2,zv1,zv0],[]),([6,zv5,zv3,zv52,zv2,zv1,zv0,zv28],[]),([6,zv5,zv3,zv53,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv53,zv2,zv1,zv0],[]),([6,zv5,zv3,zv53,zv2,zv1,zv0,zv60],[]),([6,zv5,zv3,zv4,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,17361641481391046655,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,17361658038237331455,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,17365863670214553855,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_134 : K_134.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_135 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,17578661999652631539,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,17723342345328784885,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,17940362863843014904,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18014673391583296000,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18062524867779689130,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18082228416801733360,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18084767257870336000,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18084954904991541930,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv89,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18085043205308416000,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_135 : K_135.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_136 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv101,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18085043209350738160,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv73,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv33,zv43,zv1,zv0],[]),([6,zv5,zv3,zv4,zv33,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv33,zv1,zv0],[]),([6,zv5,zv3,zv4,zv116,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18226345803934399728,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18229445395933298688,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18229670572478745804,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_136 : K_136.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_137 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv38,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18229723550950883328,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18229723554386857164,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18229723554993205488,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv43,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18374403900871474942,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18374686479671623680,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv30,zv42,zv1,zv0],[]),([6,zv5,zv3,zv4,zv30,zv2,zv36,zv0],[]),([6,zv5,zv3,zv4,zv30,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_137 : K_137.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_138 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv30,zv24,zv1,zv0],[]),([6,zv5,zv3,zv4,zv30,zv1,zv54,zv0],[]),([6,zv5,zv3,zv4,18374873400926579200,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18374910784321932288,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv31,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv31,zv1,zv13,zv0],[]),([6,zv5,zv3,zv4,zv31,zv1,zv0],[]),([6,zv5,zv3,zv4,zv42,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv42,zv1,zv0,zv28],[]),([6,zv5,zv3,zv4,zv42,zv1,zv28],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_138 : K_138.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_139 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv64,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18374966858559310848,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,18374966859163299840,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv46,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv46,zv1,zv0],[]),([6,zv5,zv3,zv4,zv46,zv1,zv0,zv60],[]),([6,zv5,zv3,zv4,zv2,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18374966859431673855,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18374967954631622655,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18379189048491114255,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_139 : K_139.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_140 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,18389322302273879859,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18398892597513158485,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18413248040372076424,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18420003542893920160,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18422537230001766400,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18422724877122972330,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18422817605466914560,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18422818331321958400,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv102,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18422818335600213760,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_140 : K_140.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_141 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv74,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18429010879589711808,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18432107379212156928,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18432332555757604044,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18432387754677305088,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18432388626559008768,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv34,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv35,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv24,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18441958926089912302,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_141 : K_141.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_142 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,18442240478376099840,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18442505391958978800,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18442520853841248000,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18442521880339415040,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18442521884381737200,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18442521884617670400,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv68,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18445336677350834170,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18445899635894321148,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv36,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_142 : K_142.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_143 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv83,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18446462602168762368,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,18446462602775101440,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv22,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv22,zv0],[]),([6,zv5,zv3,zv4,zv2,zv22,zv0,zv28],[]),([6,zv5,zv3,zv4,zv2,zv1,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446462603027808255,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446463698244403455,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446479160126672655,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_143 : K_143.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_144 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,18446518897164104499,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446556426588345685,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446612720724707464,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446639212082995360,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446649520004508160,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446650245854003200,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv84,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446650250148904960,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv75,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446674533894045888,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_144 : K_144.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_145 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,18446686903399861248,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446687775278235648,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv39,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446687779573137408,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv49,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446725308997431022,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446726485818470400,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv12],[]),([6,zv5,zv3,zv4,zv2,zv1,zv12,zv13],[]),([6,zv5,zv3,zv4,zv2,zv1,zv12,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_145 : K_145.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_146 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,zv47,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446727516610560000,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv13,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446738554676574970,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446740762289765628,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446742974197923840,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv37,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446742978492825600,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv54,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446743708637331370,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_146 : K_146.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_147 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,18446743854666219468,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,18446744009285042160,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv0],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744069414649855],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744069431296255],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744069667229455],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744070273577779],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv124],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744071705233544],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_147 : K_147.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_148 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,zv0,zv71],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv99],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv100],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744072648442048],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744072837188608],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744072850505728],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv25],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv69],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073441177600],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_148 : K_148.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_149 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073456844800],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv55],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv121],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073659022588],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073692774400],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv28],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv122],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073706209228],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073708568560],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,zv60],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_149 : K_149.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_150 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv4,zv2,zv1,zv0,zv123],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709538508],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709547760],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709551360],[]),([6,zv5,zv3,zv4,zv2,zv1,zv0,18446744073709551615],[]),([6,zv5,zv3,zv4,zv35,zv1,zv0],[]),([6,zv5,zv3,zv4,zv24,zv1,zv0,zv28],[]),([6,zv5,zv3,zv4,zv36,zv1,zv37,zv0],[]),([6,zv5,zv3,zv4,zv1,zv37,zv0],[]),([6,zv5,zv3,zv4,zv1,zv54,zv0,zv28],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_150 : K_150.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_151 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv3,zv38,zv2,zv1,zv0],[]),([6,zv5,zv3,zv43,zv2,zv1,zv13,zv0],[]),([6,zv5,zv3,zv2,zv36,zv1,zv47,zv0],[]),([6,zv5,zv3,zv2,zv1,zv47,zv0],[]),([6,zv5,zv3,zv2,zv1,zv13,zv0,zv55],[]),([6,zv5,zv4,zv42,zv2,zv34,zv1,zv0],[]),([6,zv5,zv4,zv2,zv34,zv1,zv0],[]),([6,zv5,zv4,zv2,zv24,zv1,zv0,zv25],[]),([6,zv5,zv4,zv2,zv36,zv1,zv39,zv0],[]),([6,zv5,zv4,zv2,zv1,zv39,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_151 : K_151.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_152 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv5,zv4,zv2,zv1,zv49,zv0,zv25],[]),([6,zv87,zv3,zv4,zv2,zv1,zv0],[]),([6,zv94,zv3,zv4,zv2,zv1,zv0],[]),([6,zv95,zv3,zv4,zv2,zv1,zv0],[]),([6,zv41,zv3,zv107,zv4,zv2,zv1,zv0],[]),([6,zv41,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv41,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv15,zv3,zv108,zv4,zv2,zv1,zv0],[]),([6,zv15,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv15,zv3,zv4,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_152 : K_152.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_153 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv27,zv3,zv97,zv4,zv2,zv1,zv0],[]),([6,zv27,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv27,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv44,zv3,zv98,zv4,zv2,zv1,zv0],[]),([6,zv44,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv44,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv120,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv125,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_153 : K_153.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_154 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv70,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv70,zv4,zv2,zv1,zv0],[]),([6,zv3,zv107,zv4,zv2,zv1,zv0],[]),([6,zv3,zv51,zv4,zv2,zv1,zv0],[]),([6,zv3,zv62,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv62,zv4,zv2,zv1,zv0],[]),([6,zv3,zv108,zv4,zv2,zv1,zv0],[]),([6,zv3,zv66,zv4,zv2,zv1,zv0],[]),([6,zv3,zv96,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv96,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_154 : K_154.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_155 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv97,zv4,zv2,zv1,zv0],[]),([6,zv3,zv67,zv4,zv2,zv1,zv0],[]),([6,zv3,17216961131453612032,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv98,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv21,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv48,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv14,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv73,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_155 : K_155.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_156 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv11,zv4,zv43,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,18374403900871474942,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv30,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv42,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv74,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv24,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,18441958926089912302,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv68,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv36,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_156 : K_156.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_157 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv11,zv4,zv2,zv1,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv75,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv49,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,18446725308997431022,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv13,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv54,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0,zv0],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0,zv25],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_157 : K_157.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_158 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv11,zv4,zv2,zv1,zv0,zv69],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0,zv55],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0,zv28],[]),([6,zv3,zv11,zv4,zv2,zv1,zv0,zv60],[]),([6,zv3,zv21,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv48,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv14,zv4,zv101,zv2,zv1,zv0],[]),([6,zv3,zv14,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv7,zv4,zv2,zv1,zv0],[]),([6,zv3,zv7,zv4,zv2,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_158 : K_158.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_159 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv7,zv2,zv1,zv0],[]),([6,zv3,zv7,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv101,zv2,zv1,zv0],[]),([6,zv3,zv4,zv73,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv43,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv30,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv42,zv2,zv102,zv1,zv0],[]),([6,zv3,zv4,zv42,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv64,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_159 : K_159.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_160 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv4,zv64,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv102,zv1,zv0],[]),([6,zv3,zv4,zv2,zv74,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv24,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv68,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv36,zv1,zv84,zv0],[]),([6,zv3,zv4,zv2,zv36,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv83,zv1,zv0],[]),([6,zv3,zv4,zv2,zv83,zv1,zv0,zv8],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_160 : K_160.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_161 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv4,zv2,zv1,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv84,zv0],[]),([6,zv3,zv4,zv2,zv1,zv75,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv49,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv13,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv54,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv0,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv0,zv124],[]),([6,zv3,zv4,zv2,zv1,zv0,zv71],[]),([6,zv3,zv4,zv2,zv1,zv0,zv99],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_161 : K_161.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_162 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv4,zv2,zv1,zv0,zv100],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv8],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv25],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv69],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv55],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv121],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv28],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv122],[]),([6,zv3,zv4,zv2,zv1,zv0,zv8,zv60],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_162 : K_162.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_163 : List (List ℕ × List (ℕ × ℕ)) := [([6,zv3,zv4,zv2,zv1,zv0,zv8,zv123],[]),([6,zv3,zv4,zv2,zv1,zv0,zv25,zv69],[]),([6,zv3,zv4,zv2,zv1,zv0,zv69],[]),([7,zv18,zv5,zv3,zv4,zv2,zv1],[]),([7,zv18,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv16,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv16,zv5,zv3,zv4,zv2,zv0],[]),([7,zv19,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv19,zv5,zv3,zv4,zv1,zv0],[]),([7,zv23,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_163 : K_163.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_164 : List (List ℕ × List (ℕ × ℕ)) := [([7,zv23,zv5,zv3,zv2,zv1,zv0],[]),([7,zv20,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv20,zv5,zv4,zv2,zv1,zv0],[]),([7,zv40,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv40,zv3,zv4,zv2,zv1,zv0],[]),([7,zv77,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv6,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv6,zv3,zv4,zv2,zv1,zv0],[]),([7,zv10,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv10,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_164 : K_164.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_165 : List (List ℕ × List (ℕ × ℕ)) := [([7,zv9,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv9,zv3,zv4,zv2,zv1,zv0],[]),([7,zv72,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv41,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv15,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv27,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv44,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv11,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_165 : K_165.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_166 : List (List ℕ × List (ℕ × ℕ)) := [([7,zv5,zv3,zv21,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv48,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv14,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv73,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv43,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv30,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv42,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv74,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_166 : K_166.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_167 : List (List ℕ × List (ℕ × ℕ)) := [([7,zv5,zv3,zv4,zv2,zv24,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv68,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv36,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv75,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv49,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv13,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv54,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv0],[]),([7,zv5,zv3,zv4,zv2,zv1,zv0,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_167 : K_167.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_168 : List (List ℕ × List (ℕ × ℕ)) := [([7,zv5,zv3,zv4,zv2,zv1,zv0,zv8],[]),([7,zv5,zv3,zv4,zv2,zv1,zv0,zv25],[]),([7,zv5,zv3,zv4,zv2,zv1,zv0,zv55],[]),([7,zv5,zv3,zv4,zv2,zv1,zv0,zv28],[]),([7,zv5,zv3,zv4,zv2,zv1,zv0,zv60],[]),([7,zv3,zv11,zv4,zv2,zv1,zv0],[]),([7,zv3,zv4,zv2,zv1,zv0,zv8],[]),([8,zv5,zv3,zv4,zv2,zv1,zv0],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_168 : K_168.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
def K_group_0 : List (List ℕ × List (ℕ × ℕ)) := K_0 ++ K_1 ++ K_2 ++ K_3 ++ K_4 ++ K_5 ++ K_6 ++ K_7 ++ K_8 ++ K_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_0 : K_group_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_0, List.all_append, c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, Bool.and_self]
def K_group_1 : List (List ℕ × List (ℕ × ℕ)) := K_10 ++ K_11 ++ K_12 ++ K_13 ++ K_14 ++ K_15 ++ K_16 ++ K_17 ++ K_18 ++ K_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_1 : K_group_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_1, List.all_append, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, Bool.and_self]
def K_group_2 : List (List ℕ × List (ℕ × ℕ)) := K_20 ++ K_21 ++ K_22 ++ K_23 ++ K_24 ++ K_25 ++ K_26 ++ K_27 ++ K_28 ++ K_29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_2 : K_group_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_2, List.all_append, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, Bool.and_self]
def K_group_3 : List (List ℕ × List (ℕ × ℕ)) := K_30 ++ K_31 ++ K_32 ++ K_33 ++ K_34 ++ K_35 ++ K_36 ++ K_37 ++ K_38 ++ K_39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_3 : K_group_3.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_3, List.all_append, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, Bool.and_self]
def K_group_4 : List (List ℕ × List (ℕ × ℕ)) := K_40 ++ K_41 ++ K_42 ++ K_43 ++ K_44 ++ K_45 ++ K_46 ++ K_47 ++ K_48 ++ K_49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_4 : K_group_4.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_4, List.all_append, c_40, c_41, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, Bool.and_self]
def K_group_5 : List (List ℕ × List (ℕ × ℕ)) := K_50 ++ K_51 ++ K_52 ++ K_53 ++ K_54 ++ K_55 ++ K_56 ++ K_57 ++ K_58 ++ K_59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_5 : K_group_5.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_5, List.all_append, c_50, c_51, c_52, c_53, c_54, c_55, c_56, c_57, c_58, c_59, Bool.and_self]
def K_group_6 : List (List ℕ × List (ℕ × ℕ)) := K_60 ++ K_61 ++ K_62 ++ K_63 ++ K_64 ++ K_65 ++ K_66 ++ K_67 ++ K_68 ++ K_69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_6 : K_group_6.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_6, List.all_append, c_60, c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69, Bool.and_self]
def K_group_7 : List (List ℕ × List (ℕ × ℕ)) := K_70 ++ K_71 ++ K_72 ++ K_73 ++ K_74 ++ K_75 ++ K_76 ++ K_77 ++ K_78 ++ K_79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_7 : K_group_7.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_7, List.all_append, c_70, c_71, c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, Bool.and_self]
def K_group_8 : List (List ℕ × List (ℕ × ℕ)) := K_80 ++ K_81 ++ K_82 ++ K_83 ++ K_84 ++ K_85 ++ K_86 ++ K_87 ++ K_88 ++ K_89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_8 : K_group_8.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_8, List.all_append, c_80, c_81, c_82, c_83, c_84, c_85, c_86, c_87, c_88, c_89, Bool.and_self]
def K_group_9 : List (List ℕ × List (ℕ × ℕ)) := K_90 ++ K_91 ++ K_92 ++ K_93 ++ K_94 ++ K_95 ++ K_96 ++ K_97 ++ K_98 ++ K_99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_9 : K_group_9.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_9, List.all_append, c_90, c_91, c_92, c_93, c_94, c_95, c_96, c_97, c_98, c_99, Bool.and_self]
def K_group_10 : List (List ℕ × List (ℕ × ℕ)) := K_100 ++ K_101 ++ K_102 ++ K_103 ++ K_104 ++ K_105 ++ K_106 ++ K_107 ++ K_108 ++ K_109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_10 : K_group_10.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_10, List.all_append, c_100, c_101, c_102, c_103, c_104, c_105, c_106, c_107, c_108, c_109, Bool.and_self]
def K_group_11 : List (List ℕ × List (ℕ × ℕ)) := K_110 ++ K_111 ++ K_112 ++ K_113 ++ K_114 ++ K_115 ++ K_116 ++ K_117 ++ K_118 ++ K_119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_11 : K_group_11.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_11, List.all_append, c_110, c_111, c_112, c_113, c_114, c_115, c_116, c_117, c_118, c_119, Bool.and_self]
def K_group_12 : List (List ℕ × List (ℕ × ℕ)) := K_120 ++ K_121 ++ K_122 ++ K_123 ++ K_124 ++ K_125 ++ K_126 ++ K_127 ++ K_128 ++ K_129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_12 : K_group_12.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_12, List.all_append, c_120, c_121, c_122, c_123, c_124, c_125, c_126, c_127, c_128, c_129, Bool.and_self]
def K_group_13 : List (List ℕ × List (ℕ × ℕ)) := K_130 ++ K_131 ++ K_132 ++ K_133 ++ K_134 ++ K_135 ++ K_136 ++ K_137 ++ K_138 ++ K_139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_13 : K_group_13.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_13, List.all_append, c_130, c_131, c_132, c_133, c_134, c_135, c_136, c_137, c_138, c_139, Bool.and_self]
def K_group_14 : List (List ℕ × List (ℕ × ℕ)) := K_140 ++ K_141 ++ K_142 ++ K_143 ++ K_144 ++ K_145 ++ K_146 ++ K_147 ++ K_148 ++ K_149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_14 : K_group_14.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_14, List.all_append, c_140, c_141, c_142, c_143, c_144, c_145, c_146, c_147, c_148, c_149, Bool.and_self]
def K_group_15 : List (List ℕ × List (ℕ × ℕ)) := K_150 ++ K_151 ++ K_152 ++ K_153 ++ K_154 ++ K_155 ++ K_156 ++ K_157 ++ K_158 ++ K_159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_15 : K_group_15.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_15, List.all_append, c_150, c_151, c_152, c_153, c_154, c_155, c_156, c_157, c_158, c_159, Bool.and_self]
def K_group_16 : List (List ℕ × List (ℕ × ℕ)) := K_160 ++ K_161 ++ K_162 ++ K_163 ++ K_164 ++ K_165 ++ K_166 ++ K_167 ++ K_168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_group_16 : K_group_16.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K_group_16, List.all_append, c_160, c_161, c_162, c_163, c_164, c_165, c_166, c_167, c_168, Bool.and_self]
def K : List (List ℕ × List (ℕ × ℕ)) := K_group_0 ++ K_group_1 ++ K_group_2 ++ K_group_3 ++ K_group_4 ++ K_group_5 ++ K_group_6 ++ K_group_7 ++ K_group_8 ++ K_group_9 ++ K_group_10 ++ K_group_11 ++ K_group_12 ++ K_group_13 ++ K_group_14 ++ K_group_15 ++ K_group_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hK : T_cert.toList = K.map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hA : K.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by
  simp only [K, List.all_append, c_group_0, c_group_1, c_group_2, c_group_3, c_group_4, c_group_5, c_group_6, c_group_7, c_group_8, c_group_9, c_group_10, c_group_11, c_group_12, c_group_13, c_group_14, c_group_15, c_group_16, Bool.and_self]
theorem hT : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true := cover T_cert K hK hA
def fn (x : Fin 6 → Bool) : Bool := (zv29 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fn t → 9 ≤ t :=
  lb_cert fn L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 8 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (26 : ℕ).testBit k.val), by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT (by decide +kernel)

end PEqualNP.Outside.V_meta_105650__k10.Frontier

namespace PEqualNP.Outside.V_meta_105650__k10.Lift

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920630111839879333957938970624 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446727310116651008 : ℕ).testBit (tableIndex x)

/- Adapted from s66lem, open-goat/pequalnp-proofs PR 77908, commit 40b9c4dbdf981467fb1e296782c5ddb241efecd9, Apache-2.0. -/

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega




theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 9 ≤ t := PEqualNP.Outside.V_meta_105650__k10.Frontier.lower
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (26 : ℕ).testBit k.val), by decide⟩
    9 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_105650__k10.Lift

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_105650__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920630111839879333957938970624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920630111839879333957938970624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  constructor
  · let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [PEqualNP.MetaComplexity.FanInTwo, c]
    · decide
    · decide +kernel
  · exact PEqualNP.Outside.V_meta_105650__k10.Lift.lower_0
