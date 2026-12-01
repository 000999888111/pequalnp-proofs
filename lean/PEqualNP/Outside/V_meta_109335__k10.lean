import PEqualNP.Defs
import Mathlib.Tactic

namespace PEqualNP.Outside.V_meta_109335__k10

def packedWords (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc limb => Nat.lor (Nat.shiftLeft acc 64) limb) 0

end PEqualNP.Outside.V_meta_109335__k10

namespace PEqualNP.Outside.V_meta_109335__k10

namespace Leaf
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
    let e := PT s j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  HT s (hk zs)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN : Nat → Nat) (HT PT : Nat → Nat → Nat)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen HT) id pool s i = true) :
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

def target : BFn 7 := fun x => ((Nat.lor (Nat.shiftLeft 18446740762289697008 64) 18441955481521680384) : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 18, 18, 18, 18, 20, 20, 20, 22, 22, 22, 22, 32, 33, 33, 36, 36, 36, 37, 37, 37, 37, 40, 40, 40, 41, 41, 41, 48, 48, 48, 48, 52, 52, 52, 52, 64, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 80, 80, 96, 96, 96, 97, 97, 97, 104, 104, 104, 105, 105, 105, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 22, 22, 22, 22, 37, 37, 37, 37, 37, 37, 37, 52, 52, 52, 52, 52, 52, 52, 75, 75, 75, 75, 75, 75, 75, 80, 80, 80, 80, 80, 105, 105, 105, 105, 105, 105, 105, 17, 34, 19, 35, 12, 68, 13, 21, 69, 14, 38, 70, 15, 23, 39, 71, 12, 24, 13, 25, 14, 26, 42, 15, 27, 43, 17, 24, 19, 26, 50, 82, 21, 28, 84, 23, 30, 54, 86, 34, 35, 49, 38, 44, 100, 39, 45, 53, 101, 42, 44, 56, 43, 45, 57, 49, 50, 56, 112, 53, 54, 60, 116, 68, 69, 81, 70, 82, 98, 71, 83, 99, 76, 88, 77, 89, 78, 90, 106, 79, 91, 107, 81, 82, 84, 88, 112, 98, 100, 112, 99, 101, 113, 106, 108, 120, 107, 109, 121, 12, 17, 24, 34, 68, 82, 112, 12, 17, 24, 34, 68, 82, 112, 12, 17, 24, 34, 68, 82, 112, 12, 17, 24, 34, 68, 82, 112, 12, 17, 24, 34, 68, 82, 112, 12, 17, 24, 34, 68, 12, 17, 24, 34, 68, 82, 112]
def roots : List Nat := [(PEqualNP.Outside.V_meta_109335__k10.packedWords [0x42040810, 0x205c701e338c23c7, 0x8c245e33c737f83f, 0x80fe03ff1c038ce3, 0x71e300038cf1cd]), (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x50850a142, 0x8504922fc3f04448, 0x97e3cfc3f838003f, 0x8001fff80003f0fc, 0x78f3f0fe0e]), (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x231224489, 0x122924425497e097, 0xf1fc0257ffc00000, 0x7ffffff800000000, 0x7801fc7f0000fff0]), (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xa50a1428, 0x50bf808ffc0089f9, 0x2048affc4943f83f, 0x80000007e003ff00, 0x7e000003ff0000]), (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xcc6cd9b36, 0x6cd249f4a929ff22, 0x9fff4a8821407c0, 0x7f01fc00007c0000, 0x7f80007ffc000000]), (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x908912244, 0x891fff090241ffff, 0xfe810901102bf800, 0x7ffe0007ff800000, 0x7fffff8000000000]), (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xe10e1c387, 0xe1fffffffff1004, 0x411200022483ffff, 0x80000007ffffffff, 0x8000000000000000])]

def count : Nat → Nat
  | 9 => 1
  | 8 => 67
  | 7 => 912
  | 6 => 1086
  | 5 => 333
  | 4 => 28
  | 3 => 3
  | _ => 0

def parents_8 (i : Nat) : Nat := fld (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xf63e13000, 0xf64e30f50e61e627, 0x63e63403f60f13f4, 0x5405f12104400102, 0x103402e45e41503f, 0x42e53e64506f41e6, 0xe20106105f10501, 0xe50e23e52f65f53f, 0x51e12f62502a40f2, 0x3505f43404e65101, 0xe42f20f40100b30e, 0x40504e51401e10f5, 0x2f61e43406500f30]) 12 i

def parents_7_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x33680dc4, 0xa3020010013604, 0x5d8188b028d1000b, 0x6825840df5a82070, 0x32ce40240003d302, 0xa6074c20011804b0, 0x823bb0502c0a4e80, 0xd5d03964034420c5, 0x1c105f90bb70514e, 0xea81819350316e60, 0x54c0ab1c0cb71806, 0xb4050642180002d3, 0x8277026f6e2a4400, 0xb8396e1512eea6d, 0x80cb7a800a4010ee, 0xa404100b02206027, 0x36601ddd019908bf, 0x450d4a00edc55103, 0x850002dc24594120, 0xdb024b5056e0c2d0, 0x145f3016f1315680, 0x19dd0a538017012d, 0xca8268c09db80270, 0x308c0f09818e383c, 0x26052020420d80d3, 0x8316e612ca0c7694, 0xf5b0101030aeea2, 0xc14bb029a604342, 0xcdc5bb0396f12, 0xb6c202dc818003b, 0x100374c0ebc14239, 0x2a672675c0a96d80, 0xd3028aa712b4a05d, 0xc19d7020bf30674c, 0xf0c0df59827a701, 0x56e05d8085fa00aa, 0x410a4426980cb083, 0xbf231820821c153, 0xb828b10414ec00dd, 0xc42b81ac30458e0a, 0xf2c0c7da027b7004, 0xdc835b003b0, 0x32c20a040012da03, 0xb37018e067e94000, 0xd60306ec04440, 0x45310ab3130c065, 0x940855309db406ac, 0x866dc0353803750])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x4b6e015c, 0x109bb8b3a70336c0, 0xe4cc02503c22052d, 0xe4035c11ddb00260, 0x74620a49dd4e3019, 0x142006d810c3, 0x3916067348066d4, 0x75303f607076265, 0xbc901b018d703482, 0x884155b82a0706, 0x7b4e0ea810a381b9, 0x7303c6e074400d91, 0xa67152f4e045c99, 0x18818f0001c00064, 0xc84f1a810763836a, 0x8c41105b819b302, 0xde2b084005db0ad7, 0x5014c028c851081, 0x96405056a411818e, 0xda81522110ec0004, 0x61301a21047ec06, 0x2c044391b51001e, 0xeea39dd0e302b360, 0x45b60a00885b5280, 0x47061160af2dc01d, 0x2837604414a07281, 0x16b833a5002cea03, 0xad48c30304707662, 0xdd8182b022d321, 0x74803400005b80e, 0xa702ee042fd845f1, 0xba100166c2b6dc1, 0xfb0327a4034e0a30, 0x1d701057050d48, 0xc048d81a66055, 0x6c0a25810f880426, 0x76b4e002d80c383, 0x39b5017ec81081c0, 0x51080b614ec0a3ad, 0xc06bbabaf0214ee0, 0x78d80b7918be6218, 0xec6aadc85f31ad10, 0x124242dd84a3018, 0xbe615f40c95d405a, 0xa6a7075c0cadc0, 0x9d9828da7010e06e, 0xdc0c45a000a50544, 0xa02dc4500014602])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x7446469, 0xc15b03847044c40c, 0x89d905fa81e00011, 0x6c0fe80c4d3815b4, 0x4f6805bd810bba0, 0x510040ee83adc4fb, 0xba85b703f6c069c0, 0xd530206b303ce60d, 0xd80d808200b523a0, 0x1ad40adb888b70, 0x2c0e4d80d78821b, 0xb624d4060a989438, 0x19b37104e0eaa80d, 0x25a01e77117c80ac, 0x81c0d28b372408c0, 0x8d980cd80000a511, 0x680d84002b0188b, 0x215366005c187302, 0x7b6002e062d4021, 0x302206037668059d, 0x814382c1b300ec06, 0x158915b839d7750d, 0x6e026d4978819130, 0x6116a629c9013821, 0x700013660fad009b, 0x28e2210f6845bd9, 0xb7120a3503c6807, 0x1c99ed30083032a6, 0xe220dc1d981a4b60, 0x52ee02e9014db01b, 0x771066806c400510, 0x81500042c066ed04, 0xd3ba8970402e042c, 0x400edb03ae0376e8, 0x3edc00518940002, 0xdec25edc0ab01997, 0x74154a22ad845f18, 0x1270530e4a028c0b, 0xbba0c60422e0c81c, 0x8b7313bb0326e08, 0x16d4c55a8146052d, 0xcc659d901d900aa6, 0x2aee25b9902302a, 0xb502ec087ed013d, 0xb0164044cc0c51dd, 0x425a98ab71536805, 0x6d4851a0297300c2, 0x10a814f5b819a70])
  | 3 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x1f4e03e9, 0x805f98b760552660, 0xaad05780015b7082, 0xe6015805d7830b50, 0x55ae0611c518bba4, 0x1330114e42a9c143, 0x838aa402ce262fd0, 0x5ad020be2006e06d, 0xa980b1a02b6024c4, 0x4306dc183b19fb70, 0x822004981855b00b, 0x4044a20021d01cdb, 0x2b37175e08d580c, 0x45308a75026e4ab9, 0xdd13382216040f4a, 0xac001053803a517, 0x76808698053082fa, 0x156c0c49c116b82, 0x2900066c0706d020, 0xbb827602374e092d, 0xc045818877017cca, 0xb5dd8bb821eb402d, 0x6800ed40608089a1, 0x2826e02298c05980, 0xb10204c0c0ed003d, 0x29211000420045c0, 0xd63baab7713d4e0b, 0x2d808b821db30296, 0xe052981430215a60, 0x6cc08a9dd43da82b, 0xa024cc06a5dc4352, 0x885a601064226d80, 0x130100a4202c0429, 0xd005f2180b41296c, 0x4dc14b080287264, 0xee2a90000b7100be, 0x50074e01698c8db8, 0x230005a60a94d415, 0x800d6064ceea5bc, 0xc02531aa6034b660, 0x95c9423938860533, 0x4808694110003d60, 0x5536a021c4d5b020, 0xfb3048ee81dc0838, 0x801f000796c0a189, 0x405a88bf6012c0aa, 0x1c18a88025b50376, 0xe2fc80cbb8183740])
  | 4 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x2b4a6104, 0x1eb01b637170ee0, 0x2fd08438aa870455, 0x4e252989e3820770, 0x46ee4aeedc00538a, 0x7a605540a79dc1e1, 0x8293a23102008181, 0xe30380a41226067, 0x9d40ad200c1066ee, 0x4c6a9c0b7a00b106, 0x254045b940f5183d, 0x60426c0851c14938, 0x32620340e0871c0c, 0x4db8367712b4e0ad, 0x80dcda00ba317960, 0xa59cc15b82056021, 0x820a3acc1608011b, 0x6014e0dd8905882, 0x8422101662f1c145, 0xa8100a61234e611c, 0x154db83c70321482, 0xddc0b280352046a, 0xeec3ed8051b01c60, 0x610e4a76dc15101b, 0x3a502dc80d1dd555, 0x3887213b4602f8c, 0x55b81977056ac0c5, 0xd80d253808a701f4, 0x4635c18c3028ab41, 0x76c0d680d408000, 0xb4075e0605c1005a, 0x808a60436c22f94d, 0xe08029370076e070, 0x8107d201e7600c64, 0x221c51cdb80d6046, 0x560216dc9f880077, 0x3596e02fd956382, 0x572564000f8400f, 0x5390bf5108c0625c, 0x9b1108bf5249660, 0x61810f5a81bb707a, 0x2003a9400300a1b7, 0x1176822f88c99019, 0xa606156422fd8c23, 0x818b50366ee8fad8, 0x19b801606600003, 0xed40c08013100596, 0x87acc193b20a330])
  | 5 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x146e, 0x6d81460810b1033, 0x22000c400e0800ea, 0x30436a43040d3d98, 0x117053ce8024c085, 0x880827056d4e01d8, 0x109b032370402c02, 0x2d00c0bba16e3476, 0xee0fadc01d300020, 0x100ee415814a3810, 0x16036ae2616d80e3, 0x2027062020c2290, 0x18d2031b603c6602, 0xf9152d28113212dc, 0xa61a8c0f08008a71, 0x1c200e90009d383a, 0xe317ec080980dd9b, 0x16f656d6e22f908, 0x5a809010504c08e0, 0xdc133023910014e6, 0x5bd501302916030, 0x2e0af8dc00301356, 0x512c042fd0c6b02, 0x96f52066064dc19f, 0xb930be51564041a9, 0x8013813ae1275ec4, 0x5b88c19b027a307e, 0xc0af9dc05f900f10, 0x2dec60cd4055981, 0x650317cc8d480c5a, 0x831674078e4aa981, 0x9dbb01f3213f660e, 0xdc944d3021a7072e, 0x4236dc04b829fb50])
  | _ => 0
def parents_7 (i : Nat) : Nat := fld (parents_7_block (i / 160)) 19 (i % 160)

def parents_6_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xa0cc265f53aa4c0, 0xe65503168c4a65e5, 0x53cc0d583704f0c, 0x14a9b512e0c12c53, 0x70804c0e7ba50b64, 0x80e37b41b6481efe, 0x360148852917601b, 0x4dc4937641a0dd0a, 0x37109954100e3707, 0xa08145e37339ed84, 0x65000174c8e5f207, 0x228c821234111484, 0xc99340494d81de30, 0x50fc85237b015f9c, 0xc1ab724a388112b3, 0x4099500775340bf8, 0xd86073600dc850d7, 0xf0285dcc4a97233f, 0x8c08033307f8cc98, 0x93703e0d0065b029, 0x40dc2ee3411a0816, 0xb03246b0d8266304, 0xecc1921207088c0, 0x66c360dfcc12e920, 0x4ae0d801e3010ecd, 0xc8e73612d48507d3, 0x40c2c81e17b12c78, 0xdc21776199795265, 0xf500ccdc8db2050b, 0x9c11a6203280cc03, 0x37385e94a993249, 0x94408c2b03b64d46, 0xfe370290d402ea61, 0xe288184e7656ccdc, 0x29373606942d434, 0x68c06cf321da8d, 0xc2273401e4c1aaa2, 0x5500d02fd350ad2, 0xc4c24374789d436d, 0x306a98816eeb41b1, 0xcdc0223719978821, 0x13401d0c14343600, 0x84c8420362cf8dc2, 0xc4340a6481182714, 0x330dc01b3717dcd4, 0x2d920599784c1ca5, 0x1622d05b62155fa9, 0x98933024ed841c0, 0xdc8d00143729b8, 0xd00d7f05995d400d, 0x37296c8140b3720b, 0x9c92c43600400004, 0xa370000dc8937514, 0xb8dc157303154818, 0x5120435c40c62202])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xbc1cc1c737139884, 0xf3e3600f8c8e65e3, 0x9448115f304072d, 0xed9206404dc767a, 0x40c2c8181610271c, 0xd466550005ac4828, 0x35239dd855a2217a, 0xc81080360042d4cc, 0x5206094d44f13724, 0x7ad091176107cd84, 0xe93716b0dc38a207, 0x4ea9412537078481, 0x9a320442c8103c20, 0x383c80ecf3502cac, 0x41f2212ca8c5387, 0x2304cd44d533181c, 0xd40d337111cc8538, 0x74030ac147930405, 0x8c4808352be2d000, 0x635237cd81f83700, 0x14d89f7370648dcb, 0xb204330dc4f2360, 0x34c045f20305ad8, 0x596320778c1cc332, 0x45f9d808c371cb1d, 0x80c137105ad887d3, 0x7014c8436e205c68, 0x80f7536015481118, 0x22660a804e776515, 0xcdc2fd3602e0c92b, 0x2a636ccd8237a414, 0x79d0099350598dc8, 0x493012d4c9067370, 0x128d80b03212d4d8, 0x307a6007cd443c20, 0x5140d80ad370139c, 0x8c7f350c90c142a3, 0x4051680416a510f8, 0xc4cc137022c84850, 0x30299790cef36127, 0xcdc5c73611f4d409, 0x37610e489c7f210d, 0xc8dc188a012a6c0c, 0x3a2049bcc12f0760, 0x49cd88df340acac0, 0xdf83604d881665f5, 0x46adc52f074049cd, 0x484d204950d04ba7, 0x618ded44a3760780, 0xdc5df372884dc0dc, 0x305694dc265f420c, 0x4d809936024c0013, 0x7371d30d808c3612, 0x14dc665e230c4c0d, 0x523301fcdc66b742])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xd84815712142ccd0, 0x10a3504f0c0d5434, 0x2ec884733141bcc, 0x547f3601a8c503e2, 0x5320c083722635e, 0x905bc205284d4275, 0x2063d0cc0ed35010, 0x8d049130354cc045, 0x3330298c061e2203, 0x3a90184a502f0818, 0xa37401d881d51340, 0xf4d00053101bcd8, 0x8a3a6135c40416a3, 0x25bcd845532424dc, 0x8c9634122484ce83, 0x5067dc926e35071c, 0xd04933410d4dc050, 0x3240f0810d7e3151, 0x8852323209b8dc17, 0xe7503b884816a04d, 0xa8d433e34046dc4c, 0x883522acc0f10350, 0x67ed46c9203570d8, 0x4473152ecd448331, 0x24908194a22161dd, 0x86d9204778c19117, 0x131bcc9480361dc0, 0xd41817244d4850b2, 0xa521f4d4465b5353, 0xcdc76d3045f48101, 0xe35220c8c8d32322, 0x4851d53030e8cd0, 0x3931459cdc146373, 0x6f8dc037334606d4, 0x52a2141d0d8c1434, 0x11c4d86c43700c4c, 0xd05b30144680c0b3, 0x5177cd8893b4167a, 0xd044eb5379ccc063, 0x353188c486b30114, 0x840003511b0d81d, 0xf352119c905c3530, 0x88c5185305904d06, 0xb837015cc4c3c207, 0x19cd001e314b3cd0, 0x126371b348581b31, 0x420cd88cd316130d, 0x8e0936077081c4b3, 0x626ccd40aa207460, 0xdc55d3064e9c8431, 0x210140cc1f736043, 0xc81040353b2481b4, 0x62031fccc0972315, 0x4080e073401a080c, 0x833020d0d8aee741])
  | 3 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xb7cc82ed2039b0d0, 0x173206997c80bc22, 0x54e1d40d7e432ca8, 0x1016b4246ec4ea22, 0x709081091312550, 0xdc156b122a68067f, 0x34002881a2130444, 0x6c4e013703a4c50d, 0x75003fcd44c52044, 0x98c4cd7e5133cdc2, 0x98205b00dc999203, 0xa02804d710017081, 0xe0e2049c29009373, 0x105a808ef3510fc8, 0x83e2025c4812b03, 0x71b14d836e207b3c, 0xd825f2034bc8151e, 0x750140c11762310d, 0x4d02b03611bcd0d4, 0x5b61d4080cff3143, 0xfcdc51eb0242cd8c, 0xcc30475c851e2720, 0x1fcc10bf313140dc, 0x111a62998dc27520, 0x505ad4a7f360410d, 0x8816b0207cd04ef3, 0x143bcdc55b20628d, 0xc8046a5380dd9416, 0xa011f4d82b5205b2, 0x481f6a340109d044, 0x2a23680d80f1305a, 0xe0d003130476ec10, 0x2b2022accd0d7f51, 0x19cd417e74039dc9, 0x284303d8481a5920, 0x4024c0983b4139cd, 0x443137030ad4efd3, 0x4089cd824c3244f8, 0x8c466206550d409d, 0x340510dc56f37153, 0x4818bab13d848130, 0x230481cdc109a522, 0x64dc2512076e2d88, 0x66352789c94fb360, 0x7288db5371200d0, 0xd7e419fcdc25120, 0x66c0dc6982065f0c, 0x70b20576dd955c3, 0x71210c5016a5253c, 0xdc2c53502248407f, 0x3143748184e713cf, 0x8d4010a6317c8102, 0xf32039ed44d75013, 0xb4d00bb36110a814, 0xb935346e94761207])
  | 4 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xc6081f8a20535fd4, 0x99335235f8087620, 0x32e4d066921435f8, 0x8c01350b568066c3, 0x502ecd04e77512d4, 0xd430b203b3cdc2ed, 0x20733ad062737042, 0x5c51ba36035d40c4, 0xe725788d40563036, 0x188948a21057cc50, 0xff332620404f7312, 0x609c932530346e80, 0xb42205564c4846b0, 0x361ec4c3d370bd88, 0x10b2b4160ad4d362, 0x7758d819e724284, 0xcc1273422fcc0cef, 0x332678d470230650, 0xd80d7505300808c, 0x2720426812de2056, 0x84c114132430a98d, 0x88724814810b2b51, 0x588c81d235135f88, 0x58a3135f9c518931, 0x3bd481442713088d, 0xc1092041448148c3, 0x51ac0d453d224170, 0xc08f02074f881d2f, 0x20378ad417934028, 0xdd40baa53824dc12, 0xf207550d83753707, 0xe0d40d740437cdc1, 0x5d303d14dc0e7741, 0x20cd497ea61c18dc, 0x4467145acd8c1437, 0x1230c521a3424b0d, 0x27f350564849663, 0x6267ad44a9a53aec, 0x8157030402cdc45c, 0x20523cc0ec82031b, 0x4dc05f2079c1d854, 0x5b41db881a3f3043, 0x5e80f61203d08810, 0x3711c4d055d363, 0x46cc4d5673542585, 0x957363678d04da20, 0x5558c489374110ad, 0x44c3203548c4c2a3, 0x704a88111131313a, 0x808a43407e0d00f9, 0x303e2880ec134005, 0xacc4d7102530c084, 0x2b410e488148362b, 0xf4dc140370020d89, 0xf73404dcd4422304])
  | 5 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x76dc4cab3045ee88, 0xcd7f42997d006f33, 0x137cd41253408ddc, 0x906a321de0cc2f33, 0x40f884dde304078, 0xc90803508d0d4228, 0x22364cd0e3236088, 0x4c181e3728b4d406, 0x736089cd40803704, 0x7ad8b0da6173c886, 0xde207994401d5306, 0x5a909a1302a40c1, 0x651205078d8a0e20, 0x7b5c894503509979, 0x19e74102cc51567, 0x1285d816c43500f0, 0x81832204104c0996, 0x221328c0de631400, 0xc508f3604b8c120, 0x3b53174cc188a313, 0xe0c0e01305848d44, 0x361374815bb210, 0x7308152f20635c41, 0x4cea31516886e636, 0xacac166ba06b62c, 0x12bb20707cdc4313, 0x13824d4416b325c0, 0xc0e6e36035d40816, 0xa62195c16063607d, 0x8c10c27140c4d413, 0x8a53458c90573307, 0xf8d44d7e017f4d80, 0x83721bcd0609340, 0xc84125350139c5, 0x4a96252f0815ff22, 0x5a3481c1f3010a0c, 0x80b2a41559d4ac73, 0x71119d8053304c38, 0xd45dbb53da8d81f4, 0x37047a94da531210, 0xad851ba5305ad04f, 0x4340c18d46c53402, 0x4cd4558340024c0c, 0xb6204652c0d94614, 0x75c8118876028ec0, 0xca43709b0dc14d20, 0x3a64850d7e5377cc, 0xc2d72263c0811567, 0x29b4816b520320c, 0xdc98d324320cc0ea, 0x21048480e1e225b4, 0x6d036e204425c584, 0x7341b1cc11d23612, 0xcad8626212894884, 0x4a3506cac49e8206])
  | 6 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x68c81, 0xc2b30100cc155830, 0x385e9805330649cd, 0xc94837235fc0f0a3, 0x706b0d02c22042d0, 0x8141c76479cdc253, 0x33435d00eb835082, 0x4d430a36052cc172, 0xeb50248c0a532243, 0x9ecc729371198c90, 0x4020624cd84d5304, 0x41c95386258ddd8, 0x188b21004c406637, 0x23b4d8265f30210c, 0x103a206bf8d430db, 0x347cc1938b03198, 0xd8b893400ba9415b, 0x20435f91410b618e, 0x4c4c7f3703b4dc1b, 0x62171c0c801a3154, 0xe1d80a436035f908, 0x733242c84052f204, 0x55ad84903031c4dc, 0x63d3418f0d466571, 0x318881d35204320c, 0x101e302598d08d7f, 0x432f48844ea016ae, 0x94c42313679d44b2, 0xa61c28c0d5c341b6, 0x1c4cf43703f4cc37, 0x535047ac0d3c3040, 0x50c044236155cd05, 0x57350bf8d000f100, 0x6ccd022130535fc8, 0x40b3016d0d084235, 0x14258566ba044244, 0x540350479d80093, 0x5364dc194a635fa, 0xc080a2033e4cc63c, 0x314000c040532012, 0x8d0179740d6680c4, 0xea0361e90f263621, 0xccc85cd31255ad45, 0x82a63e2881148342])
  | _ => 0
def parents_6 (i : Nat) : Nat := fld (parents_6_block (i / 160)) 22 (i % 160)

def parents_5_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x7f4e2493, 0xd407c9898f43510, 0xde44a2c8d84969a8, 0x8ec3135254207188, 0xd0759898ba205142, 0x6c2740d8c641a899, 0xf214217480160d04, 0x581989802240c8ea, 0x540c0cd41b18a93, 0x4118642427cd0888, 0x1190432130246841, 0xc859ec18195b234, 0xace0a320d059f9a, 0x800c3522e66c6228, 0xc4c1f18aafa36121, 0xc6a201cd48b41b18, 0x503414886061f4d0, 0x1081920dc3060f26, 0xa01dcc4ca99b1864, 0x7210d0626394d440, 0x19920567243c6648, 0x520d8cf098208921, 0x40a868278cd889c1, 0x9884735026e6c2e3, 0x8d80211b08e13615, 0xacc2860c85445181, 0x8273533dc6c203dc, 0x916b3a8109361002, 0x200018d447e1b0a7, 0x33601e26c63b8d88, 0x591a8aa57501ce6c, 0x66dcd8ca510a9463, 0x41ba648284d44c0, 0x10807135117e6c42, 0xe4d84031a08b7362, 0x12c4285b48582710, 0x1bac352538684a70, 0xd44389a0c0f30531, 0x848003e811cb9b00, 0x993610dc40c630c8, 0x4bf1100e63402ee6, 0x82eb0d899b999017, 0x32010a646648d449, 0xd1a0192361180682, 0x500d843b9b187636, 0x12066462e0d04e21, 0xa80f935111864218, 0xcd90309b18573160, 0x58602de0d4d3c98a, 0x2dc2155c664002cc, 0x842b00004136360e, 0xe409e4d85b01a080, 0x430505a6480b0d85, 0x4fd0924e31436e6a, 0x6a66850731b024e3, 0x611cc66003c000b2, 0x9b08623420da628e, 0x4cc10cc181930206])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x2a60228, 0xcc0c501b08d23600, 0x586c02acc4d719b0, 0x231313140602e8cc, 0xc441b09a6313024, 0x6049e4c90731a82c, 0x93513f8680500d44, 0x618100730239744, 0x61a4d88311b12997, 0x2449c668b84d8031, 0x1a91d734301f6828, 0x18894149b0055350, 0x20408030c909d1b, 0x12b3500ec66213c, 0xc0c0399222f31500, 0xe6c41dcd447b9b10, 0x473305d846474689, 0xbb9b08173603974, 0x285988586b998940, 0x34109c40a0e0d450, 0x890b00fa2138644a, 0xf8cc56798280636, 0x11d064003ed45209, 0xa81f531533068063, 0x4d4403180b2b3611, 0x406a25f88d50f189, 0xb2736102040a718c, 0x50e19988f734237a, 0x64a0bccc4451b19b, 0x43231c2682708d44, 0x1f1a096e31432468, 0x2098c08cb98a1ea3, 0x6021c6c2578d0937, 0x9a80cd3403b26a07, 0x45c502a9880c2330, 0xee6c2000c40729b, 0xa06231140682910, 0xd4448198bf83502b, 0x26466a0c4c2190a1, 0xba130ea6403e884, 0xcc79a80d23402e26, 0x261cc8023189181, 0x312410464290d001, 0xe9818cc3327926a0, 0x258809561a017333, 0x10546285a0cc4d51, 0x8292431407066278, 0xcc086890a0203312, 0xac6a2438c91b4190, 0xb2314202628284c, 0x500c9988432151ca, 0x668d34c80969b092, 0x63151b2648010cc4, 0x9d1a81d174018e64, 0x803e80807d988c53, 0x142366a60e0d048b, 0x1a803b3507906a02, 0xd0c50569890ab334])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x1ea3133e468, 0x2e0d84f11a10523, 0x511f26c2140d85d1, 0x9b03993200dc4084, 0x48c4c1c1b0b07714])
  | _ => 0
def parents_5 (i : Nat) : Nat := fld (parents_5_block (i / 160)) 23 (i % 160)

def parents_4 (i : Nat) : Nat := fld (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x829, 0x18894d4834441223, 0x1891811dcc90746, 0x84203133519a040c, 0xc512604562201891, 0x238880c326040c30, 0x32b189848c901066, 0x8362131298111484, 0xc766a49b3017a912, 0x16c84caa6824c341]) 21 i

def parents_3 (i : Nat) : Nat := fld 0x2320b221f301 16 i

def parents : Nat → Nat → Nat
  | 8 => parents_8
  | 7 => parents_7
  | 6 => parents_6
  | 5 => parents_5
  | 4 => parents_4
  | 3 => parents_3
  | _ => fun _ => 0

def displacements_9 (i : Nat) : Nat := fld 0x0 1 i

def displacements_8 (i : Nat) : Nat := fld (Nat.lor (Nat.shiftLeft 1621024275826816 64) 1772485311745916965) 5 i

def displacements_7_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x886045003a824, 0x400ec0c30821c104, 0x1187081080002189, 0x4501400c0490010, 0x428840c101104, 0x803820c028600d, 0x800100420030801, 0x4238300050008804, 0xc00288000a002009, 0x1833430800510, 0xc000b00221808300, 0xd0c50c21c0000002, 0xc14010110400000, 0x110100105058204, 0x30c0101045200181])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x443420d, 0x72e31180c10853de, 0xa4a70a0083d418a1, 0xd30005852c000000, 0x13450c5040002203, 0x6410068c00e20534, 0x8618005314044108, 0x8000a286003050, 0x470000020100423, 0x1c41403030d010, 0x904c045002303045, 0xb4010220000a6420, 0x12043010243039d, 0x53c0005000009005])
  | _ => 0
def displacements_7 (i : Nat) : Nat := fld (displacements_7_block (i / 160)) 6 (i % 160)

def displacements_6_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x2000, 0x201050240400060, 0x200000018002300, 0x1906047100a58386, 0x20781050c00200, 0x29188120c0870604, 0x5811400004140828, 0x1000038400180830, 0x200000080c081042, 0x82800204381020c1, 0x112083012e08503, 0x8180143c08708, 0x2900a001801410, 0x8830001007060460, 0x10a1c50c00142830, 0xa100001014080020, 0x8005000420100080, 0x6100000a10204])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x20000800, 0x8480031228013001, 0xc360e001130a205, 0x10a11280020420b, 0x10ccb850a2098506, 0x40000a582020e00, 0xa030c00103280c49, 0x5006008616940801, 0xa082810410010000, 0x4002004408300900, 0x8006002802404200, 0x2800585061138008, 0x404110e001090000, 0x38302105811060a0, 0x828a9002000010, 0x814208000c003087, 0x8c02041028008000, 0x100070000781])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x89220c70, 0x5108460b221c0064, 0x1081600046a0060, 0xc480140828804000, 0x1800180880e0c086])
  | _ => 0
def displacements_6 (i : Nat) : Nat := fld (displacements_6_block (i / 160)) 7 (i % 160)

def displacements_5 (i : Nat) : Nat := fld (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x5500, 0xc00714d28165a5c7, 0x1930013501082400, 0x401c20804c40c308, 0x1001245080044040, 0x2c41400810840800, 0x100800c60138114, 0x500e0040172c6001, 0x1b400820050c20, 0x840043c000304d00, 0x1002146005143001]) 6 i

def displacements_4 (i : Nat) : Nat := fld 0x2205a31714 4 i

def displacements_3 (i : Nat) : Nat := fld 0x0 1 i

def displacements : Nat → Nat → Nat
  | 9 => displacements_9
  | 8 => displacements_8
  | 7 => displacements_7
  | 6 => displacements_6
  | 5 => displacements_5
  | 4 => displacements_4
  | 3 => displacements_3
  | _ => fun _ => 0

def slots_9 (i : Nat) : Nat := fld 0x0 1 i

def slots_8 (i : Nat) : Nat := fld (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x24fda3a4a3, 0xd086000111e60505, 0xb33eac4000001db2, 0xe5a952e6c6a302, 0x15130028c105a02, 0x267a01607080000, 0x1c295e584b60, 0x9c0190105ba81c7, 0x5e1a40141be00458, 0x82000122e003211c]) 7 i

def slots_7_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xa0ad616433462cb5, 0x3800a062a6840031, 0x64ee5a6adcd6e, 0xab81987cf4cada19, 0xc1f800000537dd22, 0x6bc24cb8eab, 0xa322003468466b30, 0x400a5249003304ce, 0xe4afc4b7b74d3600, 0x222df000bfca0f7, 0xaa8e45ac3ec10005, 0x78006fddb8d0194d, 0x2027c800cd800128, 0x92001c8e1efb001d, 0x3030007b000b28a1, 0x19f6ac2c00adca30, 0x16f00000d101b00, 0xc46f97e8, 0x2168f97, 0xd5fe51000006935a, 0x1da38932000000, 0x7d8007f80096, 0x4005d0006c69b6a4, 0x2270002685a78, 0xe240000002277400])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xbc334de180b0c007, 0x18000c0695408d00, 0x570012480400ac6, 0x46000620030db051, 0x455c00002eb50000, 0x1293c17e654040, 0x167000be7fee2b1, 0x80010717c6c2da90, 0x7421e002c70000, 0xd4b790a5016144f, 0x2800001f400000c, 0x3cd3760bae0a073d, 0x58a000d164000002, 0x1dbbe15ba400bfda, 0xb3bc006d0d93b0df, 0x426fdb7669a85f58, 0x7f230027e0011e94, 0x1760000000373130, 0x970000064b0a06b5, 0xf2d874250acb0b6e, 0xe23836cd358c8000, 0x8cbd5e141856277, 0x1e781077555f9a18, 0x910007b4fcf20aa0, 0x3dd9e4954008cc8f])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x96800003590ec6d8, 0xd4b8002838380060, 0x9fb0027b7384d1a8, 0x28a8463a4bd059, 0xedd0003c6676ed89, 0x44b618dde9330005, 0xc6560011d7ac001d, 0xb7ac140096c1582c, 0xe839dea002720019, 0x735aae8a7560028e, 0x224442a6b8c004, 0x198b1f4583f71d00, 0x24a29400c9931000, 0x37010b4c3c0011, 0xb000004ec00c69ba, 0x214003cd86706d44, 0xf290001381e40f00, 0x1547c400001aecc5, 0x5824d020a315bd40, 0x18c000c5d1000b9, 0xbda73e2c51bfaeaa, 0xcd632af3500017a8, 0xc5e0b10888f25dbc, 0xc4aac000000023, 0xfd0e5d5e87529000])
  | 3 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xaf66400000d54000, 0x2db9ff408a2f743, 0xd4df53617e74680, 0x4e0022b002760036, 0xc894cf98b3c63400, 0x9094a001266db2cb, 0xb48ed6000301f362, 0x33768eb0c800069c, 0x8b9212ec00000f, 0xcb480025959d2226, 0x534000010d0772f0, 0x503540000000c8, 0x40095c002c0055f0, 0xccea71b11, 0xc00277320008e90a, 0x1910035e001d4a, 0x94004380041275ca, 0xa38a2310cb6e7002, 0xc00082a8011002a, 0x93d01f7e1118c5b8, 0x2401b800bcc009, 0xc4427bb662f5208c, 0x94b6700000000, 0x799527000c7cfcf, 0x9d2400ce1034641e])
  | 4 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xad0e1099a8000000, 0x80a60e96a6880000, 0x384e753a14, 0x3001255ba990035, 0xc0000054a082dc00, 0xbe000e2aaddc7600, 0x2787b, 0xf4242ed1e02208f2, 0xb6504000034ead40, 0xdb4003080083c00, 0x708005a0d051b650, 0x298788e686198ce, 0x478314008b400a57, 0x81951002aa2fb152, 0xa90dccc640035c00, 0x3b8006b55d77e1a6, 0xf6929e96da2c68df, 0x8026800979e1218, 0xa7f8652c2f002f, 0x1a7b47378e94c1e0, 0x33e0003dd40216, 0x641c22d8a3cb1c7, 0x837509480030e6f8, 0x5a0000085e58abc2, 0xe79b2900000052da])
  | 5 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x8883600000001070, 0x1e367d3ac71539b, 0xf54d8f7f10c007a0, 0x397369d000e51800, 0xb0024f1771800156, 0xbd052710ad001c09, 0xa96c001c3834cebe, 0xa613fb7b04c666f2, 0x19b574a60e1caf82, 0x70012c9b095a02e0, 0x1cbc0c230d1a5b, 0x32fc002a83247aa2, 0x9d745401dadfc001, 0xd20004486f012c97, 0x205ae60acff00266, 0x5970666a10d2cdb0, 0x25884f63e00079, 0x4062743f00147922, 0x2c829b9676bbb3e9, 0x1b3a93000fb00040, 0x9397727d437667dc, 0x58e06c1449104933, 0x78543e456c92e6d4, 0x91c00af2d05993, 0xd570000023963c00])
  | 6 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x58400c5065a, 0x1ca800000b868d00, 0xe373cb51c9, 0x5b97ea2224320035, 0x104800002635e199, 0x4bec0a5e8c5d6d90, 0x17bddd1675b648e, 0xd2b45f4c4f87f2bc, 0x9e228730033a30f5, 0xdc09966b00de100e, 0x7c151698833769c0, 0x31f0008bb7a892b, 0x91329ed75cdd584c, 0x2d12d26c71061b, 0x77293747f0cae984, 0x1f12358327000bc1, 0x572b31800000b3b2, 0x34f2638c0024c001, 0x64000fa000a03b59, 0xb001c59341c53e00, 0x6b000a9ae5c9c, 0xc9459e55a20409e3, 0x7698144711770524, 0x4841400bcb8f1700, 0x34b7e0009c46800])
  | 7 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x23d, 0x2b2c0375c1d28d, 0x140015a96d8a5cb3, 0x4001c1c70d400c90, 0x6494c00210007f63, 0x657cda9f06f6a800, 0x11854982c45c0008, 0x26b89b71316d7965, 0x1de632ee2314c9b8, 0x87c2789bb000cee2, 0x73ae12b277226400])
  | _ => 0
def slots_7 (i : Nat) : Nat := fld (slots_7_block (i / 160)) 10 (i % 160)

def slots_6_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x35216428, 0x35741e4bd69a5d00, 0xa85342ca0e81c40, 0xd0003dc0c12cad96, 0x5066ce828700029c, 0x1e0c402a09d262d2, 0x708003ec0002b, 0x48125702d0840027, 0x2e4000c90001, 0xf46184e03c600001, 0xa50003e94fa2247a, 0x221cd00007400066, 0xada61ad9d3db3011, 0xa7e55485f4260009, 0x88b8000000f095b8, 0x4ff4ca0006e6001, 0xd780034000060bcd, 0x1aa97d253d416000, 0x809dc04c110b800, 0x5eea4002536f62, 0x917c36612c38d62b, 0x6e000000001ce586, 0x1504520021c, 0x4d1bc8a80043219, 0xea6d4c8000004800, 0xf8002d07b4af3620, 0x3b134bc06ba000, 0x39e00000123800])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x35d03800, 0x701badfc0011400, 0xa083c1e09, 0xb800000a55d826e2, 0x1c000b79e0814000, 0x1213e0005ad30800, 0x4a2ea8d53da5204d, 0xa0cb5e250b611401, 0xb77a0008383418aa, 0x280030f000dfa123, 0x2a000be40001d15f, 0xa098385000f644f, 0x800000511d8b2561, 0x20012226b180001c, 0x511c190e342db260, 0xc90002c047c49c, 0x248f77a079800164, 0x2685552a0184b06c, 0xdd42a60550c58586, 0x64ec1f9e1a460000, 0x2b61c28e0878, 0x2b400124b3e242, 0x1a00125b6a0080cd, 0x2fe83a558f9b1456, 0xeee9f20005584249, 0xfc07430d34021062, 0x52aa9f83fb6f8cd9, 0x2b32318e000003be])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x4829f0fe, 0x3cf62a001cf8002d, 0x2e8d640bd3240018, 0x8bd845e034128007, 0xde8061b393748bc9, 0xe3c0577800148800, 0xe4435eb80057a00, 0x10121e00000175ab, 0xe7645240005755e8, 0x191300005703dd60, 0x5c0001e50a8005f8, 0xe2c2aaf55f660a1d, 0x4101c8000eb25e1b, 0x4b113518551e54d1, 0x72b442cd1c47a361, 0xa2e0949805284000, 0x3aaa75c0c4daaa31, 0x38e1289d81022200, 0x21ab373d100d9fa6, 0x253878a1db3d1e4e, 0xac00000218f44591, 0x2b736f04dd416386, 0x6d13a9637e876842, 0x2ff346f49c008557, 0x6ed1e200005aa314, 0x21890005009aa8b6, 0x3e000000940a6dc5, 0x9099f4f46c4f5bb9])
  | 3 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x6363b98c, 0x23c632000001de7e, 0x70e5b58d05d47184, 0x25000000037b060, 0x6c3957d0002da359, 0x90000120a0c00335, 0x178bc60580f53000, 0x41960000e19a883, 0x9000de8c80003fe0, 0x1100001f28dc7fb, 0xce000fe543000000, 0x3f0f50316a6b6c7c, 0x9d0009f95d1a844, 0x2b95e61c500039c0, 0x868211183, 0xd0b1511760005ed, 0xab081878089d6b29, 0x672df5b690028275, 0xc410382c2dbc6b80, 0x2ce6dcec8002740, 0x1e800564e0dc4a, 0xc1112ffcf9000158, 0xe74b2b4a3baf6d86, 0x1d20d61100329, 0x62a9ca8117390a87, 0x2e1fcc794b3000, 0xcb1413de69f0ac, 0xa60000d29c556b40])
  | 4 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x2d88fc00, 0x610ca0017640800, 0x6c90017f14ae459, 0xc179000000beab30, 0xf8000000bb358479, 0xef800556f29192e6, 0x3940000026478ab3, 0x4003d649a000002e, 0x3784000000000b09, 0xe000175198c40002, 0x8d41c4c800285000, 0x5dc000007c0518d1, 0x42f0002480030262, 0xee800b9fe7e4001c, 0x412d2706285307b3, 0x7a0011d1c9420f94, 0x32375000000003e3, 0x8ac000007aad6, 0x8001956104b07406, 0xd6c64cc3004f1349, 0x156b8db486c1dbb8, 0xf02148d08fae73a6, 0x51400381000cc800, 0x74ed800007665, 0xcb85cc83f70ed161, 0xbb0a31e000000001, 0x324106c8001c4001, 0xff00037e495e4a80])
  | 5 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x1685c400, 0x520003608a30, 0x29e58d2e92f8c70d, 0xf06e18cc48cb0001, 0xa4000000000b4749, 0x3632f5346e031c0c, 0x58c2d61819e00000, 0x261f800072d0d95, 0x93a840e0d9c00002, 0x719d08600045c001, 0x8e7ba8d400398000, 0x5452e00055d011f6, 0xa0d698d8536b3c00, 0xfadfc10b68c0000, 0x560c58003, 0x384e4ddc1f36a908, 0x35b925a8c3800087, 0x44a7e958800000c9, 0xe098000007a576b4, 0x8708000de06a7c40, 0xef8005ee3bd060, 0x81251cd5bb5666, 0x1220300a000d0d04, 0xaa03a2278002d100, 0xc00000000000e30f, 0x214e000000162113, 0x60f4c00000428000, 0x828a90000010fa30])
  | 6 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x7d0070f7, 0x96e550001d10004f, 0xa9006fa24196b31f, 0x3281000c88cc8000, 0xa864d32a238343ac, 0x4c01471c00000415, 0x74c0004a916438f2, 0xddb912166631a5ba, 0xe118001279a10001, 0x79ac000001096090, 0x1680007ea, 0xe513a2dc00000172, 0x1882f45480000069, 0xc2a16b00035a598f, 0x180006481c000006, 0xb800009ad5000000, 0x8d067, 0x1dad656f00019d0a, 0x405800000ac11cb5, 0xb032fe8bf21d3ec0, 0x2037460a3616e9, 0x623f65348c800602, 0x2b85f0973eecac00, 0x3c66c8b08001572e, 0x450df48d43480380, 0x421917e2ac001c10, 0xe6800800114, 0x7a000000049cc])
  | 7 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xbb0b488, 0x376528000cbaee4a, 0xab880000057060c8, 0x40e60870815236c3, 0xe85c0380000011d, 0x5c91534c000c8a72, 0x3b00012730305000, 0x15e3971741440031, 0x652e4b919800236a, 0x24fa3693907c60a0, 0x77eba020800406, 0xe58e23c80967c206, 0x93d6d0fb8e78b15d, 0xea22198003724993, 0x3b040009cc0015f0, 0x98c789d5294000, 0x31d1fa0014f1af, 0x184e3c0000084e00, 0x766001f09e, 0xc000550000004cc0, 0x1db0006f2000004, 0x2669222c3fa7f6a4, 0x968000121a648800, 0x7316efa86e0f601, 0x85a82b2a5000004b, 0xa0004a4000004232, 0xb8da91394f000d95, 0x6fc340a4ff000000])
  | 8 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x11c521988f5, 0x278d08231fd0001d, 0xc0002300067505a9, 0x231a0dd1d8007ce6, 0xd85b354001005093, 0x3b5e028d638003b6, 0xdc1c832d000a741f, 0x2f356adc85100041, 0x481565c2e254001f, 0xb9234de3eda08000, 0xeecd3800000b3a, 0xb9780760004d9e5, 0x83000000000000b2, 0x5fb11d87a0840026, 0x33061151a2d4907, 0x9d3babf668820000, 0x3ea575470ea6f0, 0x5ce08800194f7000, 0x3b88380cc000f474, 0x224c9211345892d6, 0x7b44000000488f35, 0xfae9450b5f5e8bd8, 0x189023f1])
  | _ => 0
def slots_6 (i : Nat) : Nat := fld (slots_6_block (i / 160)) 11 (i % 160)

def slots_5_block : Nat → Nat
  | 0 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x529285, 0xc00000d05d1e8015, 0xa3a2c9964ef70006, 0x4010f739d0fabd00, 0xb4ea001b001f13b, 0x698cc720183ce88c, 0xb5000004c08373c0, 0x1357b430b6ef08b, 0x84420059ba8c04e0, 0x11931099000291, 0xb2a4981c297f0002, 0x4c7000aa933f741c, 0x9aa434926d044b2b, 0xc5c008f289e40000, 0x5d4100007532048a, 0xa705c7c2c00a1802, 0x8f36514691a71788, 0x3e400015800787, 0x480238bfa21a4003, 0x2004c1762233a29f, 0x85855800010b1dbb, 0x47948722dc00d804, 0x85c0035000548800])
  | 1 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x41b71f65, 0x2b83d37400000, 0xd2004bdb6bc2781, 0x87ce6a5b20009d32, 0xce0031400cb, 0x2480001127713450, 0xe39221c00f545c04, 0x7f3e9e04e14b275a, 0x9000470c2fa69400, 0x2d8604c4d48a5b4, 0x513b68012c29c240, 0x3760000206c0000, 0x1702463434ec930e, 0x801f03382a5f47c, 0x52ae5be0d4c075af, 0x1600000903871032, 0x425572ab16118762, 0x44012e9c4ad10d96, 0x68005c856f444009, 0xf79c78847f689e95, 0x6f2506e0d2a8ca8, 0x520f26e800b40029, 0x51804009ed052a6b])
  | 2 => (PEqualNP.Outside.V_meta_109335__k10.packedWords [0x280345f6b0, 0x1a8c27f894cc861, 0xa49588fd00450c20, 0x67ccc0000004098, 0x20000002000089a8, 0xd3200004c51ccc4b, 0x19400003d24000, 0x178469e002d0fc, 0x6d00000d4008a801, 0x5f2855439a08c315, 0xa7200004a400004, 0xe001627742000820, 0x448c64600028023, 0xae082800014c1600, 0xf6971780d862b00, 0x18ce60a00001f308])
  | _ => 0
def slots_5 (i : Nat) : Nat := fld (slots_5_block (i / 160)) 9 (i % 160)

def slots_4 (i : Nat) : Nat := fld (PEqualNP.Outside.V_meta_109335__k10.packedWords [0xa001d71d3567cc, 0x4062301280e02036, 0x9882195800d95406]) 5 i

def slots_3 (i : Nat) : Nat := fld 0x6 2 i

def slots : Nat → Nat → Nat
  | 9 => slots_9
  | 8 => slots_8
  | 7 => slots_7
  | 6 => slots_6
  | 5 => slots_5
  | 4 => slots_4
  | 3 => slots_3
  | _ => fun _ => 0

def lookup (s hash : Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 9 => (1, 2)
    | 8 => (23, 88)
    | 7 => (304, 1186)
    | 6 => (362, 1412)
    | 5 => (111, 433)
    | 4 => (10, 37)
    | 3 => (1, 4)
    | _ => (1, 1)
  let q := hash / b
  slots s ((q + displacements s (hash % b) * (1 + q / m % 13)) % m)

def checks (s : Nat) := bar 146 (Sgen 146 9 roots parents) count (idxGen lookup) id [] s

lemma entire0 : span (checks 0) 0 0 = true := rfl

lemma entire1 : span (checks 1) 0 0 = true := rfl

lemma entire2 : span (checks 2) 0 0 = true := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block3_0 : span (checks 3) 3 0 = true := by decide +kernel

lemma entire3 : span (checks 3) 3 0 = true := block3_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_0 : span (checks 4) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_12 : span (checks 4) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_24 : span (checks 4) 4 24 = true := by decide +kernel

lemma entire4 : span (checks 4) 28 0 = true := (@span_join (checks 4) 12 0 16 block4_0 (@span_join (checks 4) 12 12 4 block4_12 block4_24))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_0 : span (checks 5) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_12 : span (checks 5) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_24 : span (checks 5) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_36 : span (checks 5) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_48 : span (checks 5) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_60 : span (checks 5) 12 60 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_72 : span (checks 5) 12 72 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_84 : span (checks 5) 12 84 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_96 : span (checks 5) 12 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_108 : span (checks 5) 12 108 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_120 : span (checks 5) 12 120 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_132 : span (checks 5) 12 132 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_144 : span (checks 5) 12 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_156 : span (checks 5) 12 156 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_168 : span (checks 5) 12 168 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_180 : span (checks 5) 12 180 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_192 : span (checks 5) 12 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_204 : span (checks 5) 12 204 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_216 : span (checks 5) 12 216 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_228 : span (checks 5) 12 228 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_240 : span (checks 5) 12 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_252 : span (checks 5) 12 252 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_264 : span (checks 5) 12 264 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_276 : span (checks 5) 12 276 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_288 : span (checks 5) 12 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_300 : span (checks 5) 12 300 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_312 : span (checks 5) 12 312 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_324 : span (checks 5) 9 324 = true := by decide +kernel

lemma entire5 : span (checks 5) 333 0 = true := (@span_join (checks 5) 168 0 165 (@span_join (checks 5) 84 0 84 (@span_join (checks 5) 36 0 48 (@span_join (checks 5) 12 0 24 block5_0 (@span_join (checks 5) 12 12 12 block5_12 block5_24)) (@span_join (checks 5) 24 36 24 (@span_join (checks 5) 12 36 12 block5_36 block5_48) (@span_join (checks 5) 12 60 12 block5_60 block5_72))) (@span_join (checks 5) 36 84 48 (@span_join (checks 5) 12 84 24 block5_84 (@span_join (checks 5) 12 96 12 block5_96 block5_108)) (@span_join (checks 5) 24 120 24 (@span_join (checks 5) 12 120 12 block5_120 block5_132) (@span_join (checks 5) 12 144 12 block5_144 block5_156)))) (@span_join (checks 5) 84 168 81 (@span_join (checks 5) 36 168 48 (@span_join (checks 5) 12 168 24 block5_168 (@span_join (checks 5) 12 180 12 block5_180 block5_192)) (@span_join (checks 5) 24 204 24 (@span_join (checks 5) 12 204 12 block5_204 block5_216) (@span_join (checks 5) 12 228 12 block5_228 block5_240))) (@span_join (checks 5) 36 252 45 (@span_join (checks 5) 12 252 24 block5_252 (@span_join (checks 5) 12 264 12 block5_264 block5_276)) (@span_join (checks 5) 24 288 21 (@span_join (checks 5) 12 288 12 block5_288 block5_300) (@span_join (checks 5) 12 312 9 block5_312 block5_324)))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_0 : span (checks 6) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_12 : span (checks 6) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_24 : span (checks 6) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_36 : span (checks 6) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_48 : span (checks 6) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_60 : span (checks 6) 12 60 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_72 : span (checks 6) 12 72 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_84 : span (checks 6) 12 84 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_96 : span (checks 6) 12 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_108 : span (checks 6) 12 108 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_120 : span (checks 6) 12 120 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_132 : span (checks 6) 12 132 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_144 : span (checks 6) 12 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_156 : span (checks 6) 12 156 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_168 : span (checks 6) 12 168 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_180 : span (checks 6) 12 180 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_192 : span (checks 6) 12 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_204 : span (checks 6) 12 204 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_216 : span (checks 6) 12 216 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_228 : span (checks 6) 12 228 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_240 : span (checks 6) 12 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_252 : span (checks 6) 12 252 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_264 : span (checks 6) 12 264 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_276 : span (checks 6) 12 276 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_288 : span (checks 6) 12 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_300 : span (checks 6) 12 300 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_312 : span (checks 6) 12 312 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_324 : span (checks 6) 12 324 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_336 : span (checks 6) 12 336 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_348 : span (checks 6) 12 348 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_360 : span (checks 6) 12 360 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_372 : span (checks 6) 12 372 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_384 : span (checks 6) 12 384 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_396 : span (checks 6) 12 396 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_408 : span (checks 6) 12 408 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_420 : span (checks 6) 12 420 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_432 : span (checks 6) 12 432 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_444 : span (checks 6) 12 444 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_456 : span (checks 6) 12 456 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_468 : span (checks 6) 12 468 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_480 : span (checks 6) 12 480 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_492 : span (checks 6) 12 492 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_504 : span (checks 6) 12 504 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_516 : span (checks 6) 12 516 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_528 : span (checks 6) 12 528 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_540 : span (checks 6) 12 540 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_552 : span (checks 6) 12 552 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_564 : span (checks 6) 12 564 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_576 : span (checks 6) 12 576 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_588 : span (checks 6) 12 588 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_600 : span (checks 6) 12 600 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_612 : span (checks 6) 12 612 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_624 : span (checks 6) 12 624 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_636 : span (checks 6) 12 636 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_648 : span (checks 6) 12 648 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_660 : span (checks 6) 12 660 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_672 : span (checks 6) 12 672 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_684 : span (checks 6) 12 684 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_696 : span (checks 6) 12 696 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_708 : span (checks 6) 12 708 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_720 : span (checks 6) 12 720 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_732 : span (checks 6) 12 732 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_744 : span (checks 6) 12 744 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_756 : span (checks 6) 12 756 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_768 : span (checks 6) 12 768 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_780 : span (checks 6) 12 780 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_792 : span (checks 6) 12 792 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_804 : span (checks 6) 12 804 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_816 : span (checks 6) 12 816 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_828 : span (checks 6) 12 828 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_840 : span (checks 6) 12 840 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_852 : span (checks 6) 12 852 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_864 : span (checks 6) 12 864 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_876 : span (checks 6) 12 876 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_888 : span (checks 6) 12 888 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_900 : span (checks 6) 12 900 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_912 : span (checks 6) 12 912 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_924 : span (checks 6) 12 924 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_936 : span (checks 6) 12 936 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_948 : span (checks 6) 12 948 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_960 : span (checks 6) 12 960 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_972 : span (checks 6) 12 972 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_984 : span (checks 6) 12 984 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_996 : span (checks 6) 12 996 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1008 : span (checks 6) 12 1008 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1020 : span (checks 6) 12 1020 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1032 : span (checks 6) 12 1032 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1044 : span (checks 6) 12 1044 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1056 : span (checks 6) 12 1056 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1068 : span (checks 6) 12 1068 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_1080 : span (checks 6) 6 1080 = true := by decide +kernel

lemma entire6 : span (checks 6) 1086 0 = true := (@span_join (checks 6) 540 0 546 (@span_join (checks 6) 264 0 276 (@span_join (checks 6) 132 0 132 (@span_join (checks 6) 60 0 72 (@span_join (checks 6) 24 0 36 (@span_join (checks 6) 12 0 12 block6_0 block6_12) (@span_join (checks 6) 12 24 24 block6_24 (@span_join (checks 6) 12 36 12 block6_36 block6_48))) (@span_join (checks 6) 36 60 36 (@span_join (checks 6) 12 60 24 block6_60 (@span_join (checks 6) 12 72 12 block6_72 block6_84)) (@span_join (checks 6) 12 96 24 block6_96 (@span_join (checks 6) 12 108 12 block6_108 block6_120)))) (@span_join (checks 6) 60 132 72 (@span_join (checks 6) 24 132 36 (@span_join (checks 6) 12 132 12 block6_132 block6_144) (@span_join (checks 6) 12 156 24 block6_156 (@span_join (checks 6) 12 168 12 block6_168 block6_180))) (@span_join (checks 6) 36 192 36 (@span_join (checks 6) 12 192 24 block6_192 (@span_join (checks 6) 12 204 12 block6_204 block6_216)) (@span_join (checks 6) 12 228 24 block6_228 (@span_join (checks 6) 12 240 12 block6_240 block6_252))))) (@span_join (checks 6) 132 264 144 (@span_join (checks 6) 60 264 72 (@span_join (checks 6) 24 264 36 (@span_join (checks 6) 12 264 12 block6_264 block6_276) (@span_join (checks 6) 12 288 24 block6_288 (@span_join (checks 6) 12 300 12 block6_300 block6_312))) (@span_join (checks 6) 36 324 36 (@span_join (checks 6) 12 324 24 block6_324 (@span_join (checks 6) 12 336 12 block6_336 block6_348)) (@span_join (checks 6) 12 360 24 block6_360 (@span_join (checks 6) 12 372 12 block6_372 block6_384)))) (@span_join (checks 6) 72 396 72 (@span_join (checks 6) 36 396 36 (@span_join (checks 6) 12 396 24 block6_396 (@span_join (checks 6) 12 408 12 block6_408 block6_420)) (@span_join (checks 6) 12 432 24 block6_432 (@span_join (checks 6) 12 444 12 block6_444 block6_456))) (@span_join (checks 6) 36 468 36 (@span_join (checks 6) 12 468 24 block6_468 (@span_join (checks 6) 12 480 12 block6_480 block6_492)) (@span_join (checks 6) 12 504 24 block6_504 (@span_join (checks 6) 12 516 12 block6_516 block6_528)))))) (@span_join (checks 6) 276 540 270 (@span_join (checks 6) 132 540 144 (@span_join (checks 6) 60 540 72 (@span_join (checks 6) 24 540 36 (@span_join (checks 6) 12 540 12 block6_540 block6_552) (@span_join (checks 6) 12 564 24 block6_564 (@span_join (checks 6) 12 576 12 block6_576 block6_588))) (@span_join (checks 6) 36 600 36 (@span_join (checks 6) 12 600 24 block6_600 (@span_join (checks 6) 12 612 12 block6_612 block6_624)) (@span_join (checks 6) 12 636 24 block6_636 (@span_join (checks 6) 12 648 12 block6_648 block6_660)))) (@span_join (checks 6) 72 672 72 (@span_join (checks 6) 36 672 36 (@span_join (checks 6) 12 672 24 block6_672 (@span_join (checks 6) 12 684 12 block6_684 block6_696)) (@span_join (checks 6) 12 708 24 block6_708 (@span_join (checks 6) 12 720 12 block6_720 block6_732))) (@span_join (checks 6) 36 744 36 (@span_join (checks 6) 12 744 24 block6_744 (@span_join (checks 6) 12 756 12 block6_756 block6_768)) (@span_join (checks 6) 12 780 24 block6_780 (@span_join (checks 6) 12 792 12 block6_792 block6_804))))) (@span_join (checks 6) 132 816 138 (@span_join (checks 6) 60 816 72 (@span_join (checks 6) 24 816 36 (@span_join (checks 6) 12 816 12 block6_816 block6_828) (@span_join (checks 6) 12 840 24 block6_840 (@span_join (checks 6) 12 852 12 block6_852 block6_864))) (@span_join (checks 6) 36 876 36 (@span_join (checks 6) 12 876 24 block6_876 (@span_join (checks 6) 12 888 12 block6_888 block6_900)) (@span_join (checks 6) 12 912 24 block6_912 (@span_join (checks 6) 12 924 12 block6_924 block6_936)))) (@span_join (checks 6) 72 948 66 (@span_join (checks 6) 36 948 36 (@span_join (checks 6) 12 948 24 block6_948 (@span_join (checks 6) 12 960 12 block6_960 block6_972)) (@span_join (checks 6) 12 984 24 block6_984 (@span_join (checks 6) 12 996 12 block6_996 block6_1008))) (@span_join (checks 6) 36 1020 30 (@span_join (checks 6) 12 1020 24 block6_1020 (@span_join (checks 6) 12 1032 12 block6_1032 block6_1044)) (@span_join (checks 6) 12 1056 18 block6_1056 (@span_join (checks 6) 12 1068 6 block6_1068 block6_1080)))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_0 : span (checks 7) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_12 : span (checks 7) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_24 : span (checks 7) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_36 : span (checks 7) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_48 : span (checks 7) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_60 : span (checks 7) 12 60 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_72 : span (checks 7) 12 72 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_84 : span (checks 7) 12 84 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_96 : span (checks 7) 12 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_108 : span (checks 7) 12 108 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_120 : span (checks 7) 12 120 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_132 : span (checks 7) 12 132 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_144 : span (checks 7) 12 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_156 : span (checks 7) 12 156 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_168 : span (checks 7) 12 168 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_180 : span (checks 7) 12 180 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_192 : span (checks 7) 12 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_204 : span (checks 7) 12 204 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_216 : span (checks 7) 12 216 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_228 : span (checks 7) 12 228 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_240 : span (checks 7) 12 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_252 : span (checks 7) 12 252 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_264 : span (checks 7) 12 264 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_276 : span (checks 7) 12 276 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_288 : span (checks 7) 12 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_300 : span (checks 7) 12 300 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_312 : span (checks 7) 12 312 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_324 : span (checks 7) 12 324 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_336 : span (checks 7) 12 336 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_348 : span (checks 7) 12 348 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_360 : span (checks 7) 12 360 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_372 : span (checks 7) 12 372 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_384 : span (checks 7) 12 384 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_396 : span (checks 7) 12 396 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_408 : span (checks 7) 12 408 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_420 : span (checks 7) 12 420 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_432 : span (checks 7) 12 432 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_444 : span (checks 7) 12 444 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_456 : span (checks 7) 12 456 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_468 : span (checks 7) 12 468 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_480 : span (checks 7) 12 480 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_492 : span (checks 7) 12 492 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_504 : span (checks 7) 12 504 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_516 : span (checks 7) 12 516 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_528 : span (checks 7) 12 528 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_540 : span (checks 7) 12 540 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_552 : span (checks 7) 12 552 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_564 : span (checks 7) 12 564 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_576 : span (checks 7) 12 576 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_588 : span (checks 7) 12 588 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_600 : span (checks 7) 12 600 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_612 : span (checks 7) 12 612 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_624 : span (checks 7) 12 624 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_636 : span (checks 7) 12 636 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_648 : span (checks 7) 12 648 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_660 : span (checks 7) 12 660 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_672 : span (checks 7) 12 672 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_684 : span (checks 7) 12 684 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_696 : span (checks 7) 12 696 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_708 : span (checks 7) 12 708 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_720 : span (checks 7) 12 720 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_732 : span (checks 7) 12 732 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_744 : span (checks 7) 12 744 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_756 : span (checks 7) 12 756 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_768 : span (checks 7) 12 768 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_780 : span (checks 7) 12 780 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_792 : span (checks 7) 12 792 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_804 : span (checks 7) 12 804 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_816 : span (checks 7) 12 816 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_828 : span (checks 7) 12 828 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_840 : span (checks 7) 12 840 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_852 : span (checks 7) 12 852 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_864 : span (checks 7) 12 864 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_876 : span (checks 7) 12 876 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_888 : span (checks 7) 12 888 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_900 : span (checks 7) 12 900 = true := by decide +kernel

lemma entire7 : span (checks 7) 912 0 = true := (@span_join (checks 7) 456 0 456 (@span_join (checks 7) 228 0 228 (@span_join (checks 7) 108 0 120 (@span_join (checks 7) 48 0 60 (@span_join (checks 7) 24 0 24 (@span_join (checks 7) 12 0 12 block7_0 block7_12) (@span_join (checks 7) 12 24 12 block7_24 block7_36)) (@span_join (checks 7) 24 48 36 (@span_join (checks 7) 12 48 12 block7_48 block7_60) (@span_join (checks 7) 12 72 24 block7_72 (@span_join (checks 7) 12 84 12 block7_84 block7_96)))) (@span_join (checks 7) 60 108 60 (@span_join (checks 7) 24 108 36 (@span_join (checks 7) 12 108 12 block7_108 block7_120) (@span_join (checks 7) 12 132 24 block7_132 (@span_join (checks 7) 12 144 12 block7_144 block7_156))) (@span_join (checks 7) 24 168 36 (@span_join (checks 7) 12 168 12 block7_168 block7_180) (@span_join (checks 7) 12 192 24 block7_192 (@span_join (checks 7) 12 204 12 block7_204 block7_216))))) (@span_join (checks 7) 108 228 120 (@span_join (checks 7) 48 228 60 (@span_join (checks 7) 24 228 24 (@span_join (checks 7) 12 228 12 block7_228 block7_240) (@span_join (checks 7) 12 252 12 block7_252 block7_264)) (@span_join (checks 7) 24 276 36 (@span_join (checks 7) 12 276 12 block7_276 block7_288) (@span_join (checks 7) 12 300 24 block7_300 (@span_join (checks 7) 12 312 12 block7_312 block7_324)))) (@span_join (checks 7) 60 336 60 (@span_join (checks 7) 24 336 36 (@span_join (checks 7) 12 336 12 block7_336 block7_348) (@span_join (checks 7) 12 360 24 block7_360 (@span_join (checks 7) 12 372 12 block7_372 block7_384))) (@span_join (checks 7) 24 396 36 (@span_join (checks 7) 12 396 12 block7_396 block7_408) (@span_join (checks 7) 12 420 24 block7_420 (@span_join (checks 7) 12 432 12 block7_432 block7_444)))))) (@span_join (checks 7) 228 456 228 (@span_join (checks 7) 108 456 120 (@span_join (checks 7) 48 456 60 (@span_join (checks 7) 24 456 24 (@span_join (checks 7) 12 456 12 block7_456 block7_468) (@span_join (checks 7) 12 480 12 block7_480 block7_492)) (@span_join (checks 7) 24 504 36 (@span_join (checks 7) 12 504 12 block7_504 block7_516) (@span_join (checks 7) 12 528 24 block7_528 (@span_join (checks 7) 12 540 12 block7_540 block7_552)))) (@span_join (checks 7) 60 564 60 (@span_join (checks 7) 24 564 36 (@span_join (checks 7) 12 564 12 block7_564 block7_576) (@span_join (checks 7) 12 588 24 block7_588 (@span_join (checks 7) 12 600 12 block7_600 block7_612))) (@span_join (checks 7) 24 624 36 (@span_join (checks 7) 12 624 12 block7_624 block7_636) (@span_join (checks 7) 12 648 24 block7_648 (@span_join (checks 7) 12 660 12 block7_660 block7_672))))) (@span_join (checks 7) 108 684 120 (@span_join (checks 7) 48 684 60 (@span_join (checks 7) 24 684 24 (@span_join (checks 7) 12 684 12 block7_684 block7_696) (@span_join (checks 7) 12 708 12 block7_708 block7_720)) (@span_join (checks 7) 24 732 36 (@span_join (checks 7) 12 732 12 block7_732 block7_744) (@span_join (checks 7) 12 756 24 block7_756 (@span_join (checks 7) 12 768 12 block7_768 block7_780)))) (@span_join (checks 7) 60 792 60 (@span_join (checks 7) 24 792 36 (@span_join (checks 7) 12 792 12 block7_792 block7_804) (@span_join (checks 7) 12 816 24 block7_816 (@span_join (checks 7) 12 828 12 block7_828 block7_840))) (@span_join (checks 7) 24 852 36 (@span_join (checks 7) 12 852 12 block7_852 block7_864) (@span_join (checks 7) 12 876 24 block7_876 (@span_join (checks 7) 12 888 12 block7_888 block7_900)))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_0 : span (checks 8) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_12 : span (checks 8) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_24 : span (checks 8) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_36 : span (checks 8) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_48 : span (checks 8) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_60 : span (checks 8) 7 60 = true := by decide +kernel

lemma entire8 : span (checks 8) 67 0 = true := (@span_join (checks 8) 36 0 31 (@span_join (checks 8) 12 0 24 block8_0 (@span_join (checks 8) 12 12 12 block8_12 block8_24)) (@span_join (checks 8) 12 36 19 block8_36 (@span_join (checks 8) 12 48 7 block8_48 block8_60)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block9_0 : span (checks 9) 1 0 = true := by decide +kernel

lemma entire9 : span (checks 9) 1 0 = true := block9_0


set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem lower : ∀ s : Nat, HasCircuitSize 7 target s → 10 ≤ s := by
  refine prove_base 7 146 9 target rows roots [] count lookup parents
    ⟨pt 7 0, pt 7 12, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok entire0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire9 i (Nat.zero_le i) hi)

end Leaf

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
      ⟨.and, [6, 7]⟩,
      ⟨.or, [3, 0]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.and, [4, 10]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.and, [2, 12]⟩,
      ⟨.and, [5, 1]⟩,
      ⟨.or, [13, 14]⟩,
      ⟨.or, [11, 15]⟩], 16⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem valueUpper : HasCircuitSize 7 Leaf.target 10 := by
  exact ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109335__k10

theorem PEqualNP.Outside.V_meta_109335__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((Nat.lor (Nat.shiftLeft 18446740762289697008 64) 18441955481521680384) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((Nat.lor (Nat.shiftLeft 18446740762289697008 64) 18441955481521680384) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109335__k10.valueUpper, PEqualNP.Outside.V_meta_109335__k10.Leaf.lower⟩
