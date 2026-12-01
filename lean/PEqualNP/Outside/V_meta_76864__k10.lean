import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_76864__k10
namespace Donor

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

end Donor

namespace Faces

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Signed

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 480

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 240 := ((x >>> 240) ^^^ x).setWidth 240
def cuts (ws : List W) : BitVec 240 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 240) ++ (0 : BitVec 240)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 240) (w : W) : Prop :=
  w.getLsbD (240+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 240) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 240+i.val < 480 := by omega
  have hi' : i.val < 480 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 240) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 240)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

set_option maxRecDepth 100000 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    !((a :: b :: r).contains w) && (((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

set_option maxRecDepth 100000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hnew : z ∉ a :: b :: r) (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨by simp [hnew], ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

set_option maxRecDepth 100000 in
theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        have absent : z ∉ a :: b :: r := fun hz =>
          hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk absent (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

set_option maxRecDepth 100000 in
theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 480 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 480)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 480) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 480) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 480) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0 : W)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

theorem bound_from_search (F : (Fin 5 → Bool) → Bool) (inputs : List W) (width : inputs.length = 5)
    (nd : inputs.Nodup) (reject : search 7 inputs = false)
    (sample : ∀ k : Fin 480, F (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) :
    7 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 480) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 5) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a c : ℕ} (h : a ≤ c) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t c inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 7 inputs nd (lift low run)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def maskN : Nat := 1766847064778384329583297500742918515827483896875618958121606201292619775

def sepN (w : Nat) : Nat := (w >>> 240) % 1766847064778384329583297500742918515827483896875618958121606201292619776 ^^^ w % 1766847064778384329583297500742918515827483896875618958121606201292619776

def cutsN (ws : List Nat) : Nat := ws.foldr (fun w acc => sepN w ||| acc) 0

def opsN (a b : Nat) : List Nat :=
  [a &&& b, a ||| b, a &&& ((2 ^ 480 - 1) - b), b &&& ((2 ^ 480 - 1) - a)]

def dispatchN (extra : Nat) (next : Nat → List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  let base := cutsN r
  (opsN a b).any fun w =>
    let v := sepN w ||| base
    !((a :: b :: r).contains w) && (((v == maskN) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sepN a == maskN) && next (extra - 1) (w :: a :: r)) ||
                      ((v ||| sepN b == maskN) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sepN a ||| sepN b == maskN) && next (extra - 2) (w :: a :: b :: r)))

def reachedN (ws : List Nat) : Bool :=
  ws == [goal.toNat] || ws == [(~~~goal).toNat]

def optimizeN : Nat → Nat → List Nat → Bool
  | 0, _, ws => reachedN ws
  | k + 1, extra, ws => reachedN ws ||
    (pairs ws).any (fun (a, b, r) => dispatchN extra (optimizeN k) a b r)

def searchN (n : Nat) (inputs : List Nat) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (cutsN ws == maskN) && optimizeN n (n + 1 - ws.length) ws

lemma singleMap (f : W → Nat) (xs : List W) :
    singles (xs.map f) = (singles xs).map (fun (a, r) => (f a, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [singles, ih, List.map_map, Function.comp_def]

lemma pairMap (f : W → Nat) (xs : List W) :
    pairs (xs.map f) = (pairs xs).map (fun (a, b, r) => (f a, f b, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [pairs, singleMap, ih, List.map_map, Function.comp_def]

lemma maskMap : maskN = (-1 : BitVec 240).toNat := by decide

lemma sepMap (w : W) : sepN w.toNat = (sep w).toNat := by
  simp [sepN, sep, BitVec.toNat_setWidth]

lemma cutsMap (ws : List W) : cutsN (ws.map BitVec.toNat) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change sepN w.toNat ||| cutsN (ws.map BitVec.toNat) = (sep w ||| cuts ws).toNat
    rw [sepMap, ih, BitVec.toNat_or]

lemma opsMap (a b : W) : (ops a b).map BitVec.toNat = opsN a.toNat b.toNat := by
  simp [ops, opsN]

lemma equalBits {n : Nat} (a b : BitVec n) : (a.toNat == b.toNat) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_inj]

lemma containsMap (ws : List W) (w : W) :
    (ws.map BitVec.toNat).contains w.toNat = ws.contains w := by
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem, List.mem_map, BitVec.toNat_inj]

lemma reachedMap (ws : List W) : reachedN (ws.map BitVec.toNat) = (ws == [goal] || ws == [~~~goal]) := by
  have same (w : W) : (ws.map BitVec.toNat == [w.toNat]) = (ws == [w]) := by
    change (ws.map BitVec.toNat == ([w] : List W).map BitVec.toNat) = _
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact List.map_inj_right (fun _ _ h => BitVec.toNat_inj.mp h)
  simp only [reachedN, same]

lemma dispatchMap (extra : Nat) (nextN : Nat → List Nat → Bool) (next : Nat → List W → Bool)
    (agree : ∀ e ws, nextN e (ws.map BitVec.toNat) = next e ws) (a b : W) (r : List W) :
    dispatchN extra nextN a.toNat b.toNat (r.map BitVec.toNat) = dispatch extra next a b r := by
  simp only [dispatchN, dispatch, ← opsMap, List.any_map]
  apply List.any_congr rfl
  intro w
  simpa only [Function.comp_apply, sepMap, cutsMap, ← BitVec.toNat_or, maskMap, equalBits,
    ← List.map_cons, containsMap, agree]

lemma optimizeMap (depth extra : Nat) (ws : List W) :
    optimizeN depth extra (ws.map BitVec.toNat) = optimized depth extra ws := by
  induction depth generalizing extra ws with
  | zero => exact reachedMap ws
  | succ n ih =>
    simp only [optimizeN, optimized, reachedMap, pairMap, List.any_map]
    congr 1
    apply List.any_congr rfl
    rintro ⟨a, b, r⟩
    exact dispatchMap extra (optimizeN n) (optimized n) ih a b r

lemma searchMap (n : Nat) (ws : List W) :
    searchN n (ws.map BitVec.toNat) = search n ws := by
  simp only [searchN, search, List.sublists_map, List.any_map]
  apply List.any_congr rfl
  intro a
  simp only [Function.comp_apply, List.length_map, cutsMap, maskMap, equalBits, optimizeMap]

def lastN (a b : Nat) (r : List Nat) : Bool :=
  if r.isEmpty then (opsN a b).any fun w =>
    !([a, b].contains w) && reachedN [w]
  else false

lemma reachedCuts (w : Nat) (h : reachedN [w] = true) : (sepN w == maskN) = true := by
  have hits : w = goal.toNat ∨ w = (~~~goal).toNat := by simpa [reachedN] using h
  obtain rfl | rfl := hits <;> decide

lemma lastEq (e a b : Nat) (r : List Nat) :
    lastN a b r = dispatchN e (fun _ => reachedN) a b r := by
  cases r with
  | nil =>
    simp only [lastN, List.isEmpty_nil, if_true, dispatchN, cutsN, List.foldr_nil, Nat.or_zero]
    apply List.any_congr rfl
    intro w
    have two (x : Nat) : reachedN [w, x] = false := by simp [reachedN]
    have three : reachedN [w, a, b] = false := by simp [reachedN]
    simp only [two, three, Bool.and_false, Bool.or_false]
    cases h : reachedN [w] with
    | false => simp [h]
    | true => simp [h, reachedCuts w h]
  | cons x xs => simp [lastN, dispatchN, reachedN]

def directN : Nat → Nat → List Nat → Bool
  | 0, _, ws => reachedN ws
  | 1, _, ws => reachedN ws || (pairs ws).any (fun (a, b, r) => lastN a b r)
  | k + 2, extra, ws => reachedN ws ||
    (pairs ws).any (fun (a, b, r) => dispatchN extra (directN (k + 1)) a b r)

lemma directEq (n : Nat) : directN n = optimizeN n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext e ws
    cases n with
    | zero =>
      simp only [directN, optimizeN]
      congr 1
      apply List.any_congr rfl
      rintro ⟨a, b, r⟩
      exact lastEq e a b r
    | succ n => simp only [directN, optimizeN, ih]

namespace High

def F (x : Fin 5 → Bool) : Bool := (3941132424 : ℕ).testBit (∑ i : Fin 5, if x i then 2 ^ i.val else 0)

def rows : List W := [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]

def rowsN : List Nat := [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair0 : dispatchN 3 (optimizeN 6) 182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743 [403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair1 : dispatchN 3 (optimizeN 6) 182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564 [200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair2 : dispatchN 3 (optimizeN 6) 182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344 [200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair3 : dispatchN 3 (optimizeN 6) 182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960 [200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair4 : dispatchN 3 (optimizeN 6) 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564 [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair5 : dispatchN 3 (optimizeN 6) 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344 [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair6 : dispatchN 3 (optimizeN 6) 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960 [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair7 : dispatchN 3 (optimizeN 6) 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344 [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair8 : dispatchN 3 (optimizeN 6) 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960 [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair9 : dispatchN 3 (optimizeN 6) 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960 [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma rejectN : searchN 7 rowsN = false := by
  have pairList : pairs rowsN = [
    (182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, [403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]),
    (182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, [200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]),
    (182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, [200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]),
    (182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960, [200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344]),
    (200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]),
    (200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]),
    (200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960, [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344]),
    (403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960]),
    (403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960, [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344]),
    (806448215004316516436299614183499830948328597179718536266539493335832164499740707494170277850789020276033738240831862149508842025761059466383344, 1612892217233518486100424790145036707276735598407836148474619664558951074503629875219279531809527039925083413669629429522591305746770208600616960, [182938980526500934337360168396270653474574762481561178466245532677304973457891353065065617543722670900225437042886453438938970282993129618534911, 200495301849382993166494288913715649178586721115650335381345565012485405191777813147830003339895240450154674584606671163172985437434560386055743, 403539000929983534434911578837363849048826014227942872627595005523158217670461824073535249909212107379033589242677663153030765562752107522543564])] := by decide
  have parts : (pairs rowsN).any (fun (a, b, r) => dispatchN 3 (optimizeN 6) a b r) = false := by
    rw [pairList]
    simp only [List.any_cons, List.any_nil, checkPair0, checkPair1, checkPair2, checkPair3, checkPair4, checkPair5, checkPair6, checkPair7, checkPair8, checkPair9, Bool.false_or]
  have root : optimizeN 7 3 rowsN = false := by
    rw [optimizeN, parts] <;> decide
  have full : rowsN.sublists.filter (fun ws => cutsN ws == maskN) = [rowsN] := by decide
  unfold searchN
  apply List.any_eq_false.mpr
  intro ws hw
  by_cases hc : (cutsN ws == maskN) = true
  · have kept : ws ∈ rowsN.sublists.filter (fun w => cutsN w == maskN) :=
      List.mem_filter.mpr ⟨hw, hc⟩
    rw [full] at kept
    obtain rfl := List.mem_singleton.mp kept
    rw [show 7 + 1 - rowsN.length = 3 by decide, root] <;> simp
  · have noCut : (cutsN ws == maskN) = false := by simpa using hc
    simp [noCut]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem reject : search 7 rows = false := by
  rw [← searchMap, show rows.map BitVec.toNat = rowsN by decide]
  exact rejectN

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lower (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) :
    7 < binaryCost gs :=
  bound_from_search F rows rfl (by decide) reject (by decide +kernel) gs o hg he

end High

namespace Low

def F (x : Fin 5 → Bool) : Bool := (3939035272 : ℕ).testBit (∑ i : Fin 5, if x i then 2 ^ i.val else 0)

def rows : List W := [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]

def rowsN : List Nat := [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair0 : dispatchN 3 (optimizeN 6) 45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223 [881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair1 : dispatchN 3 (optimizeN 6) 45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572 [50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair2 : dispatchN 3 (optimizeN 6) 45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776 [50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair3 : dispatchN 3 (optimizeN 6) 45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872 [50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair4 : dispatchN 3 (optimizeN 6) 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572 [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair5 : dispatchN 3 (optimizeN 6) 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776 [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair6 : dispatchN 3 (optimizeN 6) 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872 [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair7 : dispatchN 3 (optimizeN 6) 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776 [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair8 : dispatchN 3 (optimizeN 6) 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872 [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checkPair9 : dispatchN 3 (optimizeN 6) 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872 [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572] = false :=
  by rw [← directEq]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma rejectN : searchN 7 rowsN = false := by
  have pairList : pairs rowsN = [
    (45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, [881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]),
    (45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, [50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]),
    (45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, [50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]),
    (45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872, [50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776]),
    (50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]),
    (50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]),
    (50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872, [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776]),
    (881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872]),
    (881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872, [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776]),
    (2542923466262143487078292930820372604750565717663175059626914831169434424859664663377859156594677343719168452741065034920807424088340074164129776, 2744534467295656357950747566881049642439254014604534289612079453591995732103095421897571086130032761017089204463927224888677975403017579914063872, [45734745184949223572501322359309960150183980777702169136776433853748253506857544422804421571146032972316604745527536630760353545544089686913535, 50123821908983778929325542157463051139607793996467935030667720855724305687922351133003557056955940058345383413016968977371414126390300301852223, 881321891162004920831836169917298356133888893821561232989984548639136682763527065993003414445417658232284996664395318248204144206042867872026572])] := by decide
  have parts : (pairs rowsN).any (fun (a, b, r) => dispatchN 3 (optimizeN 6) a b r) = false := by
    rw [pairList]
    simp only [List.any_cons, List.any_nil, checkPair0, checkPair1, checkPair2, checkPair3, checkPair4, checkPair5, checkPair6, checkPair7, checkPair8, checkPair9, Bool.false_or]
  have root : optimizeN 7 3 rowsN = false := by
    rw [optimizeN, parts] <;> decide
  have full : rowsN.sublists.filter (fun ws => cutsN ws == maskN) = [rowsN] := by decide
  unfold searchN
  apply List.any_eq_false.mpr
  intro ws hw
  by_cases hc : (cutsN ws == maskN) = true
  · have kept : ws ∈ rowsN.sublists.filter (fun w => cutsN w == maskN) :=
      List.mem_filter.mpr ⟨hw, hc⟩
    rw [full] at kept
    obtain rfl := List.mem_singleton.mp kept
    rw [show 7 + 1 - rowsN.length = 3 by decide, root] <;> simp
  · have noCut : (cutsN ws == maskN) = false := by simpa using hc
    simp [noCut]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem reject : search 7 rows = false := by
  rw [← searchMap, show rows.map BitVec.toNat = rowsN by decide]
  exact rejectN

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lower (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) :
    7 < binaryCost gs :=
  bound_from_search F rows rfl (by decide) reject (by decide +kernel) gs o hg he

end Low

end Signed
end Faces

namespace Donor
open PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool := (16927034874224240776 : Nat).testBit (tableIndex x)
def face1 (x : Fin 5 → Bool) : Bool := (3941132424 : Nat).testBit (tableIndex x)

lemma dep : ∃ x : Fin 6 → Bool, target (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ target x := by
  refine ⟨fun i => (21 : Nat).testBit i.val,?_⟩
  decide +kernel

lemma nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool, target (Fin.snoc y b) ≠ target (Fin.snoc y' b) := by
  intro b
  exact ⟨fun _ => false, fun _ => true, by cases b <;> decide +kernel⟩

lemma face0_eq : ∀ x : Fin 5 → Bool, target (Fin.snoc x false) = Faces.Signed.Low.F x := by decide +kernel
lemma face1_eq : ∀ x : Fin 5 → Bool, target (Fin.snoc x true) = Faces.Signed.High.F x := by decide +kernel

open PEqualNP.CircuitLowerBounds

theorem lower : ∀ s, HasCircuitSize 6 target s → 10 ≤ s := by
  intro s hs
  obtain ⟨b,t,ht,hb⟩ := gate_elim_two 5 target s dep nonconstant hs
  obtain ⟨C,hg,hsize,hfit⟩ := hb
  have hc : Faces.Signed.binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
  change C.gates.length ≤ t at hsize
  cases b
  · have hl := Faces.Signed.Low.lower C.gates C.output hg (fun x => (hfit x).trans (face0_eq x))
    omega
  · have hl := Faces.Signed.High.lower C.gates C.output hg (fun x => (hfit x).trans (face1_eq x))
    omega
end Donor

namespace Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [4, 2]⟩,
  ⟨.and, [6, 3]⟩,
  ⟨.or, [7, 1]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.and, [9, 2]⟩,
  ⟨.and, [10, 1]⟩,
  ⟨.and, [10, 5]⟩,
  ⟨.or, [11, 0]⟩,
  ⟨.or, [12, 8]⟩,
  ⟨.and, [14, 13]⟩], 15⟩

set_option maxRecDepth 4096 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874224240776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [witness, FanInTwo]
  · decide
  · decide +kernel

end Upper

end PEqualNP.Outside.V_meta_76864__k10

theorem PEqualNP.Outside.V_meta_76864__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874224240776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034874224240776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76864__k10.Upper.upper, PEqualNP.Outside.V_meta_76864__k10.Donor.lower⟩
