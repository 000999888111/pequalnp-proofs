import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77098__k8

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def upperWitness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
   ⟨.or, [6, 4]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.and, [1, 9]⟩,
   ⟨.or, [10, 5]⟩,
   ⟨.and, [7, 11]⟩,
   ⟨.not, [12]⟩], 13⟩

theorem upper :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (65287976831 : ℕ).testBit (tableIndex x)) 8 := by
  refine ⟨upperWitness, ?_, by decide, by decide +kernel⟩
  simp [upperWitness, FanInTwo]

end PEqualNP.Outside.V_meta_77098__k8

namespace PEqualNP.Outside.V_meta_77098__k8.ReadBudget

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def reads (n : ℕ) (M : Model) (j : ℕ) : List ℕ :=
  if M.pad n j then [] else if M.op j = 3 then [M.s1 j] else [M.s1 j, M.s2 j]

def allReads (n s : ℕ) (M : Model) : List ℕ :=
  ((List.range s).flatMap (reads n M)) ++ [M.so]

def CareEssential (n : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) : Prop :=
  ∀ k < n, ∃ r t, R r ∧ R t ∧ g r ≠ g t ∧
    ∀ i < n, i ≠ k → r.testBit i = t.testBit i

def CareDecrease (n : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) : Prop :=
  ∃ r t, R r ∧ R t ∧ g r = true ∧ g t = false ∧
    ∀ i < n, r.testBit i = true → t.testBit i = true

theorem mem_reads {n s j k : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hj : j < s) (hp : ¬ M.pad n j)
    (hk : M.s1 j = k ∨ M.s2 j = k) : k ∈ reads n M j := by
  by_cases h : M.op j = 3
  · have he := hv.not_eq j hj h
    have hfirst : M.s1 j = k := hk.elim id (he.trans ·)
    simp [reads, hp, h, hfirst]
  · rcases hk with hk | hk <;> simp [reads, hp, h, hk]

theorem mem_allReads {n s j k : ℕ} {M : Model} (hj : j < s) (hk : k ∈ reads n M j) :
    k ∈ allReads n s M := by
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hk⟩)

theorem input_used {n s k : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (he : CareEssential n g R) (hk : k < n) : k ∈ allReads n s M := by
  by_contra habs
  obtain ⟨r, t, hr, ht, hrt, hbits⟩ := he k hk
  have noOut : M.so ≠ k := by
    rintro rfl
    exact habs (List.mem_append_right _ (by simp))
  have noSrc (j : ℕ) (hj : j < s) (e : ℕ) (hs : e = M.s1 j ∨ e = M.s2 j) : e ≠ k := by
    intro eq
    by_cases hp : M.pad n j
    · rcases hs with hs | hs <;> rw [hs] at eq
      · exact (by omega : n + j ≠ k) (hp.2.1.symm.trans eq)
      · exact (by omega : n + j ≠ k) (hp.2.2.symm.trans eq)
    · subst e
      exact habs (mem_allReads hj (mem_reads hv hj hp (hs.imp Eq.symm Eq.symm)))
  have source_eq {j e : ℕ} (hne : e ≠ k)
      (earlier : ∀ i < j, M.w i r = M.w i t) : M.sv n j e r = M.sv n j e t := by
    by_cases hi : e < n
    · simpa [Model.sv, hi] using hbits e hi hne
    · by_cases hj : e < n + j
      · simpa [Model.sv, hi, hj] using earlier (e - n) (by omega)
      · simp [Model.sv, hi, hj]
  have gate_eq (j : ℕ) (hj : j < s) : M.w j r = M.w j t := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have earlier : ∀ i < j, M.w i r = M.w i t := fun i hi ↦ ih i hi (by omega)
      rw [hv.w_eq j hj r hr, hv.w_eq j hj t ht,
        source_eq (noSrc j hj _ (Or.inl rfl)) earlier,
        source_eq (noSrc j hj _ (Or.inr rfl)) earlier]
  exact hrt ((hv.out_eq r hr).symm.trans ((source_eq noOut gate_eq).trans (hv.out_eq t ht)))

theorem gate_used {n s j : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (hj : j < s) (hp : ¬ M.pad n j) :
    n + j ∈ allReads n s M := by
  by_cases hlast : j + 1 < s
  · obtain ⟨i, hji, hi, hs⟩ := hn.used j hlast hp
    have hnp : ¬ M.pad n i := fun h ↦ by
      rcases hs with e | e
      · exact (by omega : n + i ≠ n + j) (h.2.1.symm.trans e)
      · exact (by omega : n + i ≠ n + j) (h.2.2.symm.trans e)
    exact mem_allReads hi (mem_reads hv hi hnp hs)
  · have eq : s - 1 = j := by omega
    rcases hn.out (by omega) with h | h
    · have ho : M.so = n + j := by omega
      exact List.mem_append_right _ (by simp [ho])
    · exact (hp (eq ▸ h)).elim

def liveGates (n s : ℕ) (M : Model) : Finset ℕ :=
  (Finset.range s).filter fun j ↦ ¬ M.pad n j

def notGates (s : ℕ) (M : Model) : Finset ℕ :=
  (Finset.range s).filter fun j ↦ M.op j = 3

theorem range_sum_length (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).sum = ∑ j ∈ Finset.range s, f j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem allReads_count (n s : ℕ) (M : Model) :
    (allReads n s M).length + (notGates s M).card = 2 * (liveGates n s M).card + 1 := by
  have hlen (j : ℕ) : (reads n M j).length + (if M.op j = 3 then 1 else 0) =
      (if ¬ M.pad n j then 2 else 0) := by
    by_cases h : M.pad n j
    · have hnot : M.op j ≠ 3 := by rw [h.1]; decide
      simp [reads, h, hnot]
    · by_cases hn : M.op j = 3 <;> simp [reads, h, hn]
  have hsum := Finset.sum_congr rfl
    (fun j (_ : j ∈ Finset.range s) ↦ hlen j)
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
  have hdouble : (∑ j ∈ Finset.range s, if ¬ M.pad n j then 2 else 0) =
      2 * (liveGates n s M).card := by
    rw [liveGates, ← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [hdouble] at hsum
  simp only [Nat.cast_id] at hsum
  simp only [allReads, List.length_append, List.length_cons, List.length_nil, zero_add,
    List.length_flatMap, range_sum_length, notGates]
  omega

theorem count_bound {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (he : CareEssential n g R) :
    n + (notGates s M).card ≤ (liveGates n s M).card + 1 := by
  let shifted := (liveGates n s M).image (n + ·)
  have dis : Disjoint (Finset.range n) shifted := by
    apply Finset.disjoint_left.mpr
    intro k hk hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact (by omega : ¬ n + j < n) (Finset.mem_range.mp hk)
  have hcard : shifted.card = (liveGates n s M).card :=
    Finset.card_image_of_injective _ (fun a b h ↦ by omega)
  have hsub : Finset.range n ∪ shifted ⊆ (allReads n s M).toFinset := by
    intro k hk
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp hk with hk | hs
    · exact input_used hv he (Finset.mem_range.mp hk)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have h := Finset.mem_filter.mp hj
      exact gate_used hv hn (Finset.mem_range.mp h.1) h.2
  have lower := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [Finset.card_union_of_disjoint dis, Finset.card_range, hcard] at lower
  have upper := allReads_count n s M
  omega

theorem need_not {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hd : CareDecrease n g R) : ∃ j < s, M.op j = 3 := by
  by_contra! hnot
  obtain ⟨r, t, hr, ht, hg, hnt, hbits⟩ := hd
  have hs {j e : ℕ} (earlier : ∀ i < j, M.w i r = true → M.w i t = true)
      (h : M.sv n j e r = true) : M.sv n j e t = true := by
    by_cases hi : e < n
    · simpa [Model.sv, hi] using hbits e hi (by simpa [Model.sv, hi] using h)
    · by_cases hj : e < n + j
      · have hi' : e - n < j := by omega
        simpa [Model.sv, hi, hj] using earlier (e - n) hi' (by simpa [Model.sv, hi, hj] using h)
      · simp [Model.sv, hi, hj] at h
  have gates (j : ℕ) (hj : j < s) (h : M.w j r = true) : M.w j t = true := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have earlier : ∀ i < j, M.w i r = true → M.w i t = true := fun i hi ↦ ih i hi (by omega)
      rw [hv.w_eq j hj r hr] at h
      rw [hv.w_eq j hj t ht]
      by_cases hop0 : M.op j = 0
      · simp only [gfun, hop0, ite_true, Bool.and_eq_true] at h ⊢
        exact ⟨hs earlier h.1, hs earlier h.2⟩
      · by_cases hop1 : M.op j = 1
        · simp only [gfun, hop1, Nat.one_ne_zero, ite_false, ite_true, Bool.or_eq_true] at h ⊢
          exact h.imp (hs earlier) (hs earlier)
        · simp [gfun, hop0, hop1, hnot j hj]
  have output := hs gates ((hv.out_eq r hr).trans hg)
  rw [(hv.out_eq t ht).trans hnt] at output
  contradiction

end PEqualNP.Outside.V_meta_77098__k8.ReadBudget

namespace PEqualNP.Outside.V_meta_77098__k8.Restrict

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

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
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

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

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b)
    all_goals simp [simpAnd] at hg
    subst hg
    simp [Ok]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b)
    all_goals simp [simpOr] at hg
    subst hg
    simp [Ok]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a)
    all_goals simp [simpNot] at hg
    subst hg
    simp [Ok]
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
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
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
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

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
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
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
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
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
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
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_77098__k8.Restrict

namespace PEqualNP.Outside.V_meta_77098__k8.Relabel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
    rw [he, hw, PEqualNP.Outside.V_meta_77098__k8.Restrict.getD_snoc_eq, PEqualNP.Outside.V_meta_77098__k8.Restrict.getD_snoc_eq]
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

end PEqualNP.Outside.V_meta_77098__k8.Relabel

namespace PEqualNP.Outside.V_meta_77098__k8.ReadBudget

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem tight_normalForm {n s cap : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (he : CareEssential n g R)
    (hbudget : s + 1 = n + cap) (hnot : cap ≤ (notGates s M).card) :
    (∀ j < s, ¬ M.pad n j) ∧ (notGates s M).card = cap ∧ (allReads n s M).Nodup := by
  have hsub : liveGates n s M ⊆ Finset.range s := Finset.filter_subset _ _
  have hlive := Finset.card_le_card hsub
  rw [Finset.card_range] at hlive
  have hbound := count_bound hv hn he
  have hlive' : (liveGates n s M).card = s := by omega
  have hnot' : (notGates s M).card = cap := by omega
  have hset : liveGates n s M = Finset.range s :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hlive'])
  have hnp (j : ℕ) (hj : j < s) : ¬ M.pad n j := by
    have hm : j ∈ liveGates n s M := hset ▸ (Finset.mem_range.mpr hj)
    exact (Finset.mem_filter.mp hm).2
  refine ⟨hnp, hnot', ?_⟩
  have hcover : Finset.range (n + s) ⊆ (allReads n s M).toFinset := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply List.mem_toFinset.mpr
    by_cases hkn : k < n
    · exact input_used hv he hkn
    · have hj : k - n < s := by omega
      have hg := gate_used hv hn hj (hnp _ hj)
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hkn)] using hg
  have hcards := Finset.card_le_card hcover
  rw [Finset.card_range] at hcards
  have hcount := allReads_count n s M
  rw [hlive', hnot'] at hcount
  have hlength : (allReads n s M).length = n + s := by omega
  rw [List.nodup_iff_le_length_dedup, ← List.card_toFinset, hlength]
  exact hcards

end PEqualNP.Outside.V_meta_77098__k8.ReadBudget

namespace PEqualNP.Outside.V_meta_77098__k8.FirstBinary

open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_77098__k8.ReadBudget

def signed (inv : Bool) (r pin : ℕ) : Bool :=
  if inv then !r.testBit pin else r.testBit pin

def NoFactor (n : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) : Prop :=
  ∀ a b, a < n → b < n → a ≠ b → ∀ (sa sb : Bool) (op : ℕ), op < 2 →
    ∃ r t, R r ∧ R t ∧ g r ≠ g t ∧
      (∀ i < n, i ≠ a → i ≠ b → r.testBit i = t.testBit i) ∧
      gfun op (signed sa r a) (signed sb r b) =
        gfun op (signed sa t a) (signed sb t b)

theorem NoFactor.mono {n : ℕ} {g : ℕ → Bool} {R S : ℕ → Prop}
    (h : NoFactor n g R) (incl : ∀ r, R r → S r) : NoFactor n g S := by
  intro a b ha hb hn sa sb op ho
  obtain ⟨r, t, hr, ht, rest⟩ := h a b ha hb hn sa sb op ho
  exact ⟨r, t, incl r hr, incl t ht, rest⟩

private theorem range_pairwise {s : ℕ} {P : ℕ → ℕ → Prop}
    (h : (List.range s).Pairwise P) {j k : ℕ} (hjk : j < k) (hk : k < s) :
    P j k := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [List.range_succ, List.pairwise_append] at h
    by_cases hks : k < s
    · exact ih h.1 hks
    · have eq : k = s := by omega
      subst k
      exact h.2.2 j (List.mem_range.mpr hjk) s (by simp)

def ReadsAt (n s : ℕ) (M : Model) (j e : ℕ) : Prop :=
  (j < s ∧ e ∈ reads n M j) ∨ (j = s ∧ e = M.so)

theorem unique_reader {n s : ℕ} {M : Model} (hd : (allReads n s M).Nodup)
    {j k e : ℕ} (hj : ReadsAt n s M j e) (hk : ReadsAt n s M k e) : j = k := by
  have hp := List.nodup_append.mp hd
  have hs := List.nodup_flatMap.mp hp.1
  rcases hj with ⟨hj, hje⟩ | ⟨rfl, rfl⟩
  · rcases hk with ⟨hk, hke⟩ | ⟨rfl, rfl⟩
    · rcases lt_trichotomy j k with hlt | eq | hgt
      · have disj : List.Disjoint (reads n M j) (reads n M k) := by
          exact range_pairwise hs.2 hlt hk
        exact (disj hje hke).elim
      · exact eq
      · have disj : List.Disjoint (reads n M k) (reads n M j) := by
          exact range_pairwise hs.2 hgt hj
        exact (disj hke hje).elim
    · exact (hp.2.2 M.so (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hje⟩) M.so (by simp) rfl).elim
  · rcases hk with ⟨hk, hke⟩ | ⟨rfl, _⟩
    · exact (hp.2.2 M.so (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hke⟩) M.so (by simp) rfl).elim
    · rfl

structure Operand (n : ℕ) (M : Model) (j e : ℕ) where
  pin : ℕ
  pin_lt : pin < n
  inv : Bool
  place : ℕ
  law :
    (inv = false ∧ place = j ∧ e = pin) ∨
    (inv = true ∧ place < j ∧ e = n + place ∧ M.op place = 3 ∧ M.s1 place = pin)

theorem Operand.place_le {n j e : ℕ} {M : Model} (A : Operand n M j e) : A.place ≤ j := by
  rcases A.law with h | h
  · omega
  · omega

theorem Operand.raw_read {n s j e : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (A : Operand n M j e) (hv : Valid n s g R M)
    (he : ReadsAt n s M j e) (hj : j < s) : ReadsAt n s M A.place A.pin := by
  rcases A.law with ⟨_, hp, hraw⟩ | ⟨_, hp, _, hop, hs⟩
  · rwa [hp, ← hraw]
  · have hlt : A.place < s := hp.trans hj
    refine Or.inl ⟨hlt, mem_reads hv hlt ?_ (Or.inl hs)⟩
    intro hpad
    have := hpad.1
    omega

theorem Operand.value {n s j e r : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (A : Operand n M j e) (hv : Valid n s g R M) (hr : R r) (hj : j < s) :
    M.sv n j e r = signed A.inv r A.pin := by
  rcases A.law with ⟨hsgn, _, he⟩ | ⟨hsgn, hp, he, ho, hs⟩
  · simp [Model.sv, signed, he, hsgn, A.pin_lt]
  · have hnot : ¬ n + A.place < n := by omega
    have hlt : n + A.place < n + j := by omega
    simp only [he, Model.sv, hnot, ite_false, hlt, ite_true, Nat.add_sub_cancel_left]
    rw [hv.w_eq A.place (hp.trans hj) r hr]
    simp [signed, hsgn, gfun, ho, Model.sv, hs, A.pin_lt]

theorem operand_exists {n s j e : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (hj : j < s) (hlimit : e < n + j)
    (he : M.s1 j = e ∨ M.s2 j = e)
    (hbefore : ∀ i < j, 2 ≤ M.op i) : Nonempty (Operand n M j e) := by
  by_cases hraw : e < n
  · exact ⟨⟨e, hraw, false, j, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  let i := e - n
  have hi : i < j := by omega
  have hie : e = n + i := by omega
  have hop : M.op i = 3 := by
    have hlo := hbefore i hi
    have hhi := hv.op_lt i (hi.trans hj)
    by_contra hne
    have htwo : M.op i = 2 := by omega
    have hpad := hn.padOp i (hi.trans hj) htwo
    obtain ⟨h1, h2⟩ := hn.noPadRd j hj i hi hpad
    exact he.elim (fun h ↦ h1 (h.trans hie)) (fun h ↦ h2 (h.trans hie))
  have hpin : M.s1 i < n := by
    by_contra! hpin
    let k := M.s1 i - n
    have hnp : ¬ M.pad n i := fun h ↦ by have := h.1; omega
    have hl := hv.s1_le i (hi.trans hj)
    have hnle := (hn.noF i (hi.trans hj) hnp).1
    have hk : k < i := by omega
    have hki : M.s1 i = n + k := by omega
    have hlo := hbefore k (hk.trans hi)
    have hhi := hv.op_lt k (hk.trans (hi.trans hj))
    have hopk : M.op k = 2 ∨ M.op k = 3 := by omega
    rcases hopk with ht | ht
    · exact (hn.noPadRd i (hi.trans hj) k hk (hn.padOp k (hk.trans (hi.trans hj)) ht)).1 hki
    · exact hn.notNot i (hi.trans hj) k hk hop ht hki
  exact ⟨⟨M.s1 i, hpin, true, i, Or.inr ⟨rfl, hi, hie, hop, rfl⟩⟩⟩

theorem no_factor {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (he : CareEssential n g R) (hn2 : 2 ≤ n)
    (hd : (allReads n s M).Nodup) (hbad : NoFactor n g R) : False := by
  have hex : ∃ j, j < s ∧ M.op j < 2 := by
    by_contra! hall
    have hsub : liveGates n s M ⊆ notGates s M := by
      intro j hj
      obtain ⟨hj, hnp⟩ := Finset.mem_filter.mp hj
      have hjs := Finset.mem_range.mp hj
      have hhigh := hall j hjs
      have hlow := hv.op_lt j hjs
      have hne : M.op j ≠ 2 := fun h ↦ hnp (hn.padOp j hjs h)
      exact Finset.mem_filter.mpr ⟨hj, by omega⟩
    have hun := Finset.card_le_card hsub
    have hcount := count_bound hv hn he
    omega
  let j := Nat.find hex
  obtain ⟨hj, hbinary⟩ : j < s ∧ M.op j < 2 := Nat.find_spec hex
  have hbefore (i : ℕ) (hi : i < j) : 2 ≤ M.op i := by
    have := Nat.find_min hex hi
    omega
  have hnp : ¬ M.pad n j := fun h ↦ by have := h.1; omega
  have hs1 : M.s1 j < n + j := by
    have := hv.s1_le j hj
    have := (hn.noF j hj hnp).1
    omega
  have hs2 : M.s2 j < n + j := by
    have := hv.s2_le j hj
    have := (hn.noF j hj hnp).2
    omega
  have hsep : M.s1 j ≠ M.s2 j := by
    rcases hn.ord j hj hnp with h | h
    · omega
    · have := h.1
      omega
  obtain ⟨A⟩ := operand_exists hv hn hj hs1 (Or.inl rfl) hbefore
  obtain ⟨B⟩ := operand_exists hv hn hj hs2 (Or.inr rfl) hbefore
  have ar : ReadsAt n s M j (M.s1 j) := Or.inl ⟨hj, mem_reads hv hj hnp (Or.inl rfl)⟩
  have br : ReadsAt n s M j (M.s2 j) := Or.inl ⟨hj, mem_reads hv hj hnp (Or.inr rfl)⟩
  have ap := A.raw_read hv ar hj
  have bp := B.raw_read hv br hj
  have hpin : A.pin ≠ B.pin := by
    intro e
    have hp := unique_reader hd ap (e.symm ▸ bp)
    rcases A.law with ⟨_, ha, ea⟩ | ⟨_, ha, ea, _⟩
    · rcases B.law with ⟨_, hb, eb⟩ | ⟨_, hb, eb, _⟩
      · exact hsep (ea.trans (e.trans eb.symm))
      · omega
    · rcases B.law with ⟨_, hb, eb⟩ | ⟨_, hb, eb, _⟩
      · omega
      · exact hsep (by omega)
  obtain ⟨r, t, hr, ht, hdiff, hbit, hbinaryval⟩ :=
    hbad A.pin B.pin A.pin_lt B.pin_lt hpin A.inv B.inv (M.op j) hbinary
  have hjval : M.w j r = M.w j t := by
    rw [hv.w_eq j hj r hr, hv.w_eq j hj t ht, A.value hv hr hj, A.value hv ht hj,
      B.value hv hr hj, B.value hv ht hj]
    exact hbinaryval
  have source_eq {i e : ℕ} (hij : i ≠ j) (hia : i ≠ A.place) (hib : i ≠ B.place)
      (used : ReadsAt n s M i e)
      (earlier : ∀ k < i, k = j ∨ (k ≠ A.place ∧ k ≠ B.place) → M.w k r = M.w k t) :
      M.sv n i e r = M.sv n i e t := by
    by_cases hraw : e < n
    · have hpa : e ≠ A.pin := fun x ↦ hia (unique_reader hd (x ▸ used) ap)
      have hpb : e ≠ B.pin := fun x ↦ hib (unique_reader hd (x ▸ used) bp)
      simpa [Model.sv, hraw] using hbit e hraw hpa hpb
    · by_cases hprev : e < n + i
      · let k := e - n
        have hk : k < i := by omega
        have e' : e = n + k := by omega
        have skip : k = j ∨ (k ≠ A.place ∧ k ≠ B.place) := by
          by_cases hkj : k = j
          · exact Or.inl hkj
          · right
            constructor
            · intro hka
              rcases A.law with ha | ha
              · exact hkj (hka.trans ha.2.1)
              · have eq : e = M.s1 j := by omega
                exact hij (unique_reader hd (eq ▸ used) ar)
            · intro hkb
              rcases B.law with hb | hb
              · exact hkj (hkb.trans hb.2.1)
              · have eq : e = M.s2 j := by omega
                exact hij (unique_reader hd (eq ▸ used) br)
        simpa [Model.sv, hraw, hprev, k] using earlier k hk skip
      · simp [Model.sv, hraw, hprev]
  have gate_eq (i : ℕ) (hi : i < s) (hok : i = j ∨ (i ≠ A.place ∧ i ≠ B.place)) :
      M.w i r = M.w i t := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases hok with rfl | ⟨hia, hib⟩
      · exact hjval
      by_cases hij : i = j
      · exact hij.symm ▸ hjval
      rw [hv.w_eq i hi r hr, hv.w_eq i hi t ht]
      by_cases hp : M.pad n i
      · simp [gfun, hp.1]
      · have earlier (k : ℕ) (hk : k < i)
            (hskip : k = j ∨ (k ≠ A.place ∧ k ≠ B.place)) : M.w k r = M.w k t :=
          ih k hk (hk.trans hi) hskip
        have hu1 : ReadsAt n s M i (M.s1 i) :=
          Or.inl ⟨hi, mem_reads hv hi hp (Or.inl rfl)⟩
        have hu2 : ReadsAt n s M i (M.s2 i) :=
          Or.inl ⟨hi, mem_reads hv hi hp (Or.inr rfl)⟩
        rw [source_eq hij hia hib hu1 earlier, source_eq hij hia hib hu2 earlier]
  have hs : s ≠ j := by omega
  have hsa : s ≠ A.place := by have := A.place_le; omega
  have hsb : s ≠ B.place := by have := B.place_le; omega
  have hout := source_eq hs hsa hsb (Or.inr ⟨rfl, rfl⟩) gate_eq
  exact hdiff ((hv.out_eq r hr).symm.trans (hout.trans (hv.out_eq t ht)))

end PEqualNP.Outside.V_meta_77098__k8.FirstBinary

namespace PEqualNP.Outside.V_meta_77098__k8.OneNot

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def Extremes (n : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) : Prop :=
  ∃ lo hi, R lo ∧ R hi ∧ g lo = true ∧ g hi = false ∧
    ∀ i < n, lo.testBit i = false ∧ hi.testBit i = true

private theorem gfun_imp {op : ℕ} {a b c d : Bool} (hn : op ≠ 3)
    (ha : a = true → c = true) (hb : b = true → d = true) :
    gfun op a b = true → gfun op c d = true := by
  by_cases h0 : op = 0
  · simp only [gfun, h0, ite_true, Bool.and_eq_true]
    exact fun h ↦ ⟨ha h.1, hb h.2⟩
  by_cases h1 : op = 1
  · simp only [gfun, h1, Nat.one_ne_zero, ite_false, ite_true, Bool.or_eq_true]
    exact Or.imp ha hb
  simp [gfun, h0, h1, hn]

theorem sole_not_eq_output {n s d : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (he : Extremes n g R)
    (only : ∀ j < s, j ≠ d → M.op j ≠ 3) :
    ∀ r, R r → M.w d r = g r := by
  have compare {r t : ℕ} (hr : R r) (ht : R t)
      (pin : ∀ i < n, r.testBit i = true → t.testBit i = true)
      (marked : M.w d r = true → M.w d t = true) : g r = true → g t = true := by
    have wire {j k : ℕ} (earlier : ∀ i < j, M.w i r = true → M.w i t = true) :
        M.sv n j k r = true → M.sv n j k t = true := by
      by_cases hk : k < n
      · simpa [Model.sv, hk] using pin k hk
      by_cases hl : k < n + j
      · simpa [Model.sv, hk, hl] using earlier (k - n) (by omega)
      simp [Model.sv, hk, hl]
    have gate (j : ℕ) (hj : j < s) : M.w j r = true → M.w j t = true := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        by_cases hjd : j = d
        · simpa [hjd] using marked
        rw [hv.w_eq j hj r hr, hv.w_eq j hj t ht]
        exact gfun_imp (only j hj hjd) (wire fun i hi ↦ ih i hi (hi.trans hj))
          (wire fun i hi ↦ ih i hi (hi.trans hj))
    rw [← hv.out_eq r hr, ← hv.out_eq t ht]
    exact wire gate
  obtain ⟨lo, hi, hlo, hhi, glo, ghi, corners⟩ := he
  have up (r : ℕ) : ∀ i < n, lo.testBit i = true → r.testBit i = true := by
    intro i h H
    simp [(corners i h).1] at H
  have down (r : ℕ) : ∀ i < n, r.testBit i = true → hi.testBit i = true :=
    fun i h _ ↦ (corners i h).2
  intro r hr
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h ↦ compare hlo hr (up r) (fun _ ↦ h) glo,
    fun h ↦ by
      by_contra bad
      have contra := compare hr hhi (down r) (fun a ↦ (bad a).elim) h
      simp [ghi] at contra⟩

theorem sole_not_is_last {n s d : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (he : Extremes n g R)
    (hd : d < s) (hnot : M.op d = 3) (only : ∀ j < s, j ≠ d → M.op j ≠ 3)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) :
    d = s - 1 := by
  have notpad : ¬ M.pad n d := fun h ↦ by simp [Model.pad, hnot] at h
  have descend (k : ℕ) (hk : k < s) : M.pad n (s - 1) → M.pad n (s - 1 - k) := by
    intro hp
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      have eq : s - 1 - (k + 1) + 1 = s - 1 - k := by omega
      exact hn.pre _ (by omega) (eq ▸ ih (by omega))
  have hl : ¬ M.pad n (s - 1) := by
    intro hp
    have h := descend (s - 1 - d) (by omega) hp
    rw [show s - 1 - (s - 1 - d) = d by omega] at h
    exact notpad h
  have out : M.so = n + (s - 1) := by
    rcases hn.out (by omega) with h | h
    · omega
    · exact (hl h).elim
  by_contra hdlast
  have hd' : d < s - 1 := by omega
  let t := 2 + (n + d)
  have ht : TgtOk n (s - 1) t := by
    right; right; dsimp [t]; constructor <;> omega
  have same (r : ℕ) (hr : R r) : M.w (s - 1) r = tval n M (s - 1) t r := by
    have h := hv.out_eq r hr
    have outEval : M.w (s - 1) r = g r := by
      simpa [out, Model.sv, show ¬ n + (s - 1) < n by omega,
        show n + (s - 1) < n + s by omega] using h
    rw [outEval, ← sole_not_eq_output hv he only r hr]
    simp [tval, t, Model.sv, show 2 + (n + d) ≠ 1 by omega,
      show 2 + (n + d) - 2 = n + d by omega,
      show ¬ n + d < n by omega, show n + d < n + (s - 1) by omega]
  have hv' := valid_mv hv (show s - 1 < s by omega) ht (fun _ ↦ same)
  exact hmin _ hv' (meas2_mv hv hv' (by omega) (Or.inl hl))

private theorem prior_pad {n s i j : ℕ} {M : Model}
    (hn : NF n s M) (hij : i ≤ j) (hj : j < s) (hp : M.pad n j) : M.pad n i := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    simpa [h] using hp
  | succ j ih =>
    by_cases h : i = j + 1
    · simpa [h] using hp
    · exact ih (by omega) (by omega) (hn.pre j hj hp)

theorem complement_without_not {n s p : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hn : NF n s M) (hl : LexNF n s M)
    (he : Extremes n g R) (hp : p < s) (hop : M.op p = 3)
    (only : ∀ j < s, j ≠ p → M.op j ≠ 3)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) :
    ∃ M', Valid n (s - 1) (fun r ↦ !g r) R M' ∧ NF n (s - 1) M' ∧
      LexNF n (s - 1) M' ∧ (∀ j < s - 1, M'.op j ≠ 3) := by
  have hpLast : p = s - 1 := sole_not_is_last hv hn he hp hop only hmin
  let Pfx : Model := { M with so := M.s1 p }
  have pLive : ¬ M.pad n p := fun h ↦ by simp [Model.pad, hop] at h
  have hpSrc : M.s1 p < n + p := by
    have hle := hv.s1_le p hp
    have hne := (hn.noF p hp pLive).1
    omega
  have before (h : 0 < p) (live : ¬ M.pad n (p - 1)) : M.s1 p = n + (p - 1) := by
    obtain ⟨i, hlo, hhi, use⟩ := hn.used (p - 1) (by omega) live
    have eq : i = p := by omega
    subst i
    exact use.elim id ((hv.not_eq p hp hop).trans ·)
  have hvalid : Valid n p (fun r ↦ !g r) R Pfx := by
    refine ⟨fun j hj ↦ hv.op_lt j (by omega), fun j hj ↦ hv.not_eq j (by omega),
      fun j hj ↦ hv.s1_le j (by omega), fun j hj ↦ hv.s2_le j (by omega), ?_,
      fun j hj ↦ hv.w_eq j (by omega), ?_⟩
    · change M.s1 p ≤ n + p
      omega
    · intro r hr
      change M.sv n p (M.s1 p) r = !g r
      have hgate := hv.w_eq p hp r hr
      rw [hop] at hgate
      simp [gfun] at hgate
      rw [← sole_not_eq_output hv he only r hr, hgate, Bool.not_not]
  have hnf : NF n p Pfx := by
    refine ⟨fun j hj ↦ hn.pre j (by omega), fun j hj ↦ hn.padOp j (by omega),
      fun j hj ↦ hn.noF j (by omega), fun j hj ↦ hn.noPadRd j (by omega),
      fun j hj ↦ hn.ord j (by omega), fun j hj ↦ hn.notNot j (by omega), ?_, ?_⟩
    · intro j hj hnl
      have jLive : ¬ M.pad n j := hnl
      obtain ⟨i, hlo, hhi, source⟩ := hn.used j (by omega) jLive
      by_cases hi : i < p
      · exact ⟨i, hlo, hi, source⟩
      have eq : i = p := by omega
      subst i
      have prevLive : ¬ M.pad n (p - 1) :=
        fun hh ↦ jLive (prior_pad hn (by omega) (by omega) hh)
      have first := source.elim id ((hv.not_eq p hp hop).trans ·)
      have second := before (by omega) prevLive
      omega
    · intro nzero
      by_cases ispad : M.pad n (p - 1)
      · exact Or.inr ispad
      left
      change M.s1 p = n + p - 1
      have := before nzero ispad
      omega
  have hlex : LexNF n p Pfx := by
    intro j hj
    exact hl j (by omega)
  rw [← hpLast]
  exact ⟨Pfx, hvalid, hnf, hlex, fun j hj ↦ only j (by omega) (by omega)⟩

def encWithoutNot (n s : ℕ) (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  enc2 n s g rows ++ (List.range s).map (fun j ↦ [Q (ix n s 0 j 3)])

theorem complement_sat_without_not {n s p : ℕ} {g : ℕ → Bool} {R : ℕ → Prop}
    {rows : List ℕ} {M : Model} (hrows : ∀ r ∈ rows, r < 2 ^ n)
    (care : ∀ r ∈ rows, R r) (hv : Valid n s g R M)
    (hn : NF n s M) (hl : LexNF n s M) (he : Extremes n g R)
    (hp : p < s) (hop : M.op p = 3) (only : ∀ j < s, j ≠ p → M.op j ≠ 3)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) :
    FormulaSat (encWithoutNot n (s - 1) (fun r ↦ !g r) rows) := by
  obtain ⟨M', hv', hn', hl', noNot⟩ := complement_without_not hv hn hl he hp hop only hmin
  have hcut : Valid n (s - 1) (fun r ↦ !g r) (· ∈ rows) M' :=
    ⟨hv'.op_lt, hv'.not_eq, hv'.s1_le, hv'.s2_le, hv'.so_le,
      fun j hj r hr ↦ hv'.w_eq j hj r (care r hr), fun r hr ↦ hv'.out_eq r (care r hr)⟩
  refine ⟨val n (s - 1) M', ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact enc2_sat hrows hcut hn' hl' c h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have hj' := List.mem_range.mp hj
    have width : 3 < wd n (s - 1) := wd_lt1 (by omega)
    refine cs_of_mem (l := Q (ix n (s - 1) 0 j 3)) (by simp) ?_
    simp [litVal_Q, v_op M' (Nat.le_of_lt hj') width, noNot j hj']

end PEqualNP.Outside.V_meta_77098__k8.OneNot

namespace PEqualNP.Outside.V_meta_77098__k8.Positive20NoNot
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 5 → Bool) : Bool := !((997247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

def rows : List ℕ := [19,31,14,10,20,0,13,24,7,11,6]

def F : List (List ℕ) := PEqualNP.Outside.V_meta_77098__k8.OneNot.encWithoutNot 5 5 (rowFun 5 fn) rows

def c_Kw_0 : List Nat := [
  0x1005004003002001, 0x100a009008007006, 0x100f00e00d00c00b, 0x1014013012011010, 0x1000000000000000, 0x1016000015000000, 0x101a019018017000, 0x101c00000001b000,
  0x100000001f01e01d, 0x1000000000000000, 0x1023022021020000, 0x1026025024000000, 0x1000000000000027, 0x1029000000028000, 0x100000000002a000, 0x100000002c02b000,
  0x103002f02e02d000, 0x1000000000000031, 0x1000000000000000, 0x1034033032000000, 0x1000000037036035, 0x103c03b03a039038, 0x103f03e00003d000, 0x1000043042041040,
  0x1000000000000000, 0x1044000000000000, 0x1000048047046045, 0x104c04b04a000049, 0x100004f00004e04d, 0x1053052051000050, 0x1000000000000054, 0x1000057056000055,
  0x1000059058000000, 0x105a000000000000, 0x105f05e05d05c05b, 0x1000062061000060, 0x1000000000063000, 0x1065064000000000, 0x1068067000000066, 0x106a000000000069,
  0x106f06e06d06c06b, 0x1071000000000070, 0x1076075074073072, 0x1000000000078077, 0x1000000000000000, 0x1079000000000000, 0x107e07d07c07b07a, 0x108000000000007f,
  0x1085084083082081, 0x1086000000000000, 0x108b08a089088087, 0x100000008e08d08c, 0x109109000008f000, 0x1000000000000000, 0x1000000000093092, 0x1095000000000094,
  0x109a099098097096, 0x100000009c00009b, 0x1000000000000000, 0x1000000000000000, 0x100009d000000000, 0x10a10a009f00009e, 0x10000000000000a2, 0x10a70a60a50a40a3,
  0x10000ab0aa0a90a8, 0x10000ad0ac000000, 0x10b20b10b00af0ae, 0x10000000000000b3, 0x1000000000000000, 0x1000000000000000, 0x10b70b60b50b4000, 0x10bb0000ba0b90b8,
  0x10be0bd0000bc000, 0x10c30c20c10c00bf, 0x10000000000c50c4, 0x10c90c80000c70c6, 0x10000000cb0000ca, 0x10cc000000000000, 0x10d00cf0ce0cd000, 0x10000000000000d1,
  0x10000000000d30d2, 0x10000000d50000d4, 0x10000000d70d6000, 0x10dc0db0da0d90d8, 0x10000000000de0dd, 0x1000000000000000, 0x1000000000000000, 0x10df000000000000,
  0x10e10e0000000000, 0x10e40e30000e2000, 0x1000000000000000, 0x10e70e60000e5000, 0x10000eb0ea0e90e8, 0x10000ec000000000, 0x10f00ef0ee0000ed, 0x10000000f30f20f1,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x10000000f4000000, 0x10f90f80f70f60f5, 0x10000000000000fa, 0x10fc0000000fb000, 0x11011000ff0fe0fd,
  0x1000000000000000, 0x1000102000000000, 0x1000000104000103, 0x1000000000000000, 0x1106000105000000, 0x1000000108107000, 0x1000000000000000, 0x110b00010a109000,
  0x100000000010c000, 0x111010f10e10d000, 0x1000000000000000, 0x1000000111000000, 0x1114000113112000, 0x1000000000116115, 0x100011a119118117, 0x1000000000000000,
  0x111d11c11b000000, 0x111f00000000011e, 0x1000000000121120, 0x1000000123122000, 0x1000127126125124, 0x1000000128000000, 0x112a000129000000, 0x100000012d12c12b,
  0x1000000000000000, 0x1000000000000000, 0x100013012f12e000, 0x1134133132131000, 0x1137000000136135, 0x113a139000138000, 0x1000000000000000, 0x1000000000000000,
  0x113f13e13d13c13b, 0x1142141000000140, 0x1000145144143000, 0x1147146000000000, 0x1000000000000148, 0x100014b14a000149, 0x114d14c000000000, 0x114f00014e000000,
  0x1153152151000150, 0x1000000156155154, 0x1000000000000000, 0x1157000000000000, 0x115a159000000158, 0x100000015d15c15b, 0x116000015f00015e, 0x1164000163162161,
  0x1168167166000165, 0x100000016b16a169, 0x1000000000000000, 0x116c000000000000, 0x117117016f16e16d, 0x1000000174173172, 0x1178177000176175, 0x100000017b17a179,
  0x117f17e17d00017c, 0x1000000181180000, 0x1186185184183182, 0x1000000189188187, 0x100000000018a000, 0x118d00018c00018b, 0x100018f00000018e, 0x1193000192191190,
  0x1000000000000000, 0x1000000000000000, 0x1000194000000000, 0x1000196195000000, 0x100019a199198197, 0x119d19c00019b000, 0x11a11a019f19e000, 0x10001a41a30001a2,
  0x11a80001a71a61a5, 0x10000001ab1aa1a9, 0x1000000000000000, 0x1000000000000000, 0x11ae1ad0001ac000, 0x11b31b21b11b01af, 0x11b71b60001b51b4, 0x10001bb1ba1b91b8,
  0x10001bf1be1bd1bc, 0x11c11c0000000000, 0x11c40001c30001c2, 0x11c60000000001c5, 0x11c90001c81c7000, 0x10000001cb1ca000, 0x10000000001cc000, 0x11cf0001ce0001cd,
  0x10000001d0000000, 0x11d20000000001d1, 0x10001d51d41d3000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x10001d6000000000, 0x10001d7000000000,
  0x10000000000001d8, 0x10000000001d9000, 0x11dd1dc1db1da000, 0x10001df0000001de, 0x10000001e10001e0, 0x11e51e41e31e2000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x10000001e6000000, 0x11e81e7000000000, 0x10000001eb1ea1e9, 0x10000000001ec000, 0x11ee1ed000000000, 0x10000000001f01ef, 0x1000000000000000,
  0x11f20001f1000000, 0x10000000000001f3, 0x11f50001f4000000, 0x11f81f70001f6000, 0x1000000000000000, 0x1000000000000000, 0x10001fa0001f9000, 0x11ff1fe1fd1fc1fb,
  0x1000000000200000, 0x1000000000000000, 0x1202201000000000, 0x1000204000203000, 0x1205000000000000, 0x1000209208207206, 0x120c00020b20a000, 0x100000020f20e20d,
  0x1000000000000000, 0x1210000000000000, 0x1215214213212211, 0x1218217000000216, 0x100021c21b21a219, 0x100021e21d000000, 0x100000021f000000, 0x1222000221220000,
  0x1000000225224223, 0x1228227226000000, 0x1000000000000000, 0x122c22b22a229000, 0x100000000000022d, 0x1000000000000000, 0x100022f22e000000, 0x1000233232231230,
  0x1235234000000000, 0x1000000238237236, 0x100023b00023a239, 0x100000000023d23c, 0x1000000000000000, 0x123f23e000000000, 0x1000000242241240, 0x1245244243000000,
  0x1000000247246000, 0x1000000249248000, 0x100000000024a000, 0x100000000024c24b, 0x100000000000024d, 0x100025125024f24e, 0x1253252000000000, 0x1258257256255254,
  0x1000000000000000, 0x1000000000000000, 0x100025b25a259000, 0x100000000025d25c, 0x126126025f25e000, 0x1263000000000262, 0x1268267266265264, 0x1000000000000000,
  0x1000000000000000, 0x126b26a269000000, 0x100000026e26d26c, 0x100027127026f000, 0x1000000000273272, 0x1278277276275274, 0x127a000000000279, 0x127d27c00000027b,
  0x1000000000000000, 0x100000028027f27e, 0x1281000000000000, 0x1000285284283282, 0x1000000000000000, 0x1000000000000000, 0x1000000000287286, 0x1000000000000288,
  0x128c28b28a289000, 0x128e28d000000000, 0x100029229129028f, 0x1000000000000000, 0x1000000000000000, 0x1294293000000000, 0x1000000000296295, 0x129b29a299298297,
  0x129d00000000029c, 0x12a000029f00029e, 0x12a22a1000000000, 0x10002a62a52a42a3, 0x12a7000000000000, 0x10000000002a92a8, 0x12ab2aa000000000, 0x10000002ad0002ac,
  0x1000000000000000, 0x12ae000000000000, 0x12b00000000002af, 0x1000000000000000, 0x10000002b32b22b1, 0x10002b52b4000000, 0x10000002b6000000, 0x1000000000000000,
  0x1000000000000000, 0x12b92b82b7000000, 0x12ba000000000000, 0x12bc0000000002bb, 0x12be2bd000000000, 0x10002bf000000000, 0x10002c12c0000000, 0x10000002c2000000,
  0x12c42c3000000000, 0x10000000000002c5, 0x12ca2c92c82c72c6, 0x10002ce2cd2cc2cb, 0x12cf000000000000, 0x1000000000000000, 0x12d10000002d0000, 0x12d2000000000000,
  0x1000000000000000, 0x10000002d3000000, 0x1000000000000000, 0x10000000000002d4, 0x10000000002d5000, 0x12d6000000000000, 0x1000000000000000, 0x10000002d7000000,
  0x1000000000000000, 0x10000000000002d8, 0x12da2d9000000000, 0x12de2dd0002dc2db, 0x12e10000002e02df, 0x10002e52e42e32e2, 0x10002e92e82e72e6, 0x12ed2ec2eb2ea000,
  0x12f02ef2ee000000, 0x10002f42f32f22f1, 0x12f80002f72f62f5, 0x10002fc2fb2fa2f9, 0x13013002ff2fe2fd, 0x1306305304303302, 0x130b30a309308307, 0x131030f30e30d30c,
  0x1000314313312311, 0x1000000000000000, 0x1319318317316315, 0x131e31d31c31b31a, 0x132332232132031f, 0x1328327326325324, 0x1000000000000329, 0x132b32a000000000,
  0x133032f32e32d32c, 0x1335334333332331, 0x133a339338337336, 0x133f33e33d33c33b, 0x1344343342341340, 0x1000000000000345, 0x1000000000000000, 0x1000347000346000,
  0x134c34b34a349348, 0x135135034f34e34d, 0x1356355354353352, 0x135b35a359358357, 0x136035f35e35d35c, 0x1365364363362361, 0x1000000000000000, 0x1366000000000000,
  0x1000000368000367, 0x136a000000000369, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x100000000000036b, 0x100036d36c000000, 0x100000000000036e,
  0x100037237137036f, 0x1000000000000000, 0x1373000000000000, 0x1000000376375374, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1378000377000000, 0x1000379000000000,
  0x100037a000000000, 0x1000000000000000, 0x1000000000000000, 0x100000000000037b, 0x1000000000000000, 0x1000000000000000, 0x137d00037c000000, 0x1000000000000000,
  0x137f37e000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000380000000, 0x1000000000000000, 0x1000000000000000, 0x1383382381000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000384000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000385000000, 0x1000000000000000, 0x1000000387386000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1389388000000000, 0x100000000000038a,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x138e38d38c38b000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x100000000038f000, 0x1000000000000000, 0x1392000391390000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000393,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000395394, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1397000000396000, 0x1000000000000398,
  0x1000000000000000, 0x100039b39a399000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x139c000000000000, 0x100000000000039d,
  0x100000039f39e000, 0x1000000000000000, 0x13a13a0000000000, 0x10000000003a33a2, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x10003a4000000000, 0x13a5000000000000, 0x10000000000003a6, 0x1000000000000000, 0x13aa3a93a83a7000, 0x10000000000003ab, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x13ac000000000000, 0x10000000000003ad, 0x1000000000000000, 0x13af0000000003ae, 0x10000000000003b0,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000, 0x1000000000000000,
  0x1000000000000000, 0x1000000000000000, 0x13b23b1000000000, 84644938675]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

def sharedLiveWords_0 : List Nat := [
  0x1218216214212006, 0x126a00700021c21a, 0x127427227026e26c, 0x12c42c2008000276, 0x12ce2cc2ca2c82c6, 0x142442200b0002d0,
  0x100042c42a428426, 0x148047e47c47a00c, 0x100d000486484482, 0x14da4d84d64d44d2, 0x10100004e04de4dc, 0x1215011000868213,
  0x1869217012000868, 0x1000869219013000, 0x101600085f213015, 0x121501a00085e217, 0x186b21301c000856, 0x100086b21501d000,
  0x101f00086a21701e, 0x121302000086b219, 0x185d21502100085c, 0x100085c217022000, 0x102400085c219023, 0x1215025000873213,
  0x1873217026000873, 0x1000872219027000, 0x102a000851219028, 0x121502b000859217, 0x18c026b02d00084e, 0x10008c026d02e000,
  0x10300008c126f02f, 0x12730310008c1271, 0x18b726b0320008c0, 0x10008b626f034000, 0x10380008b7273036, 0x126d0390008af26b,
  0x18af26f03a0008ae, 0x10008ae27103b000, 0x103e0008af27303c, 0x126d03f0008c326b, 0x18c226f0400008c3, 0x10008c3271041000,
  0x10440008c2273042, 0x126d0450008b426b, 0x18b426f0460008b5, 0x10008b4271047000, 0x104a0008b5273048, 0x126d04b0008cb26b,
  0x18cb26f04c0008cb, 0x10008ca27104d000, 0x10500008ca27304e, 0x126f0510008a826b, 0x18a92710520008a8, 0x10008a9273053000,
  0x10560008b126f055, 0x126d0580008b1273, 0x18a626f0590008a6, 0x10009182c305a000, 0x105c0009182c505b, 0x12c905d0009192c7,
  0x19182cb05e000919, 0x16589192cd05f000, 0x16599182cd060000, 0x100090f2c3065000, 0x106700090e2c5066, 0x12cd06800090f2cb,
  0x12cd06900064e90f, 0x12c306a00064f90e, 0x19062c506b000907, 0x10009072c706c000, 0x106e0009062c906d, 0x12cd06f0009072cb,
  0x12cd070000646907, 0x12c3071000647906, 0x191b2c507200091b, 0x100091a2c7073000, 0x107500091b2c9074, 0x12cd07600091a2cb,
  0x12cd07700065a91b, 0x12c307900065b91a, 0x190d2c507a00090c, 0x100090c2c707b000, 0x107d00090c2c907c, 0x12cd07e00090d2cb,
  0x12cd07f00064c90d, 0x12c308000064d90c, 0x19232c5081000923, 0x10009232c7082000, 0x10840009222c9083, 0x12cd0850009222cb,
  0x12c3086000662923, 0x19002c7088000900, 0x10009012c9089000, 0x108b0009012cb08a, 0x108c0006409012cd, 0x108f0006419002cd,
  0x12cb0900009092c7, 0x19092cd091000909, 0x18fe2c5092000648, 0x10008fe2c7093000, 0x100063f8fe2cd094, 0x109600097031b095,
  0x132109800097031d, 0x1970323099000971, 0x165897132509a000, 0x165997032509b000, 0x16b197032709c000, 0x100096731b09d000,
  0x10a000096732309f, 0x10a200064e967325, 0x10a30006a6967327, 0x131d0a400095f31b, 0x195f31f0a500095e, 0x100095e3210a6000,
  0x10a800095f3230a7, 0x10a900064695f325, 0x10aa00064795e325, 0x10ab00069e95f327, 0x10ac00069f95e327, 0x131d0ad00097331b,
  0x19733210ae000973, 0x10009723230af000, 0x100065a9733250b0, 0x100065b9723250b1, 0x10006b29733270b2, 0x10006b39723270b3,
  0x10b500096431b0b4, 0x131f0b600096531d, 0x19643210b7000964, 0x10009653230b8000, 0x100064c9653250b9, 0x100064d9643250ba,
  0x10006a59643270bb, 0x10be00097b31b0bd, 0x131f0bf00097b31d, 0x197a3210c000097b, 0x100097a3230c1000, 0x100066297b3250c2,
  0x100066397a3250c3, 0x10006ba97b3270c4, 0x10006bb97a3270c5, 0x10c700095831b0c6, 0x13210c800095831d, 0x19593230c9000959,
  0x16409593250ca000, 0x16989593270cb000, 0x100096131f0cc000, 0x10ce0009613230cd, 0x10cf000648961325, 0x10d0000649960325,
  0x10d10006a0961327, 0x10d20006a1960327, 0x131f0d300095631d, 0x19563250d4000956, 0x19563270d500063f, 0x19c937d0d9000697,
  0x19c837d0da000658, 0x19c937f0db000659, 0x19c837f0dc0006b0, 0x19c93810dd0006b1, 0x19c83810de000708, 0x19bf37d0e1000709,
  0x19bf37f0e200064e, 0x19bf3810e30006a6, 0x19b737d0e60006fe, 0x19b637d0e7000646, 0x19b737f0e8000647, 0x19b637f0e900069e,
  0x19b73810ea00069f, 0x19b63810eb0006f6, 0x19cb37d0ee0006f7, 0x19ca37d0ef00065a, 0x19cb37f0f000065b, 0x19ca37f0f10006b2,
  0x19cb3810f20006b3, 0x19ca3810f300070a, 0x19bd37d0f500070b, 0x19bc37d0f600064c, 0x19bd37f0f700064d, 0x19bc37f0f80006a4,
  0x19bd3810f90006a5, 0x19bc3810fa0006fc, 0x19d337d0fc0006fd, 0x19d237d0fd000662, 0x19d337f0fe000663, 0x19d237f0ff0006ba,
  0x19d33811000006bb, 0x19d2381101000712, 0x19b137d102000713, 0x19b137f103000640, 0x19b1381104000698, 0x19b937d1050006f0,
  0x19b937f106000648, 0x19b93811070006a0, 0x19b83811080006f8, 0x19af37d1090006f9, 0x19ae37d10a00063e, 0x19ae37f10b00063f,
  0x19ae38110c000697, 0x1a7842510d0006ef, 0x1000a7942710e000, 0x1110000a7942910f, 0x142b112000a7842b, 0x1a66425114000a6f,
  0x1000a66429116000, 0x1119000a7b425117, 0x142511b000a7b429, 0x1a6c42711c000a6d, 0x1000a6c42911d000, 0x1120000a6d42b11e,
  0x142b121000a82429, 0x1a61429122000a82, 0x1000a6142b123000, 0x1125000a68425124, 0x1429126000a69427, 0x1a6942b127000a68,
  0x1000a5e427128000, 0x112a000ad047d129, 0x148312b000ad1481, 0x1ad148512c000ad0, 0x1ad048512d000658, 0x1ac748312e000659,
  0x164eac748512f000, 0x164fac6485130000, 0x1000abe47d131000, 0x1133000abf47f132, 0x1483134000abe481, 0x1abf485135000abf,
  0x1abe485136000646, 0x1ad347d137000647, 0x1000ad3481138000, 0x100065aad3485139, 0x100065bad248513a, 0x113d000ac447f13c,
  0x148313e000ac4481, 0x1ac548513f000ac5, 0x1ac448514000064c, 0x1adb47d14100064d, 0x1000adb47f142000, 0x1144000ada483143,
  0x1145000662adb485, 0x1146000663ada485, 0x1483147000ab9481, 0x1ab9485148000ab9, 0x1ac147f149000640, 0x1000ac148314a000,
  0x1000648ac148514b, 0x114e000ab748114d, 0x114f00063fab6485, 0x14d5150000b284d3, 0x1b284db152000b28, 0x1658b294dd153000,
  0x1659b284dd154000, 0x16b0b294df155000, 0x16b1b284df156000, 0x1000b1f4db159000, 0x100064eb1f4dd15a, 0x100064fb1e4dd15b,
  0x10006a6b1f4df15c, 0x10006a7b1e4df15d, 0x115f000b164d515e, 0x14dd160000b164d9, 0x14dd161000646b17, 0x14df162000647b16,
  0x14df16300069eb17, 0x14d316400069fb16, 0x1b2b4d5165000b2b, 0x1000b2b4d9166000, 0x1168000b2a4db167, 0x116900065ab2b4dd,
  0x116a00065bb2a4dd, 0x116b0006b2b2b4df, 0x116d0006b3b2a4df, 0x14d916f000b1d4d5, 0x1b1d4db170000b1c, 0x164cb1d4dd171000,
  0x164db1c4dd172000, 0x16a5b1c4df174000, 0x1000b334d5175000, 0x1177000b334d7176, 0x14dd178000b324db, 0x14dd179000662b33,
  0x14df17a000663b32, 0x14df17b0006bab33, 0x14d917d0006bbb32, 0x1b114db17e000b11, 0x1640b114dd17f000, 0x1698b114df180000,
  0x1699b104df181000, 0x1000b184d5182000, 0x1184000b194d7183, 0x14db185000b184d9, 0x1b194dd186000b19, 0x1b184dd187000648,
  0x1b194df188000649, 0x1b184df1890006a0, 0x1b0e4d718a0006a1, 0x163fb0e4dd18b000, 0x1697b0e4df18c000, 0x1000b8052b18d000,
  0x118f000b8052d18e, 0x1535190000b80533, 0x1537191000659b80, 0x15371920006b0b81, 0x15391930006b1b80, 0x1533195000709b80,
  0x1b77537197000b77, 0x1b775391990006a6, 0x1b6e53119c0006fe, 0x1000b6f53319d000, 0x1000647b6e53519e, 0x100069eb6f53719f,
  0x100069fb6e5371a0, 0x10006f6b6f5391a1, 0x10006f7b6e5391a2, 0x11a4000b8352b1a3, 0x15311a5000b8352d, 0x1b825331a6000b83,
  0x165ab835351a7000, 0x16b2b835371a8000, 0x16b3b825371a9000, 0x170ab835391aa000, 0x170bb825391ab000, 0x1000b7452b1ac000,
  0x11ae000b7452f1ad, 0x15331af000b74531, 0x1b745351b1000b75, 0x1b755371b200064d, 0x1b745371b30006a4, 0x1b755391b40006a5,
  0x1b745391b50006fc, 0x1b8b52b1b60006fd, 0x1000b8b52d1b7000, 0x11b9000b8b52f1b8, 0x15331ba000b8a531, 0x1b8b5351bb000b8a,
  0x1b8b5371bc000662, 0x1b8a5371bd0006ba, 0x1b8b5391be0006bb, 0x1b695311c0000712, 0x1000b695331c1000, 0x1000698b695371c3,
  0x10006f0b695391c4, 0x10006f1b685391c5, 0x11c7000b7152f1c6, 0x15351c8000b71533, 0x15371c9000648b71, 0x15391ca0006a0b71,
  0x15391cb0006f8b71, 0x152f1cc0006f9b70, 0x1b665371ce000b66, 0x1b665391cf000697, 0x1bd858f1d20006ef, 0x1bd85911d30006b1,
  0x1bcf5911d7000709, 0x1bc658f1da0006fe, 0x1bc75911db00069f, 0x1bc65911dc0006f6, 0x1bdb58d1e10006f7, 0x1bdb5911e200065a,
  0x1bda5911e300070a, 0x1bcc58f1e700070b, 0x1bcd5911e80006a5, 0x1bcc5911e90006fc, 0x1be35911ed0006fd, 0x1be25911ee000712,
  0x1bc15911f1000713, 0x1bc958d1f40006f0, 0x1bc958f1f5000648, 0x1bc95911f60006a0, 0x1bbe5911f90006f8, 0x16590031fb0006ef,
  0x16590031fc000868, 0x16580051fe000a78, 0x16580051ff000869, 0x1658007200000a79, 0x185e64f003201000, 0x1a6e64f003202000,
  0x185f64e005203000, 0x1857646005206000, 0x1a67646005207000, 0x1000646007209000, 0x100086a65b00320a, 0x1000a7a65b00320b,
  0x100086b65a00520c, 0x1000a7b65a00520d, 0x1a7a86a65b00520e, 0x100065a00720f000, 0x100085c64d003210, 0x1000a6c64d003211,
  0x1a6d85d64c003212, 0x185d64c005213000, 0x1a6d64c005214000, 0x100064c007216000, 0x1000872663003217, 0x1a83873662003219,
  0x187366200521a000, 0x1a8366200521b000, 0x185064100321d000, 0x1a6064100321e000, 0x1858649003220000, 0x1a68649003221000,
  0x1a69648005223000, 0x1000648007225000, 0x1a5f84f63e003226, 0x184f63e005227000, 0x1a5f63e005228000, 0x18c16b005b229000,
  0x16b005d22a000ad1, 0x16b005d22b0008c1, 0x16b105d22c000ad1, 0x105b22e000ad08c0, 0x105b22f0008b66a7, 0x105d230000ac66a7,
  0x105d2310008b76a6, 0x105d232000ac76a6, 0x1234000ac68b66a7, 0x1000abf8af69e05b, 0x10008af69e05d235, 0x1000abf69e05d236,
  0x1abe8ae69f05d237, 0x100069e05f238000, 0x10008c26b305b239, 0x1000ad26b305b23a, 0x10008c36b205d23b, 0x1ad28c26b305d23c,
  0x18b46a505b23e000, 0x1ac46a505b23f000, 0x18b56a405b240000, 0x16a405d241000ac5, 0x16a405d2420008b5, 0x16bb05b243000ac5,
  0x16bb05b2440008ca, 0x16ba05b245000ada, 0x105d246000adb8cb, 0x105d247000adb6ba, 0x1248000ada8ca6bb, 0x12490008a869905b,
  0x124a000ab869905b, 0x1000ab88a869905d, 0x10008b06a105b24b, 0x1000ac06a105b24c, 0x1ac08b06a105d24d, 0x1ab669705b24e000,
  0x18a769605b24f000, 0x169605d250000ab7, 0x169605d2510008a7, 0x17090b3252000ab7, 0x17090b3253000918, 0x17080b3254000b28,
  0x10b5255000b29919, 0x10b5256000919708, 0x10b3259000b29708, 0x10b325a00090e6ff, 0x10b325b000b1e6ff, 0x125c000b1f90f6fe,
  0x125d000b1f6fe0b5, 0x1000b1e90e6ff0b5, 0x1000b166f70b325e, 0x1b179076f60b325f, 0x19076f60b5260000, 0x1b176f60b5261000,
  0x19066f70b5262000, 0x170b0b3263000b16, 0x170b0b326400091a, 0x170a0b3265000b2a, 0x10b5266000b2b91b, 0x10b526700091b70a,
  0x10b5268000b2b70a, 0x1269000b2a91a70b, 0x126a00090c6fd0b3, 0x126b000b1c6fd0b3, 0x1000b1d90d6fc0b3, 0x100090d6fc0b526c,
  0x1000b1d6fc0b526d, 0x10009227130b326f, 0x1000b327130b3270, 0x1b339237120b3271, 0x1b337120b5272000, 0x19227130b5273000,
  0x16f10b3274000b32, 0x16f10b3275000900, 0x16f00b3276000b10, 0x10b5277000b11901, 0x10b52780009016f0, 0x10b5279000b116f0,
  0x127a000b109006f1, 0x127b0009086f90b3, 0x127c000b186f90b3, 0x127d000b196f80b5, 0x1000b189086f90b5, 0x1b0f8ff6ee0b327e,
  0x18ff6ee0b527f000, 0x1b0f6ee0b5280000, 0x197176010b281000, 0x176010d282000b81, 0x176010d283000971, 0x176110d284000b81,
  0x110b286000b80970, 0x110b287000966757, 0x110d288000b76757, 0x1289000b76966757, 0x1000b6f95f74e10b, 0x100095f74e10d28a,
  0x1000b6f74e10d28b, 0x1b6e95e74f10d28c, 0x197276310b28d000, 0x1b8276310b28e000, 0x197376210b28f000, 0x176210d290000b83,
  0x176210d291000973, 0x176310d292000b83]

def sharedLiveWords_1 : List Nat := [
  0x110b293000b82972, 0x1294000b75965754, 0x129500096575410d, 0x1296000b7575410d, 0x1000b7496475510d, 0x100097a76b10b297,
  0x1000b8a76b10b298, 0x1b8b97b76a10b299, 0x197b76a10d29a000, 0x1b8b76a10d29b000, 0x197a76b10d29c000, 0x174910b29d000b8a,
  0x174910b29e000958, 0x174810d29f000b68, 0x174910d2a0000959, 0x110b2a1000b68958, 0x110b2a2000960751, 0x110b2a3000b70751,
  0x12a4000b71961750, 0x12a500096175010d, 0x12a6000b7175010d, 0x1000b7096075110d, 0x1b6795774610b2a7, 0x195774610d2a8000,
  0x1b6774610d2a9000, 0x1000006e732db000, 0x12de000007e722dd, 0x1e722df00021de72, 0x105eecb2e000042d, 0x100005feca2e1000,
  0x12e3000277eca2e2, 0x1f222e6000487eca, 0x12d1f222e70000b7, 0x10004e1f222e8000, 0x12f2000e72ecb2f1, 0x1e732f5000ecaf23,
  0x12cde732f6000485, 0x10004dde732f7000, 0x12f90004dfecb2f8, 0x1e732fa000325e73, 0x1327ecb2fb000535, 0x1000537ecb2fc000,
  0x12fe000539f232fd, 0x1ecb30000037de73, 0x1381f2330200037f, 0x1e7242521730a000, 0x1e7242721930e000, 0x1eca47f27131d000,
  0x1eca47d273320000, 0x1eca47f273321000, 0x1eca481273322000, 0x1f224d52c732e000, 0x1f224d32c9330000, 0x1f224d52c9331000,
  0x1f224d72c9332000, 0x1f224d92cb337000, 0x13242cc274373000, 0x158c5344dc48437c, 0x13262ce374000e72, 0x1eca58e5364de37e,
  0x1e7226b21537b000, 0x121537c000484274, 0x1274e7247f42b26d, 0x126d21537d000484, 0x1274e7200548342b, 0x126b21737e000484,
  0x137f000484274e72, 0x1484274e7226d217, 0x142926f217380000, 0x1484274e72005481, 0x1e7226b219381000, 0x1219382000484274,
  0x1000484274e7226d, 0x1274e7226f219383, 0x12c526d385000484, 0x12ceeca0b34dd485, 0x12c326f3860004de, 0x13870004de2ceeca,
  0x14de2ceeca2c526f, 0x1eca2c5271389000, 0x127138a0004de2ce, 0x10004de2ceeca2c7, 0x12ceeca2c527338c, 0x12c727338d0004de,
  0x138e0004de2ceeca, 0x14de2ceeca2c9273, 0x14852cb27338f000, 0x14de2ceeca0b34dd, 0x1000eca47b3d6000, 0x16b26ba2cc4df3d8,
  0x1f226ff70b7136a6, 0x14de0b52c33d9000, 0x1f226ff70b7134dc, 0x14de0b52c73da000, 0x1000f227096f94dc, 0x1000f224de2cd3e2,
  0x1000f222cc4d33e3, 0x13814de4dc4d53e5, 0x14de4dc2c33e6000, 0x16b305b3e7000381, 0x12762702722746bb, 0x14dc6ff0b33e8000,
  0x13e90004de2c7381, 0x10b53ea000e72423, 0x13ef0002c7381b32, 0x1eca6966b069e05d, 0x148248426d3f0000, 0x1000eca69669e05b,
  0x121621821a86b3f1, 0x121c0053f200021c, 0x137d3f300065864c, 0x19c89bc9d39cb9bf, 0x10b66ff2c33f5000, 0x16f62c93f6000708,
  0x12c33f70000b670b, 0x13f80007080b670b, 0x10006fc0b670b2c9, 0x1e726416490033f9, 0x14282173fa00064f, 0x1000e72649005424,
  0x13fc000e7221b3fb, 0x165a6409cb9b137f, 0x10b53fe000eca165, 0x16fc6f12c22c8698, 0x13ff000f22640708, 0x17086fc6f170b698,
  0x1400000f2265a640, 0x12c62ce0b3712381, 0x12c82ca2ccb1db0f, 0x14de2734010002d0, 0x12ca2ce2cc2c62c8, 0x19cb37d402000eca,
  0x14030000061659d3, 0x12cc2c62c84de271, 0x1405000eca2ca2ce, 0x13269ca9bf31e37d, 0x140600016510b973, 0x1ac18b15342cc648,
  0x137c58c324e72b19, 0x105b00364f408000, 0x132691b96637c37f, 0x110bb8331a31c320, 0x13234090004df165, 0x100016510b37f64e,
  0x1b6864d69837f40a, 0x165863e40b0006b2, 0x1327410000e72005, 0x164d05b6f016337d, 0x170a4120006b2539, 0x153916538110d972,
  0x12ce26a2c7414000, 0x13272702720b34de, 0x153905b16538110d, 0x137e6f0416000eca, 0x10006b253964d05b, 0x13810b54de165417,
  0x12c62ce918418000, 0x10002d02cc2c82c2, 0x1e7265b663003419, 0x170976032741a000, 0x131f41b0006b2763, 0x14de6fc2ce53810d,
  0x12c241f0003810b5, 0x1f222ce2ca2c62c8, 0x10b55384dc4de6fd, 0x14def222c3420000, 0x14210000b55384dc, 0x1000f224de4dc2cb,
  0x19c89194de4dc424, 0x10b5380163f22591, 0x1214424646425000, 0x1000e72649005212, 0x1000e72a78219426, 0x127026e2748c0427,
  0x10b3428000276272, 0x10002c59b7380b17, 0x166364900564642a, 0x127342b000e7264f, 0x12ceeca2ca2cc4de, 0x148048426f42c000,
  0x1000eca6a105d47c, 0x164769e21505d42d, 0x126b42f000e726a1, 0x16bb05d47c480484, 0x143000048647a6a7, 0x14310009b753810b,
  0x110deca2735376b1, 0x1000163f223810b5, 0x195eeca273537432, 0x1163f223810b510d, 0x152e532325433000, 0x100053852c530536,
  0x105e273bd937f434, 0x19c837dbcd435000, 0x16ff7084df436000, 0x1f226476fc6f66a6, 0x16ff7082cb437000, 0x16ff7084380000b6,
  0x16476fc6f62736a6, 0x12748cb439000eca, 0x100027626e270272, 0x14de9226ba9d343a, 0x143b0000b637c165, 0x1e7265a2742196b3,
  0x143c00005b2768ca, 0x153852c52e536325, 0x153566300343d000, 0x13810b310b536326, 0x105beca8ca16558e, 0x1e72a7a21943e000,
  0x1b81b7516543f000, 0x1708440000324326, 0x12ce0b570b2c62c8, 0x19c9441000f222cc, 0x12c62c8443000323, 0x17132c22ca2ce2cc,
  0x1445000f2270870b, 0x1000e7242a426219, 0x153053852c327446, 0x110b44700052a52e, 0x17497516f79b774e, 0x144800032575776b,
  0x1000e7264c646005, 0x169e2726a405d449, 0x127026e44c000eca, 0x10b553769e05b274, 0x195ee7238110d163, 0x1e72a66a7a44e000,
  0x19bcbd937f44f000, 0x1450000eca16364d, 0x17137082c864e0b3, 0x1451000f226ff70b, 0x16f97082c86460b3, 0x1e720056ff70b713,
  0x17086fc646452000, 0x10056ff70b7136f9, 0x1f222cf453000e72, 0x191870b6fc454000, 0x1000f222cc2c20b5, 0x127027426c8b4455,
  0x1ac4456000276272, 0x1457000eca484ad0, 0x10006596a5380165, 0x164f64d428424459, 0x1e72663649005218, 0x100521842545a000,
  0x16ba45b000e7265b, 0x10b64df9229d337c, 0x131c32696445c000, 0x196545d00064d322, 0x145e0007546fd9b7, 0x145f00076376031d,
  0x110b165381539712, 0x12c22c80b5460000, 0x164d7086fc2d02ce, 0x1b2bb112c7461000, 0x1b6e64d5343810b3, 0x152a52c52e530165,
  0x169e05d46200010b, 0x146300064deca6a4, 0x1eca6b36bb69905b, 0x17086f605d464000, 0x164d2cd4df6a4005, 0x1538b8b4690000b3,
  0x100010bf224df2cd, 0x10b34df2cd53846b, 0x153946c00010b381, 0x164d3816a410b2cd, 0x116570a46d0000b3, 0x147000053910b381,
  0x153910b3812cc0b3, 0x12cc9236fd473000, 0x100053910b381163, 0x105d8b447e6b0474, 0x1ad3ad0475000eca, 0x147600064cac4adb,
  0x1e72adbad3003485, 0x1218216873477000, 0x17082cd478000e72, 0x1000f2265a6b170b, 0x15396b1381165479, 0x147a00010bf2265a,
  0x1539971381163709, 0x1eca27547c00010b, 0x166364900347d000, 0x165a4dd47e000e72, 0x12cc0b57087136f9, 0x19bd47f000f2270b,
  0x1b7532710b37f163, 0x110b37f165482000, 0x16b069e483000327, 0x1000eca6bb6a105d, 0x16ee64d2cc0b5484, 0x1000f222c86a56fc,
  0x16a56fc6ee64d486, 0x1f226ff70b7132c8, 0x16a56fc2cd487000, 0x19bd488000f2264d, 0x147d489000b76965, 0x1000e7205b272484,
  0x100000600400248a, 0x100005e05a05c48b, 0x10000b60b20b448c, 0x148e00010a10c48d, 0x132448f000164162, 0x132631e32031a31c,
  0x137c380490000322, 0x153652c49100037e, 0x153253853052e52a, 0x1760bd9492000534, 0x1000761bd8493000, 0x1495000bcf756494,
  0x174f49600074ebc7, 0x1bdb762497000bc6, 0x1000bda763498000, 0x149a000754bcd499, 0x176a49b000755bcc, 0x1be276b49c000be3,
  0x1000bc174849d000, 0x149f000bc074949e, 0x17514a0000bc9750, 0x1bbe7474a1000bc8, 0x19c9163bd94a2000, 0x10009c91654a3000,
  0x14a5000bd91654a4, 0x1bce4a60001639be, 0x19bebce4a7000163, 0x19b7bc74a8000165, 0x19b71654a9000163, 0x1000bc71654aa000,
  0x14ac0001639ca4ab, 0x1bda4ad000163bda, 0x1bcd4ae0001659ca, 0x11654af0009bd163, 0x1bcd1654b00009bd, 0x10001639d24b1000,
  0x14b3000163be24b2, 0x14b4000165be29d2, 0x1bc04b50001639b0, 0x19b0bc04b6000163, 0x11639b84b7000165, 0x1000163bc84b8000,
  0x10001659b8bc84b9, 0x10001639afbbf4ba, 0x14bc0009af1654bb, 0x12154bd000bbf165, 0x12174be000e72425, 0x147f4c0000e72427,
  0x12714c1000eca26f, 0x12734c2000eca481, 0x14d54c3000eca483, 0x14d74c4000f222c5, 0x12c94c5000f222c7, 0x12cd4c6000f224d9,
  0x131d4c7000f224dd, 0x152d31f4c800052d, 0x100052b3214c9000, 0x14cb00052d3214ca, 0x13214cc00052f321, 0x152b3234cd000531,
  0x100052d3234ce000, 0x14d000052f3234cf, 0x13234d1000531323, 0x152d3254d2000533, 0x100052f3254d3000, 0x14d50005313254d4,
  0x13274d6000533325, 0x152d3274d700052b, 0x100052f3274d8000, 0x14da0005313274d9, 0x137f4dc000535327, 0x158d3814dd00058d,
  0x100058f3814de000, 0x1380f225385904df, 0x1f222c531b4e0000, 0x12c731b4e1000538, 0x131d4e2000538f22, 0x14e3000538f222c7,
  0x1f224df31f52f2c7, 0x131f2c74e4000538, 0x1000538f225354df, 0x15374df31f2c74e5, 0x14e6000538f220b5, 0x1000538f222c931b,
  0x1538f222c931d4e7, 0x1f222c931f4e8000, 0x12c94dd4e9000538, 0x1538f220b5535321, 0x13212c94dd4ea000, 0x1000538f2210b535,
  0x15354df3212c94eb, 0x12c94ec000538f22, 0x1f220b55374df321, 0x12cb31b4ed000538, 0x131d4ee000538f22, 0x14ef000538f222cb,
  0x1000538f2231f2cb, 0x1321f225382cb4f0, 0x15383234dd4f1000, 0x10002cbf2253510b, 0x15385373232cb4f3, 0x14f40000b5f224df,
  0x10002cdf2253831b, 0x12cdf2253831d4f5, 0x1f2253831f4f6000, 0x13215384f70002cd, 0x13234f80002cdf22, 0x14f90002cdf22538,
  0x14df2cd325538537, 0x15374fa0000b5f22, 0x1f224df2cd538325, 0x175764e4fc00010b, 0x1000746326b76754, 0x196431a31c3244fd,
  0x12c94fe000322326, 0x1f224de4da4dc4d4, 0x12c24d90b34ff000, 0x12ce2cc3812c82ca, 0x16a45375000002d0, 0x10b56fd1639b7270,
  0x1000381ecae72272, 0x131e32032610b501, 0x15050006f79b731a, 0x12703819b74df2c6, 0x16fdeca32610d272, 0x132074e536506000,
  0x1751b7453831a31e, 0x100032610d757749, 0x1eca323538535508, 0x1b755090006fd10d, 0x10006fd10d537323, 0x1b2821c64c4dd50f,
  0x1213510000b33b19, 0x1e7264c658003a69, 0x127627405d511000, 0x15130006a4272696, 0x195e53897397b325, 0x100010d3810b5163,
  0x10b595e323538515, 0x105d51600010d381, 0x1519000eca6b06a4, 0x11636ba3809008b4, 0x147eac50b564d4df, 0x16a551a00005beca,
  0x14df1637549b7539, 0x147f51b0000b564d, 0x164f66365b649005, 0x164deca6478b4e72, 0x190153910d51c000, 0x10b5f2264775474e,
  0x138064727351f000, 0x105b0b564d4df163, 0x164d6a4380520000, 0x14df16305b37e8b6, 0x16a65220000b5647, 0x15397544df1639b7,
  0x15230000b5647900, 0x10001639bc9ae37d, 0x132631a322324524, 0x16a710d31c320380, 0x1a69215525000163, 0x1526000e72646003,
  0x148248426a26c696, 0x1000eca27205d47c, 0x16f66fc2c80b5527, 0x1000f2264e69f6ff, 0x1163b839c837f528, 0x1000eca66264e325,
  0x12cc2c62c891852a, 0x137d16352b000f22, 0x164c64952c000003, 0x152d000e72658646, 0x1e7265864664ca69, 0x12c22c62c852e000,
  0x1f222cc7137082ca, 0x16fc7132c752f000, 0x12c62c85300000b6, 0x1f224de708662713, 0x1326324748531000, 0x132216553200010d,
  0x153600010d326324, 0x170b2c62c86480b3, 0x10b5537000f226f9, 0x16f12c62c86f6640, 0x1539000f226a56fc, 0x12c62c82cc2ca91b,
  0x12cc2ca53a000f22, 0x1f226fc70b2c66f6, 0x16f66412cb53b000, 0x16ff69f6fc6f92c8, 0x10b353f000f226a5, 0x1f226f970b2ca2cc,
  0x137f05b163541000, 0x18cb8a9542000eca, 0x12cc0b5543000eca, 0x1000f227086fc70b, 0x16f62c62cc0b5548, 0x1b1954a000f22708,
  0x14de4d8b1c21c658, 0x154e0004e04d2b33, 0x148227027264d6b3, 0x1000eca05b6a4480, 0x127264d63f48554f, 0x1eca05b6a4696270,
  0x127226c8a8552000, 0x137f554000eca270, 0x12726a155c000327, 0x105be72219648270, 0x121887355e000eca, 0x19086f9568000e72,
  0x17515690000b6b18, 0x148456e000960b70]

def sharedLiveWords_2 : List Nat := [
  0x1eca05be726a1480, 0x16626a16bb572000, 0x1481573000eca05b, 0x170b6f12c62cc0b5, 0x1576000f2205b4df, 0x1000e7200364937d,
  0x19603811656f8577, 0x110d6f757a000539, 0x1581000539381163, 0x16477086f66fc0b5, 0x1649003592000f22, 0x159500021c21a65b,
  0x1597000eca8b18c3, 0x1f2270b0b32cc6f9, 0x17084de2cb598000, 0x159b000f226590b3, 0x100053910d381709, 0x110d3811636fd5a4,
  0x170b6f95a8000539, 0x15af000eca05b0b3, 0x170b27226a4826f1, 0x10b59002cc2c64df, 0x164d63f6a4217696, 0x15b6000eca05be72,
  0x170870a2cc2c84db, 0x12c75b7000f220b3, 0x16fc4d24de4dc4da, 0x16a15c0000f220b3, 0x1eca05be72648217, 0x100370a1635c4000,
  0x132705b5c800037e, 0x13819656fd5ce000, 0x15cf00053916310b, 0x16a569f6fc2c66f6, 0x170b0b56ff6f16f9, 0x14842735d6000f22,
  0x110d5de000ecaabe, 0x12cd5e0000327165, 0x1f226b17086486f9, 0x12c22c62ca5e4000, 0x126a26c2722cc4de, 0x170b5e7000eca2c8,
  0x13272cd5ea000327, 0x13271650b35eb000, 0x15f30003275ee000, 0x116310d53937e6f7, 0x1f220b33815f6000, 0x19645f90001632cc,
  0x15fc00031c324322, 0x137f32032432231c, 0x15fd00016310d380, 0x100016310d37f31d, 0x13259c80036595ff, 0x160300016310d37f,
  0x12c62c810d0b4539, 0x1f236050001632cc, 0x16070000b7606000, 0x10004e16080002d1, 0x19646160002cf609, 0x132297031c21c005,
  0x169f3809b6621000, 0x105b6a1638000163, 0x1e7269e6a4696648, 0x105b272481639000, 0x1eca64669e6a4696, 0x16ba9d392263a000,
  0x14de63b00016537c, 0x13811656486f9923, 0x16486f9b1863d000, 0x116563e0007086f6, 0x100010d325537381, 0x16bb6a16a427264c,
  0x164f000e7264769e, 0x16b065900053810d, 0x17123816f66fc05d, 0x12cc0b34df2c82ca, 0x10b44df65e000eca, 0x1000538322537325,
  0x13250b46bb9d3665, 0x1666000538322537, 0x10b34de6bb6b305b, 0x12c866e000eca2cc, 0x13817086ee2c670a, 0x10002cc0b34de4dc,
  0x1eca6b36a105b670, 0x13250b453867c000, 0x167d000537e7205d, 0x100032516510b37d, 0x1537325380165680, 0x116310d37d681000,
  0x1380647682000325, 0x168700032516310d, 0x10006596b17082cd, 0x16f16f92cc0b468f, 0x164d69300016310d, 0x116310b69f9b66a5,
  0x1e7264637d69e000, 0x105d48569f000163, 0x164610b6a1000163, 0x137e6466a2000163, 0x16a300016305d381, 0x1eca05d4846bb6a1,
  0x110d6a40006a769e, 0x116305d38137eeca, 0x169e6a76bb6a5000, 0x116305d38137ee72, 0x1484eca2736ac000, 0x16a169637f700000,
  0x1bc970200005b648, 0x17137080003806f8, 0x12cc7082c62c82ca, 0x105d37f7110000b3, 0x137d9cb713000eca, 0x131c964005729000,
  0x10000b55392c6322, 0x172c0000b40b272b, 0x12ca2c82c62c42cc, 0x131a32472d0002c2, 0x100031c32232031e, 0x172f00037f6b172e,
  0x169f730000381709, 0x13816f773100037f, 0x100037f6a5732000, 0x173500037f697734, 0x1b817390003816ef, 0x175796673a000971,
  0x1000757b7673b000, 0x173d00095fb6f73c, 0x1b8273e000763972, 0x1965b7573f000763, 0x100076b97a740000, 0x174200076bb8a741,
  0x1b68743000749958, 0x1751960744000749, 0x1000751b70745000, 0x1000750b71961746, 0x1748000957b67747, 0x1bda749000bce9be,
  0x1be29d274a0009ca, 0x1000bc09b074b000, 0x174d000bc89b874c, 0x12cb74e0004d52c9, 0x137e4de74f0004d9, 0x1752000eca58e536,
  0x10004deeca26f2c3, 0x12c5eca4de26f753, 0x12c74de271755000, 0x12c74de757000eca, 0x131d759000eca273, 0x131b75e0002c7538,
  0x131d75f0005382cb, 0x13217610005382cb, 0x12c976d0005382cb, 0x12717710006fc70b, 0x12caeca4de2cc2c8, 0x137f64e7720002c6,
  0x10b54de773000323, 0x14de2cb774000381, 0x12734de7750004dc, 0x17760002cceca2ca, 0x17770006ff7082cb, 0x1778000b75b81324,
  0x10b570b2c29182cc, 0x196464d7790006fc, 0x131d77a00032231c, 0x12cc38177e000763, 0x12c977f0000b3539, 0x10004d44da4dc4de,
  0x10002c76fc713782, 0x12c82c62ca2cc783, 0x12cc6f678400091b, 0x100070b2c62ca6fc, 0x10b570870b2cc785, 0x12cc6f67860006fc,
  0x17870002c67080b5, 0x1b1c21cb19b334de, 0x17880004d24d8658, 0x178b0006f9908b18, 0x100070b0b32cc6f9, 0x16597084de2cb78c,
  0x132537d78f0000b3, 0x170b2ca2cc795000, 0x132231c31e6fc324, 0x179b0000b55392c6, 0x16fd7a20009b937d, 0x10004df7a3000538,
  0x14d37a50002cd7a4, 0x10003245317b0000, 0x17b600032452f7b2, 0x19617b7000538380, 0x15327ba000324763, 0x100053837f52e52c,
  0x100038137f5337bb, 0x1ecb7be00052d7bc, 0x100053852e532b83, 0x137eb83eca05b7bf, 0x105d3257c0000538, 0x12c97c1000538537,
  0x153831c31a320324, 4096]

def sharedLiveWords : List Nat := sharedLiveWords_0 ++ sharedLiveWords_1 ++ sharedLiveWords_2

noncomputable def sharedLiveEntries : List (List Nat) :=
  decodeF (unpack 12 sharedLiveWords)

def replayMask : List Nat → Nat
  | [] => 0
  | word :: words => Nat.lor word (Nat.shiftLeft (replayMask words) 60)

def selectReplayEntries : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | entry :: entries, mask =>
    let remaining := selectReplayEntries entries (Nat.shiftRight mask 1)
    if Nat.land mask 1 = 1 then entry :: remaining else remaining

noncomputable def c_B1 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
  0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
  0xfffffffffffffff, 0xfffffffffffffff, 9007199254740991])

noncomputable def c_B2 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xc3ff7fffb1fffff, 0xfffffffde7ffddf, 0xff7dc7fff9fdfdf, 0xfffffffffdfffff, 0xcfffdbffffffffe, 0xffffffffffff72f,
  0xfffbfdfffffffff, 0xff7fffffff7bfaf, 0xfffeffdfbffffff, 0xf9ffffffe3dfff7, 0xef9fffff5ffbfff, 0xeeefbdb7fdffee5,
  0xffffffcf1dffdff, 0xf5ffffdffffffff, 0xffdfff7ffffffff, 0x3ffffffffffff])

noncomputable def c_B3 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xc3f56efba1f74ff, 0xdffffffde4a65df, 0xf73dc1fb49b93dd, 0xf9f21fffad7afde, 0xad9cbfdfc7bdd6, 0xffebfd53eb1e32d,
  0xcf18d51ffff7fef, 0xff6f37dddd63fa3, 0xbf7eff9f9fbb7f3, 0xf8d7e8efe3dc7f1, 0xef1bff5b53fbffa, 0xec473d9549dd0e5,
  0xfacdbfc81d4fc7f, 0xf41ffacfdffffff, 0x7e4fb9027bef971, 0xffc6a4fdffe7f7c, 17179869183])

noncomputable def c_B4 : List (List Nat) :=
  selectReplayEntries sharedLiveEntries (replayMask [
  0xc2216ab381a0013, 0xdb660834e0821df, 0x53cc13800a828d, 29158842392, 9007370298949952, 0xa2295c00e006101,
  1788690596, 0x6c64308cd000400, 85800433451666, 0x96a8e60000000, 0xa0a101000000, 0x600900050001,
  0x1a8930c01800000, 72127963184758784, 549755813888, 9077568273670144, 0xffffffc00070008, 0xfffffffffffffff,
  3])

def replayPairs0 : Array (Nat × Nat) := #[
  (1540, 3875), (732, 7), (736, 95), (737, 631), (807, 0), (741, 183), (1147, 629), (753, 3875),
  (762, 3787), (733, 541), (1541, 183), (355, 0), (1336, 0), (1200, 2514), (1206, 2488), (1182, 1872),
  (1237, 1323), (1239, 1327), (1327, 1240), (1240, 1329), (1238, 1325), (1093, 1336), (3787, 753), (1323, 1239)]

def replayPairs1 : Array (Nat × Nat) := #[
  (1329, 1238), (1325, 1093), (3787, 736), (1018, 539), (1174, 1890), (0, 1540), (1517, 807), (1178, 1898),
  (752, 3787), (1164, 268), (1173, 1871), (1162, 90), (1161, 4), (1194, 2506), (3016, 1182), (760, 3699),
  (267, 1164), (1544, 719), (1163, 180), (1195, 3034), (1165, 356), (1106, 719), (629, 737), (1163, 178)]

def replayPairs2 : Array (Nat × Nat) := #[
  (742, 721), (1188, 2494), (3042, 1178), (3034, 1174), (1177, 1877), (3875, 741), (1191, 3015), (355, 1165),
  (241, 1802), (1171, 1878), (1363, 895), (972, 1426), (1207, 3016), (91, 807), (3015, 1173), (0, 1541),
  (1164, 266), (1167, 892), (1165, 354), (1189, 3022), (179, 1163), (981, 1147), (649, 2399), (1170, 1889)]

def replayPairs3 : Array (Nat × Nat) := #[
  (1766, 356), (1005, 809), (738, 1159), (357, 1165), (269, 1164), (650, 2927), (3022, 1171), (3874, 0),
  (3786, 0), (255, 1810), (3, 1161), (1162, 92), (1201, 3042), (417, 1783), (262, 1784), (1180, 1864),
  (1790, 266), (993, 717), (652, 2418), (183, 1540), (249, 1789), (662, 2426), (1161, 2), (3698, 91)]

def replayPairs4 : Array (Nat × Nat) := #[
  (0, 1517), (660, 2933), (1198, 2493), (93, 1162), (5, 1161), (946, 185), (719, 742), (1147, 738),
  (234, 1783), (586, 2224), (3021, 1177), (968, 3963), (659, 2405), (3033, 1170), (767, 3787), (181, 1163),
  (1614, 1336), (2506, 241), (173, 801), (1247, 0), (269, 1336), (645, 2406), (3008, 1180), (402, 1801)]

def replayPairs5 : Array (Nat × Nat) := #[
  (568, 2242), (993, 1246), (1167, 896), (1204, 3008), (93, 355), (954, 1977), (957, 1978), (948, 361),
  (221, 1801), (190, 799), (765, 3699), (7, 733), (261, 1696), (436, 1789), (1167, 894), (951, 359),
  (712, 710), (633, 2312), (893, 1167), (91, 1162), (672, 2400), (642, 2945), (1186, 2505), (641, 2417)]

def replayPairs6 : Array (Nat × Nat) := #[
  (607, 2311), (253, 1722), (1159, 737), (759, 3787), (3875, 1106), (3787, 1147), (1197, 3021), (1199, 3021),
  (743, 1249), (944, 9), (583, 2216), (539, 733), (2933, 436), (0, 1005), (175, 1626), (3699, 752),
  (1184, 1863), (1208, 3016), (1954, 1247), (1955, 717), (3698, 0), (619, 2317), (205, 1608), (1177, 3020)]

def replayPairs7 : Array (Nat × Nat) := #[
  (541, 1018), (1187, 3033), (958, 1965), (734, 1069), (1000, 1059), (587, 2752), (1185, 3033), (457, 1784),
  (955, 1966), (959, 1986), (0, 968), (610, 2330), (224, 1614), (84, 623), (608, 2839), (663, 2954),
  (541, 732), (269, 0), (361, 951), (0, 946), (994, 1235), (226, 1790), (1016, 3), (260, 1608)]

def replayPairs8 : Array (Nat × Nat) := #[
  (1065, 1606), (653, 2946), (895, 1167), (629, 981), (2486, 1191), (0, 762), (183, 1237), (1202, 3042),
  (1542, 721), (947, 273), (251, 1634), (122, 711), (1197, 2493), (763, 3787), (230, 2486), (1323, 1609),
  (2927, 417), (945, 97), (158, 803), (596, 2329), (565, 2751), (193, 1634), (756, 3699), (1095, 5)]

def replayPairs9 : Array (Nat × Nat) := #[
  (154, 1625), (2514, 255), (1074, 1334), (2488, 262), (142, 711), (1234, 1327), (0, 1766), (622, 2338),
  (1013, 713), (200, 2393), (3699, 732), (673, 2928), (156, 795), (1209, 3007), (1326, 711), (391, 1696),
  (1808, 93), (62, 621), (584, 2744), (64, 625), (3699, 1018), (1246, 1424), (1233, 1325), (2945, 402)]

def replayPairs10 : Array (Nat × Nat) := #[
  (721, 1544), (721, 741), (1015, 713), (6, 622), (172, 797), (81, 625), (165, 801), (425, 1802),
  (267, 0), (1898, 662), (1196, 3034), (1193, 3015), (85, 627), (3875, 1541), (960, 1952), (249, 2492),
  (163, 797), (61, 619), (219, 1713), (120, 707), (225, 1702), (148, 795), (4, 1065), (796, 802)]

def replayPairs11 : Array (Nat × Nat) := #[
  (1170, 3032), (445, 1810), (129, 711), (611, 2858), (217, 1625), (245, 1613), (1048, 3), (168, 1607),
  (659, 1876), (1878, 645), (1166, 804), (1192, 2487), (143, 715), (717, 1539), (142, 2313), (388, 1243),
  (897, 0), (769, 3875), (619, 62), (623, 6), (1059, 734), (239, 1714), (258, 1688), (569, 2770)]

def replayPairs12 : Array (Nat × Nat) := #[
  (597, 2857), (204, 2401), (557, 2230), (2493, 249), (671, 2920), (757, 3699), (1890, 652), (1203, 2480),
  (434, 1701), (897, 1167), (408, 1790), (1174, 3035), (895, 762), (1235, 1329), (0, 1955), (956, 1959),
  (961, 1960), (129, 2339), (620, 2845), (425, 2947), (1871, 649), (262, 2489), (1626, 3698), (2514, 253)]

def replayPairs13 : Array (Nat × Nat) := #[
  (354, 1695), (1322, 3), (0, 1544), (1236, 1331), (1694, 1157), (0, 954), (970, 811), (0, 972),
  (641, 1888), (1014, 707), (457, 2929), (177, 2419), (159, 1614), (1331, 1074), (1148, 3), (232, 2486),
  (1247, 1626), (2487, 234), (1427, 267), (2488, 1200), (1539, 180), (115, 713), (234, 2486), (7, 708)]

def replayPairs14 : Array (Nat × Nat) := #[
  (269, 355), (623, 2866), (255, 2515), (58, 625), (306, 1153), (509, 2153), (530, 2141), (627, 2304),
  (158, 2407), (143, 2313), (31, 531), (355, 269), (204, 803), (247, 1701), (680, 2919), (1871, 650),
  (1327, 1233), (1180, 3009), (451, 1776), (1182, 3017), (1425, 3), (1479, 91), (1803, 807), (1614, 269)]

def replayPairs15 : Array (Nat × Nat) := #[
  (1615, 717), (805, 1335), (179, 1247), (0, 1790), (355, 4), (0, 944), (2505, 221), (3875, 993),
  (564, 2223), (33, 535), (1034, 1598), (241, 2507), (1066, 627), (646, 2934), (804, 760), (456, 1696),
  (1088, 2505), (2426, 190), (391, 2841), (207, 2401), (634, 2840), (0, 1363), (260, 2489), (95, 1162)]

def replayPairs16 : Array (Nat × Nat) := #[
  (1994, 1336), (969, 271), (221, 2504), (436, 2932), (122, 2316), (578, 2250), (15, 531), (34, 537),
  (2752, 586), (49, 619), (207, 1696), (451, 2921), (1337, 0), (152, 2416), (764, 3875), (1335, 0),
  (3874, 1336), (1898, 1195), (1606, 230), (462, 1775), (2515, 1202), (1434, 1801), (95, 1479), (2488, 261)]

def replayPairs17 : Array (Nat × Nat) := #[
  (180, 805), (1539, 355), (1157, 93), (268, 1614), (1742, 93), (356, 1790), (1834, 178), (179, 795),
  (11, 1156), (533, 5), (1009, 5), (535, 34), (521, 2154), (631, 736), (710, 716), (402, 2944),
  (1877, 660), (638, 1774), (56, 621), (304, 1149), (415, 1695), (1078, 715), (1080, 2251), (531, 33)]

def replayPairs18 : Array (Nat × Nat) := #[
  (2494, 226), (179, 716), (106, 709), (146, 2302), (3007, 1184), (1301, 1700), (247, 2492), (230, 1607),
  (1420, 1626), (1528, 2404), (1329, 1234), (1771, 2493), (1775, 1889), (181, 1834), (361, 2859), (179, 2),
  (113, 709), (0, 957), (600, 2318), (621, 64), (2393, 204), (330, 1157), (149, 797), (6, 620)]

def replayPairs19 : Array (Nat × Nat) := #[
  (1889, 642), (892, 765), (111, 717), (259, 1776), (2418, 173), (371, 2844), (1205, 3008), (183, 1147),
  (3020, 1197), (2928, 457), (2954, 445), (0, 1237), (606, 2839), (627, 1777), (1178, 3043), (352, 1245),
  (716, 179), (1543, 1249), (1707, 627), (1337, 1247), (717, 1954), (962, 1951), (4, 354), (2494, 225)]

def replayPairs20 : Array (Nat × Nat) := #[
  (618, 2845), (679, 2391), (553, 2241), (237, 1626), (30, 537), (558, 2758), (633, 1785), (181, 0),
  (1056, 715), (95, 737), (481, 1802), (647, 2934), (578, 1723), (341, 2856), (716, 355), (533, 7),
  (253, 2515), (1187, 357), (1890, 1189), (1245, 1423), (1888, 1170), (2514, 1194), (799, 1166), (895, 807)]

def replayPairs21 : Array (Nat × Nat) := #[
  (137, 2305), (1337, 714), (631, 1237), (1384, 2928), (1634, 260), (1876, 1177), (2514, 1188), (883, 1246),
  (1088, 803), (1344, 91), (1532, 797), (719, 1540), (1325, 1236), (1776, 1871), (1777, 1877), (1973, 896),
  (2015, 894), (0, 945), (691, 2506), (273, 969), (686, 3022), (471, 1878), (717, 994), (682, 2505)]

def replayPairs22 : Array (Nat × Nat) := #[
  (2404, 659), (16, 533), (325, 1153), (730, 3699), (537, 1008), (671, 2392), (152, 803), (657, 2946),
  (327, 1600), (259, 2481), (108, 713), (417, 2926), (669, 2920), (201, 1600), (5, 534), (361, 1714),
  (803, 172), (1216, 625), (1219, 1239), (1872, 1204), (897, 1246), (1009, 1612), (1196, 2506), (2489, 1208)]

def replayPairs23 : Array (Nat × Nat) := #[
  (1383, 2840), (1337, 269), (395, 1687), (1115, 1613), (2504, 1185), (795, 1195), (719, 1541), (1584, 803),
  (185, 1613), (1718, 897), (1725, 267), (1751, 896), (1769, 2487), (1826, 179), (95, 1808), (1854, 2933),
  (179, 1834), (1834, 180), (949, 4051), (377, 2867), (711, 7), (615, 2858), (1244, 1246), (226, 2495)]

def replayPairs24 : Array (Nat × Nat) := #[
  (75, 623), (2418, 662), (2223, 565), (45, 621), (266, 1687), (310, 1149), (811, 1005), (1952, 961),
  (497, 1864), (5, 3698), (510, 2681), (3, 0), (2946, 425), (445, 2955), (621, 58), (1155, 11),
  (668, 2392), (648, 2927), (586, 1697), (203, 799), (312, 1157), (1087, 1800), (802, 0), (568, 1715)]

def replayPairs25 : Array (Nat × Nat) := #[
  (309, 1607), (311, 1153), (383, 1688), (371, 1701), (127, 707), (1872, 672), (186, 2404), (3032, 1187),
  (1714, 568), (1321, 2328), (802, 804), (1389, 1156), (1389, 1152), (355, 1803), (1443, 1789), (1456, 5),
  (357, 179), (1191, 2487), (1501, 269), (807, 1541), (1582, 804), (2406, 156), (1859, 2400), (1864, 2506)]

def replayPairs26 : Array (Nat × Nat) := #[
  (1953, 1789), (1906, 181), (1811, 1803), (615, 2330), (1978, 959), (490, 1877), (1249, 742), (695, 2493),
  (595, 2857), (801, 190), (1788, 1800), (93, 715), (628, 2832), (1008, 534), (539, 1000), (502, 1872),
  (102, 2319), (692, 3034), (330, 1608), (145, 2302), (1246, 1336), (450, 1688), (1247, 993), (85, 2225)]

def replayPairs27 : Array (Nat × Nat) := #[
  (761, 3699), (181, 355), (354, 2838), (377, 1722), (439, 1327), (195, 2427), (1154, 1694), (1190, 3022),
  (717, 0), (2416, 641), (1614, 251), (193, 2427), (667, 2954), (0, 732), (170, 2398), (640, 2945),
  (1898, 663), (1626, 732), (1789, 1326), (1322, 893), (1208, 2488), (1697, 207), (1009, 1624), (1694, 232)]

def replayPairs28 : Array (Nat × Nat) := #[
  (401, 1713), (807, 1544), (803, 1582), (1596, 2840), (1597, 357), (2946, 652), (1728, 894), (1171, 3023),
  (1865, 2514), (100, 707), (357, 4), (1802, 255), (0, 955), (337, 1243), (626, 624), (44, 619),
  (531, 16), (1012, 707), (108, 2310), (115, 2331), (1069, 733), (5, 532), (82, 627), (137, 715)]

def replayPairs29 : Array (Nat × Nat) := #[
  (7, 710), (171, 795), (2407, 200), (239, 2507), (2488, 260), (0, 4), (328, 1151), (483, 1890),
  (195, 1722), (701, 3008), (181, 897), (89, 707), (350, 1241), (1966, 957), (517, 2135), (1067, 623),
  (1149, 306), (309, 1157), (797, 173), (168, 2398), (1246, 357), (622, 179), (653, 1891), (355, 897)]

def replayPairs30 : Array (Nat × Nat) := #[
  (2399, 163), (1877, 659), (677, 2928), (577, 2757), (1889, 641), (132, 1634), (0, 1106), (658, 2933),
  (579, 2778), (897, 267), (2406, 652), (389, 1608), (1202, 2514), (1276, 804), (2492, 1197), (631, 1147),
  (1872, 1201), (894, 767), (354, 1247), (1329, 357), (3699, 733), (1343, 93), (136, 2305), (1784, 634)]

def replayPairs31 : Array (Nat × Nat) := #[
  (91, 3786), (329, 1155), (711, 143), (1609, 260), (244, 1612), (7, 1456), (2, 1425), (1425, 1609),
  (1173, 3014), (179, 1337), (347, 1702), (211, 2390), (710, 355), (1552, 717), (2399, 165), (3875, 1544),
  (1590, 896), (2507, 1196), (894, 897), (897, 93), (3787, 1694), (1703, 2487), (1698, 1694), (1447, 179)]

def replayPairs32 : Array (Nat × Nat) := #[
  (1767, 2505), (1866, 2480), (1867, 3016), (0, 1954), (896, 1906), (2016, 3787), (950, 3188), (952, 901),
  (1243, 12), (1800, 221), (697, 2514), (619, 1788), (12, 1240), (647, 2406), (182, 801), (12, 1244),
  (596, 181), (622, 1811), (541, 1009), (232, 1695), (267, 1775), (668, 1865), (389, 1245), (301, 1155)]

def replayPairs33 : Array (Nat × Nat) := #[
  (550, 2127), (704, 3016), (3016, 502), (3022, 471), (3034, 483), (667, 2426), (3008, 497), (7, 714),
  (302, 1614), (1062, 2240), (25, 533), (800, 1151), (1159, 981), (552, 2769), (300, 1625), (2311, 619),
  (715, 1066), (2506, 239), (1802, 611), (1634, 159), (1626, 1048), (205, 2401), (2153, 510), (638, 2303)]

def replayPairs34 : Array (Nat × Nat) := #[
  (1113, 1061), (179, 0), (595, 2329), (95, 1625), (117, 1626), (795, 158), (719, 741), (177, 1714),
  (2399, 650), (0, 1147), (1810, 1194), (1168, 1332), (816, 1237), (1301, 93), (488, 1789), (1217, 1155),
  (1056, 1244), (219, 2504), (649, 1870), (178, 633), (2920, 451), (1344, 355), (1891, 1174), (895, 1237)]

def replayPairs35 : Array (Nat × Nat) := #[
  (3, 1247), (1373, 2163), (2514, 1206), (623, 85), (569, 1715), (1384, 2400), (268, 762), (1185, 2505),
  (1010, 2492), (179, 3698), (1701, 1301), (7, 1161), (1301, 1712), (2400, 673), (1608, 1322), (1522, 1783),
  (637, 2831), (795, 1276), (1551, 896), (2480, 259), (807, 1540), (183, 1517), (3875, 1542), (0, 1542)]

def replayPairs36 : Array (Nat × Nat) := #[
  (189, 797), (896, 1336), (805, 93), (2400, 204), (1722, 1188), (1696, 1698), (93, 736), (2216, 584),
  (1773, 2479), (1780, 1784), (123, 713), (1793, 1784), (1851, 2927), (1864, 3034), (1867, 2488), (0, 949),
  (0, 950), (0, 958), (971, 1339), (973, 899), (974, 883), (975, 885), (976, 887), (977, 889)]

def replayPairs37 : Array (Nat × Nat) := #[
  (978, 891), (1235, 743), (1803, 1791), (102, 715), (604, 2846), (356, 1237), (357, 1241), (813, 1237),
  (694, 3021), (477, 1871), (181, 799), (714, 712), (4, 356), (554, 2769), (87, 2214), (3699, 224),
  (10, 1066), (326, 1155), (0, 959), (1608, 1016), (1688, 261), (1864, 669), (494, 1898), (707, 122)]

def replayPairs38 : Array (Nat × Nat) := #[
  (611, 179), (1696, 587), (1034, 5), (128, 2339), (1061, 537), (2242, 569), (321, 1151), (1878, 646),
  (423, 1714), (443, 1722), (1076, 3021), (1083, 805), (1013, 1782), (1071, 1336), (1096, 93), (188, 795),
  (804, 168), (1073, 627), (144, 1608), (1122, 91), (111, 1607), (383, 2833), (111, 2310), (186, 1701)]

def replayPairs39 : Array (Nat × Nat) := #[
  (7, 730), (181, 716), (716, 993), (1789, 0), (2478, 1209), (1232, 1331), (461, 1687), (42, 533),
  (897, 269), (2927, 660), (896, 355), (1166, 798), (632, 2832), (1336, 2331), (707, 7), (3699, 993),
  (2934, 408), (1890, 653), (627, 6), (95, 1343), (90, 1344), (1153, 267), (1612, 1034), (356, 1186)]

def replayPairs40 : Array (Nat × Nat) := #[
  (251, 2515), (534, 1635), (1873, 1182), (896, 262), (1398, 1784), (1211, 3007), (386, 1239), (341, 1713),
  (1493, 627), (269, 712), (896, 269), (1625, 1323), (2418, 175), (1336, 180), (2305, 143), (716, 805),
  (1335, 802), (1782, 897), (93, 3698), (3698, 1335), (165, 2398), (795, 173), (1693, 1606), (90, 1447)]

def replayPairs41 : Array (Nat × Nat) := #[
  (710, 1800), (266, 1517), (710, 1337), (1852, 2418), (1863, 2494), (1855, 1899), (1908, 627), (1865, 3042),
  (717, 1994), (0, 947), (636, 2840), (95, 735), (735, 3787), (359, 955), (1426, 947), (1788, 249),
  (1782, 234), (267, 3), (3, 268), (181, 2), (709, 7), (996, 1237), (1801, 249), (601, 2846)]

def replayPairs42 : Array (Nat × Nat) := #[
  (801, 158), (296, 1149), (1151, 11), (610, 179), (123, 2316), (1687, 1006), (2744, 583), (357, 0),
  (805, 0), (1063, 10), (53, 627), (621, 6), (1714, 0), (185, 805), (268, 1061), (91, 0)]

def replayPair (index : Nat) : Nat × Nat :=
  if index < 504 then
    if index < 240 then
      if index < 120 then
        if index < 48 then
          if index < 24 then
            replayPairs0[index - 0]?.getD (0, 0)
          else
            replayPairs1[index - 24]?.getD (0, 0)
        else
          if index < 72 then
            replayPairs2[index - 48]?.getD (0, 0)
          else
            if index < 96 then
              replayPairs3[index - 72]?.getD (0, 0)
            else
              replayPairs4[index - 96]?.getD (0, 0)
      else
        if index < 168 then
          if index < 144 then
            replayPairs5[index - 120]?.getD (0, 0)
          else
            replayPairs6[index - 144]?.getD (0, 0)
        else
          if index < 192 then
            replayPairs7[index - 168]?.getD (0, 0)
          else
            if index < 216 then
              replayPairs8[index - 192]?.getD (0, 0)
            else
              replayPairs9[index - 216]?.getD (0, 0)
    else
      if index < 360 then
        if index < 288 then
          if index < 264 then
            replayPairs10[index - 240]?.getD (0, 0)
          else
            replayPairs11[index - 264]?.getD (0, 0)
        else
          if index < 312 then
            replayPairs12[index - 288]?.getD (0, 0)
          else
            if index < 336 then
              replayPairs13[index - 312]?.getD (0, 0)
            else
              replayPairs14[index - 336]?.getD (0, 0)
      else
        if index < 432 then
          if index < 384 then
            replayPairs15[index - 360]?.getD (0, 0)
          else
            if index < 408 then
              replayPairs16[index - 384]?.getD (0, 0)
            else
              replayPairs17[index - 408]?.getD (0, 0)
        else
          if index < 456 then
            replayPairs18[index - 432]?.getD (0, 0)
          else
            if index < 480 then
              replayPairs19[index - 456]?.getD (0, 0)
            else
              replayPairs20[index - 480]?.getD (0, 0)
  else
    if index < 768 then
      if index < 624 then
        if index < 552 then
          if index < 528 then
            replayPairs21[index - 504]?.getD (0, 0)
          else
            replayPairs22[index - 528]?.getD (0, 0)
        else
          if index < 576 then
            replayPairs23[index - 552]?.getD (0, 0)
          else
            if index < 600 then
              replayPairs24[index - 576]?.getD (0, 0)
            else
              replayPairs25[index - 600]?.getD (0, 0)
      else
        if index < 696 then
          if index < 648 then
            replayPairs26[index - 624]?.getD (0, 0)
          else
            if index < 672 then
              replayPairs27[index - 648]?.getD (0, 0)
            else
              replayPairs28[index - 672]?.getD (0, 0)
        else
          if index < 720 then
            replayPairs29[index - 696]?.getD (0, 0)
          else
            if index < 744 then
              replayPairs30[index - 720]?.getD (0, 0)
            else
              replayPairs31[index - 744]?.getD (0, 0)
    else
      if index < 888 then
        if index < 816 then
          if index < 792 then
            replayPairs32[index - 768]?.getD (0, 0)
          else
            replayPairs33[index - 792]?.getD (0, 0)
        else
          if index < 840 then
            replayPairs34[index - 816]?.getD (0, 0)
          else
            if index < 864 then
              replayPairs35[index - 840]?.getD (0, 0)
            else
              replayPairs36[index - 864]?.getD (0, 0)
      else
        if index < 960 then
          if index < 912 then
            replayPairs37[index - 888]?.getD (0, 0)
          else
            if index < 936 then
              replayPairs38[index - 912]?.getD (0, 0)
            else
              replayPairs39[index - 936]?.getD (0, 0)
        else
          if index < 984 then
            replayPairs40[index - 960]?.getD (0, 0)
          else
            if index < 1008 then
              replayPairs41[index - 984]?.getD (0, 0)
            else
              replayPairs42[index - 1008]?.getD (0, 0)

def expandReplayWord : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, word =>
    if word = 1 then 1 else
      let code := Nat.land word 8191
      let rest := expandReplayWord fuel (Nat.shiftRight word 13)
      if code < 4052 then Nat.lor (Nat.shiftLeft rest 12) code else
        let pair := replayPair (code - 4052)
        Nat.lor (Nat.shiftLeft rest 24) (Nat.lor (Nat.shiftLeft pair.2 12) pair.1)

def c_S0_0 : List Nat := ([
  0x22d363b8b3800120e, 0x2c6b16431a45a0c67, 0x22ec6318b198ca2c7, 0x27b81563de85e6166, 0x22cd7910bc821c2e8, 0x20b61719d80508c75, 0x22576398b31d942f1, 0x2e7217801785be708,
  0x22da35808b18e22cb, 0x26580ffb1bc594006, 0x334396d0b258d82c5, 0x2fd39a1c16c5b2fd3, 0x22ee7e9cd0e5b62ed, 0x22ef7e9cd0cb2a3b9, 0x3084166b1d2689051, 0x33448818b3d8e9344,
  0x2c749a241485a2c74, 0x22d463a4d120fc2d2, 0x30d216ab1d2689085, 0x33448820b598e9344, 0x2c749a246c45aec74, 0x20007bd960c7862d8, 0x2f221794b6e41d053, 0x22fd7390bc1d942f1,
  0x23811808dfc5fe37d, 0x23661b98d94706303, 0x23791b40ddc6ce375, 0x25851e200246f6369, 0x305b829c148f73111, 0x22ab5ed87797b01cf, 0x25871e2c500568165, 0x305b829c214f5b345,
  0x22b85f187ad7981e5, 0x25891e34500574165, 0x305b829c14a206000, 0x22b25ed877d78c1d8, 0x258b1e3c500568165, 0x305b829c210f73111, 0x22ab5e787557b01d0, 0x200081fc50055c165,
  0x23c42c48f18b2a3b9, 0x258b1e3961c78a585, 0x23c32c98c11e442f2, 0x25911813b285e2583, 0x22fe2c78c01ce42f0, 0x2f7b843455401c58d, 0x22ea7bdc21a2242e9, 0x300f175bdee10d346,
  0x25951dcc839ef7086, 0x23c52c28f10b123c6, 0x23821ba962c78e587, 0x236f2c68db8b0636d, 0x334700716446e058f, 0x2371829c838b25113, 0x30538421ee6223348, 0x29bf06f27201ab05b,
  0x33498a00ab42ca2aa, 0x305b829c148f73111, 0x22aa4e583ad3900d6, 0x33459a54500566165, 0x20f382dc14e10a7ad, 0x216515ba74c1f49bc, 0x31030004d2e2802b9, 0x29b6072416e0a7052,
  0x22b30b28ac53960ec, 0x30843dcc446699140, 0x20df4e4035e0b7053, 0x314015685945549bf, 0x253029914d06523d3, 0x21119da94a8a5852e, 0x236429b8d8e68d03f, 0x2b1f1678f5001a539,
  0x215626d8562073023, 0x234026a8cfc9c334d, 0x24dd1a193646824d7, 0x302480c80309be344, 0x23151358c51faf0a5, 0x227118d09bc62e26d, 0x200613a8c8c4e631e, 0x248423e89d1ce43d6,
  0x2fdd004c5044d605b, 0x22171be88546f507f, 0x200510d8e0c432380, 0x24271bb908c60a212, 0x23762158de4852378, 0x22cc26f8f5c014425, 0x26ff9231a98d646ba, 0x23447ecc012073023,
  0x320f8c92c7c2b62cf, 0x290e12e02d2326259, 0x334f93ea4884e5247, 0x23d8003c37a243194, 0x324626e137816a2c3, 0x206483640e60466ff, 0x292303fa46c0e090f, 0x2272908cd409a6329,
  0x33529a8936c2b0b32, 0x22c71ec80309ae175, 0x270937c93709bc0b5, 0x291902dc1b2073023, 0x232e9a9934c6590ea, 0x21509db2ca04ac4d7, 0x22c31ed00321d64d9, 0x30ec26e137816a6ff,
  0x3085829416e0a7051, 0x32dd12a24600b30ed, 0x31de0b149f85549c8, 0x23db1ec40960192de, 0x22ce37e9d5cea8539, 0x258e3531378dfe37e, 0x33b7119043e3bf3b5, 0x21968abadd8332ecb,
  0x23261b98434528537, 0x22854b38284214003, 0x237e16714e16ee3dc, 0x30862c71a98a684de, 0x2ecb9db88ca68cf7b, 0x21962998650a56193, 0x252d1ab8c986e6537, 0x200d2988d64a5e358,
  0x20b537f8b3858e3dd, 0x320e8761a99ce64de, 0x3104842416e0a7039, 0x315584ec03e20707e, 0x22f91bfc6cc1c7112, 0x24dd17b0c945f0535, 0x31582c78db20d90ed, 0x232e9a9934c6590ea,
  0x327e15bc34e5be4d7, 0x33544dc0afe3c0162, 0x30eb9db49260551e1, 0x33bc1302c582bd2e0, 0x23db9aaaf1c5609b6, 0x33bd1432ddc7b8539, 0x3173970c06a08010c, 0x30d419482ee5c5356,
  0x23de0040c9c1430a6, 0x24dc1634d5ce100b5, 0x30ec26f1bfc59c2cc, 0x30a71618f6a0090ed, 0x23267398f7c0b5123, 0x231a18f0c80650322, 0x24de37f8b38a71124, 0x3051807c44a0a50ec,
  0x3004876c0323bd039, 0x24dd17b0b345eafd9, 0x209518e002064a2f8, 0x22c91cc8b1c728970, 0x2bd80ea44505963a0, 0x33bf1ef1c262842a9, 0x319493ec21e32c0b2, 0x26fd92302cc7c0007,
  0x30398119378dfe2ce, 0x30df843c65a00906c, 0x327d892c2cd638269, 0x24d30b1c48632934f, 0x30de26d85be6a5351, 0x32e3166001c9ae175, 0x3039811937a05a33d, 0x24d519c934c67106c,
  0x233c26c8cec9ae33a, 0x3090006137467a4db, 0x232980240e60462cc, 0x22c71960b146542c3, 0x233e1658ccc59232f, 0x22c337f8f8c00e2cf, 0x290f03240e61d9212, 0x225805a8f69fb30ed,
  0x3039876484a783193, 0x30ed828c16e0a7084, 0x2b280a7bf6600902d, 0x232d1628cad63c157, 0x22cb19a0b246602c7, 0x2059161001c59e33f, 0x20b512d9bfc7c6918, 0x216315682c8005213,
  0x22aa8ab4d60e10253, 0x308487648485863e5, 0x303983f41460b7053, 0x306c84840b61db3c1, 0x290c03c24600b2fd9, 0x3140156c84cdfe3e3, 0x303082a492e3c6164, 0x324c8da02c80052e4,
  0x328126c85b89ae16d, 0x26bb359816c7cc00c, 0x304c00009da504274, 0x200690a42f61ab159, 0x238126e1bfc1663e7, 0x308505cc23c9bc2c7, 0x293003141fa0b7053, 0x232e7918b905a2063,
  0x24e19a68cb26a64d7, 0x31269e1cb962b1105, 0x32e00b18ae49b6158, 0x226a925ac702dd358, 0x2fdd836c1e21013bb, 0x230810a8c18426305, 0x221b1878864616217, 0x238159902d47d2005,
  0x30538429eb668a2c7, 0x227296fc56220b05b, 0x216515bc49a1a6713, 0x23265bb0faa2802b9, 0x27543a31938eae328, 0x2286889043e3bf3b5, 0x31b5970c1002193bd, 0x209f8534b8a6ad173,
  0x23eb0040c741a2325, 0x231a18e0c88648964, 0x33568890000650326, 0x231c4b38fb00112e2, 0x264e3b18ca064c31a, 0x210f8efced4ea876b, 0x23eb192827e14d112, 0x302e085000c21b1e4,
  0x301d004415608d031, 0x235e2958d75ef7086, 0x25311b014bc6be52d, 0x23d329a8d88a66361, 0x26963581a780ba3ee, 0x2fd780f406614b024, 0x224f85445126b31b6, 0x3217941aadc4a08a7,
  0x24830954f144e6030, 0x214b1378162251127, 0x232813a00189093c6, 0x205b24112104da3ef, 0x3019852c090d2c69e, 0x23169ad22b807101e, 0x2ab71272afc46647d, 0x286b1f84f18297128,
  0x200010e085843021a, 0x31768ba807042601b, 0x31290001960c9821c, 0x221b009c7962b512a, 0x237d1f900162b7145, 0x29c84de274d3969bf, 0x31b78444158013141, 0x2fdd7eac3861c109e,
  0x22008bc0008001176, 0x221300da1c842c85e, 0x221b00b46e042a01c, 0x231b1f9801442e025, 0x300f811adbcd3e10b, 0x307e881c1460b7053, 0x334796dc2120a5085, 0x334c9a5cd2669134a,
  0x209c7ecc01207301d, 0x297b05e25cc156967, 0x22963b18a30eae285, 0x2bdb0f1af3c3ae76b, 0x21648a00ab97c61ee, 0x22bb925a6dc5631e3, 0x29be157a72856a9d2, 0x20091be8fc86fe0e8,
  0x21a0848c152078380, 0x22c71c98b14724539, 0x23a61658e7c592398, 0x22c20038b3c75a2cd, 0x32e44878191230059, 0x20b637fca16326258, 0x291802c82e611e708, 0x319312c4b9121e064,
  0x308f05b1c2cded0b4, 0x20b512fca1e50c0b9, 0x20b6385c4540053c7, 0x291802c82e611e708, 0x20029e3cb91236070, 0x308f37e02d8e170c6, 0x226b9e3cf2250e0b9, 0x2e7232099261253bf,
  0x307f840002628264f, 0x2a6e100a178400fdd, 0x222042808714c021d, 0x221300a216043ea68, 0x21212158444436016, 0x2427092086404e429, 0x24240054a2442e029, 0x2424214085c7f2307,
  0x3080836c1e0c92005, 0x2427185216405307f, 0x2fef0934d714d0223, 0x231083fc2020db078, 0x2429189109c622425, 0x237f1fd8028856313, 0x216532d19013969b1, 0x30a58d8c40e0a3024,
  0x31e34db8ac535e2c3, 0x30d67eb3f5e03d019, 0x23ee90c4b9e1e50f1, 0x30be826016800205d, 0x30bf85ec3561e706e, 0x21479aec7984ea042, 0x200b863c866514485, 0x24d85888ff063247e,
  0x269826913509b44d6, 0x24df0bf80009c0640, 0x20b51fe80309ba17e, 0x324e3788b08590698, 0x30a780241b2046640, 0x22c502d41e620d0f4, 0x24d50a7934c29d24f, 0x24d90b7135c2db281,
  0x290013c2c447f909f, 0x2007166822859e08c, 0x324e3789c2cd303fe, 0x2fd981cc08ccb4640, 0x23fd80241b222b0c6, 0x3250895c21c1653bf, 0x328b16681d63290df, 0x217d26c85f059e08c,
  0x328c9a8934c2c64db, 0x23811ff8cb89ac3fc, 0x2b0f1630b38166712, 0x335e1684d5c598b1d, 0x31b183f416e0a67c2, 0x324b0b24500573126, 0x226a97440c135e2c3, 0x209186ba3fc4fa90d,
  0x305c26f09cc8013c0, 0x2fdb8120b2859c2cc, 0x33c01c58b0c715004, 0x21654e9a72c6fa401, 0x306d83f1ee6222006, 0x2fdd7f7c79e3c724b, 0x3176870c38213d1b7, 0x287210b45e0004000,
  0x227120100964a31b8, 0x22ca1670b320b84de, 0x22c31c3c011fb7024, 0x247e13a900e780388, 0x301e80cc29604847c, 0x23282418c9c902326, 0x231e1be9010016485, 0x210b4b98c993949bf,
  0x3112836c1fa0a33cb, 0x3046882434a01f01d, 0x30568f1c92e51b0c8, 0x308832d83ba1c30e0, 0x33cc057c5d9fbafd5, 0x30f585a8c88010002, 0x2bc10f89d445412e9, 0x22c14d80af97921f6,
  0x23f884999002029b8, 0x28b129a0b30c90405, 0x258c19239c9632ac1, 0x32ea13a815800037c, 0x28b132d10186e5199, 0x2ab9454ac45632ac1, 0x237c2c6000cc9e324, 0x285e100000170691b,
  0x21a67398b6c43a017, 0x335f2028b340ea535, 0x2275029921428e641, 0x264f2038dc89ba17e, 0x29661be0dfc0b6003, 0x231a18e0c8064c91b, 0x320e8238594216b83, 0x3104869403e03b112,
  0x231f04e96346d506d, 0x220142f080064a0a0, 0x221b00b0c88010a6e, 0x2111211844043a017, 0x30f585a90b422442b, 0x27511504ba5ce62db, 0x22be5e487d97821f1, 0x305887926e05829b0,
  0x218858806020dd0be, 0x265a20340f6102b18, 0x32518dc29e8415178, 0x230a214846084a116, 0x237f3270c8c8113cd, 0x3051881c6c679610b, 0x3104869421201f0a5, 0x22b186b478dfad042,
  0x32184d78b0e5ce9b7, 0x2fd702d00040ba3ee, 0x2757142c3d616b12c, 0x2bcf0eb9d445412e9, 0x22af5e487d97821f1, 0x29b8160a6c057c9be, 0x30f68dcc1621e50d8, 0x24850974bae07b06e,
  0x30c913a80da79d15d, 0x237f204cf3c7df089, 0x30529e82da0c9a698, 0x307e881c1460b7053, 0x315584ec03e1a51b1, 0x29b10814a3e03b112, 0x2bd915585922802b3, 0x22c45e68ae178e2b2,
  0x27610ea2f0057cbbf, 0x321c3a387e6493355, 0x31b5831843277a29d, 0x319a86cc7a608101a, 0x33d18650c7c1a51ea, 0x26588a3002064e0ca, 0x210f90f002628321d, 0x315a8f2c4a67a442b,
  0x22277eec1fe100fef, 0x202b213849e5d8a5f, 0x221800290a0014217, 0x28a724298fc81630e, 0x33d30b18df421a327, 0x214d4d7042601f1b1, 0x26961272efc584ab6, 0x22a74ab0350e8e1f9,
  0x24d426c0b3859640c, 0x24802414a089bc0b3, 0x205b0b18df421a327, 0x30848694412048539, 0x300f828c29607306d, 0x2fd582b424205afdb, 0x29b015e422137c2ad, 0x335f9480afcc80101,
  0x31e0929cbb400921f, 0x2fd780f40660d91e1, 0x2335896c95123005d, 0x22751c8936c66e4d7, 0x2198971c6e8dfe258, 0x2960152cb8622cb77, 0x308187b4578d4c0a1, 0x319b844ca4a2bb03d,
  0x240b8ba11f462d35a, 0x2b280a9996081463f, 0x22a9384094d3900d9, 0x240d8ce07522f6bd9, 0x24829410b209bc0b3, 0x21631be843464e480, 0x3052842cf40a7205b, 0x31437f54edc47900f,
  0x31eb88bca4e4aa2cd, 0x30049b12f885750cb, 0x33529a8c21e1befd7, 0x22cf03bc650586070, 0x2390882ca3059640c, 0x3294978c8865ca275, 0x226d02509ac093159, 0x232726f103800d214,
  0x264d02d9bc02c637d, 0x30d283f414a7a0539, 0x315f81cc2762ab00f, 0x210c9de8a76439295, 0x3035924cd513780f5, 0x30097f54edc479059, 0x31eb88bca4e4aa0b7, 0x269806547a618d0cb,
  0x335d85f432651506e, 0x3090816c0120d91e6, 0x307988302d232640d, 0x216d48089d9622277, 0x24dd0b893642dc4d7, 0x208626a85ee13f0d7, 0x24da0060b3c11a2c5, 0x237d193903c66f2f3,
  0x2539326816cde0163, 0x30d284ec5560a53d0, 0x315f90e4a5607300f, 0x32558f4843277a29d, 0x30097f54edc479293, 0x31eb34c032a22e0b7, 0x21808c9137881d0cb, 0x24109df89de6c8b10,
  0x264d02d8df8de0163, 0x310486942127a0539, 0x33499a44d2a68f2db, 0x307e8aac27669934b, 0x31b1828c03e03b06d, 0x29b015e26f855b15f, 0x2381081a6e057f295, 0x210b14e8df001321c,
  0x309384426f01eb056, 0x33547eacef8c80101, 0x20c8948c9263d3092, 0x240f9e8c5ce080323, 0x297004a8c707d6327, 0x2746153c4512ac0d1, 0x22a95df07e57b01d4, 0x210987026bc5849c9,
  0x2972385104481463f, 0x30528b0059470210d, 0x2bda15ac41e28f00f, 0x26ff209078cec6291, 0x20b326f0b1059c2cc, 0x264d1c09bf05902c2, 0x328c9a7c6580002d0, 0x21718da13707cf158,
  0x24de16709a858e413, 0x23810868c9e5040b3, 0x308581214e40b6165, 0x22751c84415faf00f, 0x2be215dc49a4432e5, 0x204a8acca525e3362, 0x20b320a001a42826d, 0x23810868c9d573282,
  0x33d029c99340b6165, 0x3084828c1fa363103, 0x31e3836c03e209039, 0x30097f54edc479054, 0x3115385104622e0b7, 0x22c49aec31a06124b, 0x20d48da9d1c3f2bbf, 0x301a9aaaf1c564697,
  0x2fd780241b0d3e0aa, 0x3351269858e10f0df, 0x20778ca137c2d3352, 0x219837f904a05a2cf, 0x27569778abe426b77, 0x30f68dc9a981432e1, 0x205d165484082715d, 0x233726b8cd625a918,
  0x31ba92609d47224db, 0x310988b19642a72e3, 0x22c100387fdce62f6, 0x315e4b00a94ea12ee, 0x335a8cdc22607b081, 0x32f455b89389083ef, 0x309231f85363d9256, 0x237e3781054001366,
  0x30539e814e4c9a05b, 0x334796dc1fa0a305b, 0x334c9a5cd2669134a, 0x31128aac27601f0d2, 0x2fea9db88f207301d, 0x24108afbf660d8f23, 0x2bd9155c78c2c9140, 0x27610ea2f3457124b,
  0x2380004c9246fa0f5, 0x32f215f40c23db054, 0x30638f4843277b361, 0x23230640c8418f040, 0x20089e8cd5a3350d9, 0x306e85f1a60194326, 0x20b48c990525150c9, 0x216b87a2c444ef106,
  0x24d90b7135c2da4d3, 0x218026a85ec9ba171, 0x216520b00325024df, 0x31033dcc44652c4de, 0x306c84840b61db07e, 0x324b4db8ac63c7004, 0x30f4853c0c2079054, 0x329783cc41a115064,
  0x24d50a7c93c58a05a, 0x24d70b6ca623dd281, 0x2343167001e5c709f, 0x22c21630b39230417, 0x205a0000b405982c8, 0x2663871001e49e2c5, 0x31787eebfbe0f065b, 0x201c109806d0e4216,
  0x200510b8096370215, 0x27633849d8064e419, 0x315584ecd1a07f3d0, 0x23582968d5ca56356, 0x25331ad14c46b252f, 0x311729b8d70a6a35b, 0x317b0858a30a7000d, 0x304818f90685053be,
  0x200094b1378df82ce, 0x300f80ec14a0a705b, 0x241686bc27e0f31b1, 0x30ed80647782c527e, 0x20d280240b618cfd9, 0x27461538b2c742956, 0x22c292baef83f3123, 0x238120d842e2fa9af,
  0x305b829c6ec9bc712, 0x31b2893059482d085, 0x2f223849c488382b9, 0x3085828c076377258, 0x23741c0906e0b7053, 0x2be30f62f603a4590, 0x241d8a00ae82ca2ab, 0x27b98889c24e14591,
  0x2bd80e9416e0a7052, 0x22b40b28aad7b61e1, 0x22ca82e0b0883d140, 0x24dc26f1bf5e442ce, 0x305380ec0e6376538, 0x306c84840b60a505b, 0x207148c105e247004, 0x232b9b3a4340f291b,
  0x2b1c1369c204a84d5, 0x227238910709b616f, 0x2165970135c2eab32, 0x259120e9c2c4ceb2b, 0x31470b29058700374, 0x2f22161907c5671b2, 0x301d8dd94e09b84de, 0x2059842416e0a7051,
  0x270812a0e047ca918, 0x21d23891070b20374, 0x21651559c2883abd8, 0x2bcf0eb46c8dfe3d8, 0x3039811c84a3782ae, 0x24d519a41b212102d, 0x233726c8cd89ae335, 0x30239090b3c8432dc,
  0x24d519fc1b212102d, 0x234226c8d049ae340, 0x29b64d70dfc8452dc, 0x24de1660b2859c2c5, 0x30858293f7d390919, 0x22c702d8b240b90a5, 0x30f186b410a3bd2de, 0x2fd77eb48625cf065,
  0x238f13890084e6400, 0x205b1f301747dc275, 0x29c848cc848846001, 0x31bb1c0058de44591, 0x31b1881c14a109085, 0x33499a44d2a68f2db, 0x205c816c1b669934b, 0x31be92a8b1c0b62c9,
  0x2be215d1bf83ad1e0, 0x31de96f4010e241ec, 0x22cf210c6f05863d8, 0x225f92ba4180d5123, 0x21f85e3076e2fa6f6, 0x29af16126dc560bbe, 0x2e738ce80246fe422, 0x263f084c38213d1b7,
  0x24240004d9a1c4fd5, 0x20051090850848646, 0x22067eebfbe0f0649, 0x201a2148456534a67, 0x3368002885c7f2219, 0x242b087c1b60f0a78, 0x2427186c1fe1013d2, 0x227497a802885230e,
  0x200013b09c84e026e, 0x20b3213801a42f283, 0x3195162a6dc700b17, 0x300f881c14e0b67ba, 0x327e158c55613b01d, 0x32559aaaf1c560162, 0x22d1030a4600b5293, 0x206a48d81c5e462e4,
  0x26f612f1c2c4c4906, 0x31ef29c0dd0b221e1, 0x33bd1468434515107, 0x253029714b064e428, 0x303f84ebf80a54532, 0x25371ae14d46b7346, 0x2663324801612800d, 0x220683fc2020f064f,
  0x2115212844e534a67, 0x201410910925ec429, 0x2a6e101a1cc04685f, 0x211e215844550421b, 0x22ca166137a2913cd, 0x22c71c6000059ceca, 0x248494d900059238d, 0x302435081748f8480,
  0x28b102a407a0330a5, 0x200b56009308fe319, 0x221502e90b0292482, 0x30a583c1a84c8e69e, 0x31447ebc07a032ff4, 0x227501e449e2fd0a8, 0x226b1bd4a7625117f, 0x232297b89c800d29b,
  0x2699350816c85b223, 0x304c7ebc090d666bb, 0x321985fc2060dd0f3, 0x23e613a900e52528a, 0x247c24012104d642e, 0x248623d1a9cd7605d, 0x28cb024a2dc062000, 0x32eb56d091958c231,
  0x253808590bc01736a, 0x27c29244a665009b7, 0x3103829c16e2090d2, 0x303f84ec07622500f, 0x327e158c2960db346, 0x32ed9aaaf1c560162, 0x2be215d487252b253, 0x31e18f04a4e4ab362,
  0x322481742de3e1149, 0x3060818c22e12b049, 0x21bf2998650a56193, 0x30c894694bc38a531, 0x252d0d18c8c191046, 0x314a0040c9c851055, 0x311883914d46aae73, 0x200d7fa3f560f50a9,
  0x301e7ebbf5a1c4536, 0x336d353065a6d9019, 0x329f84a4a46297259, 0x200102d90b6301225, 0x31278bf42a228805c, 0x329d89445fc4ea03c, 0x227200309ac85d29b, 0x26b1218488c6452f7,
  0x3296086bb284e6537, 0x2191828c03dfbef22, 0x2bd80ea1d80504b80, 0x30f48539c262842a9, 0x325a0aa8b3c0c124f, 0x227329b90c48542cd, 0x2f2294b04352bceca, 0x300f882434a108fdf,
  0x301d889429607f09d, 0x2481190c06603d06d, 0x32231914bdc8fa31f, 0x205292dbf56154484, 0x28c001822dc06a8a9, 0x3253976c352194fd6, 0x235c8f0c782439295, 0x205d1149ac4860327,
  0x222d34c891c0b4001, 0x2b690e14be644c6a7, 0x32fa5b887216ee196, 0x20c84b00a965c31e9, 0x2324004489e170323, 0x3092871c1ea2311f1, 0x312994d299c40d291, 0x24248ad4bd884a113,
  0x253629714c864a432, 0x303f84ebf80a58530, 0x25351aa94ac6a1346, 0x22735ec8dfc86600d, 0x305382dc34800005e, 0x216293f0aae14b051] : List Nat).map (expandReplayWord 5)

def c_S0_1 : List Nat := ([
  0x20524d80af13922a9, 0x30f286b23000608a9, 0x200102d891c0ba229, 0x305300027206fb36e, 0x307e842c14a10905b, 0x29be156858a4fc2b8, 0x23f24de8ada5bd1de, 0x26a637f9c209be435,
  0x3039811991cdf86f6, 0x22cf1a2401250afd9, 0x20b48c9896563e15b, 0x22c502d41e60c90a7, 0x200784fc67a3dd24f, 0x308f05b1bfce11181, 0x32e492a24600ba0b9, 0x26ff38410de326258,
  0x264737e1bd84e66a6, 0x325a21abf65fb7024, 0x234316710aa3022cd, 0x328213a46088424dd, 0x226b02480004ec26e, 0x26ba4e990e679e04a, 0x200005b0df2540922, 0x33499a44d2a68f2db,
  0x237f07ec0e669934b, 0x20b520b4094700009, 0x221935990e80052a1, 0x33d313b232a214274, 0x304c13881304e604d, 0x30c791442f61ab0f3, 0x252c29714da6de382, 0x23542988d4e07efe0,
  0x2535331800c879119, 0x2381059842ca6c326, 0x33d376523282ca58e, 0x325c13a813a0a500f, 0x265b20c3f5dfbafef, 0x20235c186990e4216, 0x22170128854048213, 0x2bdb0f1886000b2a2,
  0x237f97e8ad4d6643a, 0x24df0b4c21e1bf00c, 0x221921e8dcc59e077, 0x242b08cc1b60f0a7a, 0x230c83fc20084e117, 0x243e00510a461c425, 0x23241932e056ea165, 0x309d807c1f8f73111,
  0x22b85ec8aae03b155, 0x22829249d843a8bcd, 0x2971140042800610d, 0x31ea8cd43652ca292, 0x20b5385c1724523eb, 0x2fd9802408c5982ce, 0x23238a6105e14f115, 0x3051842416e0a6000,
  0x3161896455613b00f, 0x22a98f0058a4fc2aa, 0x22853b087523c2bd9, 0x2441001843450210b, 0x25351c0c49000a2c9, 0x300f881c1f8f75195, 0x2fdb7fa49720191de, 0x26fc1fbbf75fdefd9,
  0x22b09aa448a1a7370, 0x302181acd56492bc7, 0x312a3238674c9a1b0, 0x32f68adc51625d29a, 0x22ce1664170884005, 0x302338449185842ca, 0x20b521fbf66009039, 0x226e9b382c8005123,
  0x30ec8920b24a6a443, 0x305283f44121a5084, 0x301d81fc27601f103, 0x300c8ef3f661db06d, 0x33555e38ac2245370, 0x29bc9dd8fde1a901a, 0x32ed8b9c102493354, 0x31e18f0487252b253,
  0x23271ad8c946ab25c, 0x322a1f5bf5400a441, 0x31bf87ac2d6258002, 0x21c1327065654d0f8, 0x22192224d7c38e640, 0x3080836c1e0854426, 0x2429187109461907f, 0x25382960c9c88a00a,
  0x2f7b84314a8a5c530, 0x210b22310a0a6635a, 0x27493a89bdd36e74e, 0x2ffb836cf30eae76b, 0x306091241266e2fd5, 0x307a8f8c4623df031, 0x30e3849257c5110a9, 0x264c32342ac853291,
  0x312a94d3f75fdf078, 0x314589708640352f6, 0x269e1391a926e4005, 0x22408544511faf024, 0x317f893c5fa54e8b5, 0x213b13781144d6043, 0x244900309d480647f, 0x253702d89d12f626b,
  0x32999402579ce512f, 0x309d81fc03e2087ba, 0x337382ac1b603b112, 0x3255929cbb464e35c, 0x2fdd7f7c7863c1293, 0x28b7018c352194fd5, 0x322b35388b518603d, 0x32e15c1869d6ee196,
  0x337400442992e4291, 0x30e28394462152647, 0x32f632490a6535291, 0x330142c888443201a, 0x314b8f94a98426028, 0x244a0a5420490837d, 0x325d29c25ed2e6325, 0x31954af39c870210d,
  0x300f828c1fa03a7ba, 0x2fdb7fa40323bd06d, 0x2fdd83fc201fdefd9, 0x30a91678ebe1c6fd5, 0x220694d4a461c5072, 0x201a97b193088ea67, 0x242908a9094226219, 0x2bcc0f51d523c80b9,
  0x30798631bf61ee2b6, 0x31569148b340fd09f, 0x297195407517b22a9, 0x210f8ad487a2530ac, 0x230a213002a3e442b, 0x205b13a09c04dc44b, 0x2381086c974a6e69e, 0x324894cca012bce72,
  0x309d81fc4121a47c2, 0x300f836c0762250a5, 0x33757edbfd20731b1, 0x3295929cbb464e35c, 0x32de9b12f8857521c, 0x31e18f04a4e4ab025, 0x30048361bfa3082ad, 0x30807ebc07a032fd9,
  0x32f586a4329fab07f, 0x21be5c586ee381182, 0x244982acdce5e2539, 0x203e45700e233626b, 0x223323e8c5a6b48c3, 0x2b830d3c4a2456abf, 0x200819291292e4291, 0x23aa87ac2d6258322,
  0x31bf8a60b3c75c2cd, 0x219682a424254d0f8, 0x328587a452e4b26a6, 0x214f840c2fa3730a7, 0x31749494bae5024d5, 0x309292b4bd23d922c, 0x2429533881a535291, 0x2115212844e5ec663,
  0x22122122a0c434429, 0x200a434003c856120, 0x2a5e09399603fa426, 0x222726e854d5a012c, 0x2ab60a69ac045063e, 0x21cd34b09389be155, 0x2bbe0fc9d18550b66, 0x227f981cba135e2c2,
  0x24d70c48b1c124b0f, 0x244c1994b80590417, 0x210d92e94dc0b626f, 0x32999402579ce4381, 0x300f8824348f85248, 0x301d889429613b03f, 0x32539768c9c6b906d, 0x33625f10aea439295,
  0x31e0949c95604b2de, 0x2fd580f4065fe91e1, 0x2054465812e1a90ca, 0x247f18c91f46308b1, 0x21c85c586ee44d1c0, 0x22a597894e437cb71, 0x200889841566e6960, 0x297322542a4c8f374,
  0x336c8f5996c16107a, 0x2482005c8a245b0f3, 0x222e55c851958e12d, 0x2b770cb1a644906a7, 0x31188f4cb856d21c2, 0x200084900148531f1, 0x211583c29994f444d, 0x307f8401094226429,
  0x200a215846484e117, 0x264d4de2f646fe44e, 0x30d2842c14a048163, 0x29c9154c2960a3104, 0x32de4d80af13702bf, 0x2273219bf59faf1de, 0x30f2878c1962630d6, 0x205c000816c85b058,
  0x226f022c6d916a240, 0x242613a81204e2046, 0x2708164193816644f, 0x31817ecc08cdff246, 0x30de8cb4f0e167285, 0x2442166819c59e3d4, 0x27081641918166450, 0x200090e9bfe48c6f9,
  0x32858c0bf65fb6ff4, 0x264e227c1767870b3, 0x22cc2210b3c7a90de, 0x264622890a66ed2a9, 0x321d37fc918df324e, 0x2fd97edbfd017308f, 0x2450326111e0d90c6, 0x30f483cc418169193,
  0x216e26b85b49a616b, 0x207e84f93742e24d9, 0x200c940935429e2cd, 0x30011a20b3887e4de, 0x234426e8d0e073023, 0x270b37e114c8424df, 0x30231660b0816a918, 0x30c683cbf66009001,
  0x226c45a115082f09f, 0x200013b09c84e0274, 0x245587781144d6043, 0x212a81212115a0ac4, 0x213b80f406678a483, 0x2456005920427847f, 0x311132c9a94700165, 0x334a9a3cb6e0fc7b9,
  0x31e39a64d2e693348, 0x237f07b8df41b324b, 0x264d10b10ac8ae009, 0x2fef000487443064f, 0x2a6d08ea9bc222fdd, 0x201442e08510bc203, 0x242422c45d4040213, 0x200510c193cc9a428,
  0x2fef84a41e0cc6649, 0x22171fcbf760ff080, 0x21142130028856457, 0x2856103aa0c23ca67, 0x202410980610e421b, 0x265b0028862609175, 0x2a7b08b3f75fdf078, 0x23f0435083442e309,
  0x29224e98df0d7445a, 0x334796d800016c4df, 0x334c9a5cd2669134a, 0x20099078dfc1fb039, 0x33bf1394a8604a380, 0x264d86d8c992c845b, 0x23eb9e8c5cc653071, 0x275437ea6dd2ca45c,
  0x210d149843e3bf3b5, 0x21b4955cdc4214003, 0x33b53b19d8063a45d, 0x20ac4b8025421f1df, 0x33bd1460434502973, 0x21651c094e4e2445e, 0x3221893403e10b0cc, 0x21ee3b58a5d7c42bb,
  0x22ce1610b2016a45f, 0x3079000193649c2d0, 0x241716681fa13f0a7, 0x20b3595ac4458e460, 0x21655b71934a68381, 0x30cc29514b0a5c530, 0x300f882421607307e, 0x335226d85f614b346,
  0x306c876934c2c7351, 0x30ea882c56206124b, 0x31ba972c6d09ae32e, 0x253922f44989ba171, 0x2be215d9378019109, 0x322e8f9c19d7902c1, 0x301e7eb494e6c522f, 0x25330e342de117019,
  0x314b8c04db4a6c00d, 0x32a702e00040b642d, 0x213c23f84ec4e4448, 0x247d18f921427e481, 0x269e02e9186446322, 0x20618ee9935d946a4, 0x22722244a9e03d019, 0x213f24084f08fe13b,
  0x322319111f463e485, 0x30243599aecd33377, 0x306e879c1322b2fd7, 0x226d02509ac0932ac, 0x336a945486617f214, 0x205d231900c4e8006, 0x24df3520014e106f6, 0x30f9836cc14c9a2cd,
  0x2fdd83fbfd2100fef, 0x248509f9a788c32a7, 0x26b011549795a0455, 0x33069bc470520e25e, 0x32f6983a99c40d29a, 0x2115212844c43201a, 0x210f8ad487a252429, 0x230a213002a3e442b,
  0x26b329c80142ca464, 0x32ad059993459a6a4, 0x30d2852c40cf73111, 0x30ed7eb3fd21f300f, 0x245e4db8ac63c704d, 0x325f892c0f20a8712, 0x246202d00040ba463, 0x31ed37889d26f2699,
  0x274914eaf0057d15f, 0x270b29c998c8ca1f1, 0x32ad059993459a6a4, 0x308482dc14c013141, 0x30a5882434a10b052, 0x30ed80ec44a01f103, 0x3308843c7ce1bf04d, 0x30e27eabf59fe90f9,
  0x22ad0b149f88c9291, 0x22ba96f49563c09be, 0x22bf94aa6c0578be2, 0x32938f0c2465da9b8, 0x302a90e467e6c5025, 0x3125817412632d253, 0x264e033c1764a1031, 0x325f823432214d0b8,
  0x30949bbcdda45d055, 0x269e230cde80b8001, 0x31ef4db4ef04bd25e, 0x295f1444d5578e2b0, 0x200819382a864a446, 0x26a40859c2ca72466, 0x305b87602ccc9a2cd, 0x2084331919610b053,
  0x216522f449a5ca923, 0x2b8b193919e2802b9, 0x252d0db498207efe0, 0x235a2988d64a561b5, 0x25385c591a0850533, 0x31128663c889be2cd, 0x23a91918eaa03b03f, 0x231d1d38c7c750321,
  0x326029686d86363a6, 0x2353192002064e467, 0x23ac29b44646a8531, 0x253029914d864a469, 0x23522968d4607efe0, 0x22cd29c11a886452f, 0x2592889cab41664df, 0x301d88942160b7053,
  0x23a718d8e9a1db03f, 0x23211d48c7c75031d, 0x21b85c591a06463aa, 0x276b14b94cc372531, 0x21648a00ae97c61ee, 0x325f8929c4a15a2bb, 0x200819291a4a6e1bc, 0x252d1ab94ac6ac326,
  0x253923590a0a5e358, 0x264d1c09a902162cd, 0x305382dc03e0a5305, 0x22b3883c51ce16466, 0x2bdb0f1cd62544163, 0x32ad0b29c288d82b5, 0x31078a3c03e0a5160, 0x246d0f1ca897b42b5,
  0x3160956c614df8165, 0x30018b1403e109051, 0x3054389117a3c6fd9, 0x270a236437a4610b3, 0x26ff21b0b288850c6, 0x2bce157addc331213, 0x26fc237075ceae286, 0x305b829c58255b185,
  0x30018b142160a5084, 0x216293f11b5fb3004, 0x309196f477937c2ad, 0x30c6843c65a04b00c, 0x30de8ca4d3e4fb0b3, 0x3160956c6148de007, 0x3052842416e0a707e, 0x246e80240062c5085,
  0x22b748609a13793bb, 0x22cb03e0b140f2165, 0x32de8ef26f855b1b2, 0x30878cb4096019091, 0x200786f44864fb0b3, 0x23224b225c0c9a470, 0x20618eea5cd2f6959, 0x330b7ee0c988b70c8,
  0x20ca9bd9ac4137294, 0x205c000cdddfac698, 0x245524284fe6b32a7, 0x31c24919bf4590471, 0x3084882434a2c12ad, 0x305183f40e610b052, 0x3157836c07622500f, 0x296514949266a90d3,
  0x31629180b141010de, 0x22ba05a464c8defd9, 0x325582ac0c66c4be2, 0x31e0864411a05d293, 0x32ed85c429a0931e1, 0x322490e4a560c1253, 0x32f380240060191de, 0x317b8ab24340f9229,
  0x21d45ec8aa563826d, 0x264d23825c4500761, 0x24208f393742e11c3, 0x20ba35205c9fba4de, 0x264e1f60c90010327, 0x317684942b20f51f1, 0x31c24919bf48e4000, 0x3084882434a2c12ad,
  0x300f881c1fa10b052, 0x22ba836c29603b112, 0x325582ac0c66c4be2, 0x31e0864411a05d293, 0x32ed85c429a0931e1, 0x322490e4a560c1253, 0x30d37ecc58a0191de, 0x296514949266a9157,
  0x31ef8914dc0590471, 0x23252234d5578e2b0, 0x20aa19300212be288, 0x20a194a4c2dfb869f, 0x2698065457a6f66a6, 0x337780cc0780be237, 0x264d230ca9c0b8001, 0x247f09dc2a04e4448,
  0x28b701ac70c90213c, 0x247d18fc96d152052, 0x2ac6118c79c906322, 0x31745600931570249, 0x30ab92b4bd23d922c, 0x247e35811cc001092, 0x227102340900ba8b4, 0x32179e2c6da6b2fd7,
  0x245413a900c4e6030, 0x2ac456dab4d5a0474, 0x31e78e1802628264c, 0x32fa2421155fbaff4, 0x317632d04e0cc4143, 0x200324291d40010e2, 0x26620a1c1e15b6ad3, 0x221643991da600138,
  0x20237eebfbe0f0218, 0x22cd23bc5d4048213, 0x302332d1ac4e16708, 0x291b03ac135fb3039, 0x24789df895678f1c1, 0x265a29c9ac4702165, 0x303983f4146198f22, 0x270a236492e3c6fd9,
  0x22cd23bc456061054, 0x245385382d232646f, 0x25394b8ca8ce12479, 0x317b8ab403e0a30cc, 0x21d43b00a017b22a9, 0x271332d19889ba47a, 0x30a78119c2e6fa708, 0x2167800c455fb324f,
  0x2272923accc2eeb2b, 0x2fda221437a242922, 0x247f19291f4649024, 0x30783319926234403, 0x22204390859504217, 0x2217012909c23ca68, 0x24442158498430476, 0x271337c99689ba47d,
  0x306d8119c2e6fa708, 0x221d837c3026f820e, 0x31157ecc3d249f0a7, 0x26590a9acac2cf001, 0x2442890c91ccc447a, 0x311a957ceda1d42c6, 0x286b105a9ec419291, 0x221700e886487b129,
  0x29bd23f00163cb15a, 0x2b75193842c6fe163, 0x20f69aa403cf5b345, 0x247f14948ca4926a4, 0x2fd80858dfc2ca6ba, 0x22bb930c71201f085, 0x24800f71dac52cbe2, 0x2fd80858dfc2ca6b2,
  0x22b588bca3e01f052, 0x24810f19d8c518bda, 0x30517ec042c6fe165, 0x300f8694296363103, 0x29b7158c78dfacfdc, 0x30d635d11fd35e2c3, 0x200102e8fba4312e7, 0x26992311ac890005a,
  0x22be4ac8329362102, 0x26b093107c65d2bc0, 0x306d8121aecd4205d, 0x328390b89cc0611b6, 0x31447ebbf6a78b359, 0x204b863c4a224f0a8, 0x2484215a2c40a88cb, 0x30aa56009315b4246,
  0x325697d48b0cc4143, 0x220694d4a46234fd5, 0x2425089cbda252a67, 0x264d9be920c84915a, 0x30231641a94df86ee, 0x330388341e6009001, 0x217326e85c613f0d7, 0x20078de0b141224df,
  0x26fc3771934598484, 0x302337fc9185906a5, 0x24837ecc012003039, 0x30b3843c6581653bf, 0x200786f465269f27d, 0x26a537e1bb8c9a485, 0x30398119bfe48c2c8, 0x207e26f4df8908fd9,
  0x226a05a89ae34290c, 0x26a537e0b3490d193, 0x304d7ecc0e604664d, 0x20b5135c68521807e, 0x29654de921e32626a, 0x308482dc14c000b76, 0x22b78aac27601f07e, 0x31e19aa47802c527e,
  0x210d149842c50d249, 0x227224211f4910003, 0x2fda7fa42960f005b, 0x226f18c09b462cfd7, 0x20061358f584e231b, 0x20098a08018009032, 0x31dd02f016a04e000, 0x20b60593ff8002061,
  0x210a7fa800817308f, 0x3016001c2762aa000, 0x2004829c16c000164, 0x231e1900c686390e6, 0x20088894076454326, 0x334c0000df86f904e, 0x33479a54d2269334b, 0x253629612400132db,
  0x253229c14c0a5c52a, 0x2491006cd18000534, 0x21d32c9444cec0bd9, 0x21d42c9444cec30dc, 0x21d72c9444d79f00d, 0x25928899d3978e494, 0x2592889af19fec1dc, 0x2592889af6dfe01dd,
  0x31135ed1d8c92e1e3, 0x27545e692603c8592, 0x275583d87a4b25113, 0x2be37f987a8b25113, 0x276b24d87b8b25113, 0x302b0f7964a226be2, 0x249d0f8964a226bc1, 0x21f22c9444d780749,
  0x21f62c9444d792fe3, 0x2592889af20ea249f, 0x2592889aefa0e81f7, 0x31114e4858e1041f9, 0x29c90b292885527b9, 0x2bd98e28aa8f73111, 0x2fdf8028aacf73111, 0x30847efc05c55b084,
  0x30849e5a6fa4c62ae, 0x31037efa6de0142af, 0x20004db85949502b0, 0x2bc70b292a4563103, 0x2fdf7fc8aca206000, 0x30527efbffc567052, 0x30529e5a72a19c2b4, 0x33454de858e0d42b5,
  0x29bd0b292b856c7ad, 0x21652578adcf5b345, 0x2fe115c1eb668abcd, 0x2fdf8140ae610afdf, 0x33cb5f14ac0575085, 0x30d27efc3ec577085, 0x22bd8693f7e09e2bc, 0x22be8694f2d3611a2,
  0x301015fc411fbefe2, 0x29b883a8b02208fdf, 0x29af85c8b062093cb, 0x216525d0b0a362fdf, 0x24bb161c6c40009af, 0x22c48d8800177e165, 0x306d83c109442a4bc, 0x3078213885c97a307,
  0x247d13692f861506d, 0x247f25f8c5a14b024, 0x31f518cc29604826f, 0x24c118ec296048481, 0x2322852c090906273, 0x30398118b149aa4c2, 0x30398118b1e3ec32b, 0x302326c8b2498832e,
  0x24dd1669314665039, 0x231d2630cf6073023, 0x234584ebdee10c52d, 0x2f7b84314b463e4c7, 0x30862958c84990346, 0x252d190932468ef7b, 0x23212650d21ef7086, 0x24cb1a4bdee10c52f,
  0x309d7bdc218a62321, 0x30862958c8c99834a, 0x252d1919334696f7b, 0x23232670d31ef7086, 0x24cf1a6bdee10c52f, 0x234e7bdc218a62323, 0x2f7b84314cc6464d0, 0x252d192934469f09d,
  0x23252690d45ef7086, 0x24d31a93dee10c52f, 0x23537bdc218a62325, 0x2f7b84314cc64a4d4, 0x30862958c9c9aa354, 0x252d19393586acf7b, 0x232726b8d5def7086, 0x24d81ac3dee10c52f,
  0x23597bdc218a62327, 0x2f7b84314d464e4d9, 0x303f8b18c9c9b435b, 0x258d1bf936c6b909d, 0x238126e0da9fa7343, 0x24dd1b5bf4e68658d, 0x236c7e9cd0cb1e381, 0x30711c03c88a710c1,
  0x22c518d937c6e8329, 0x24e01c90ca60e3164, 0x2329838c59058e31b, 0x31641638c749c2393, 0x22c72710e50653071, 0x30718b2137c63e52f, 0x231f163938c72a329, 0x2329838c590a6a4df,
  0x24df18f8b1c9c8396, 0x2329838c59016a537, 0x31641648c6c9ca397, 0x231d2730e60653071, 0x2399194c1c62c82c9, 0x30718b20b2463e4e7, 0x22c926e93a0734329, 0x30718b202d4a6a321,
  0x22c926e93a4736329, 0x30718b2042ca6a321, 0x232116493a8738329, 0x2329838c590a6a4df, 0x24df1908b249d639d, 0x2329838c59016a537, 0x31641658c6c9d839e, 0x231d2768e7c653071,
  0x23a0194c1c62c82cb, 0x30718b20c7c5964ee, 0x253816593bc742329, 0x23a2194c1c4642f22, 0x210b29c0c8c9ba4f0, 0x23298388b2de44535, 0x24df1918b2c9e23a3, 0x23a4194c1c62c8535,
  0x253829b8c8c5964f2, 0x23a580ec6ede444df, 0x326479114e06364f3, 0x253818e93d074d01d, 0x24f51d3c0764c8f22, 0x301d9323c88a7031f, 0x2f2219094e09ec3a8, 0x232327b8ea603b264,
  0x23aa80ec991e44538, 0x22cd19294e0a6e4f8, 0x23ab80ec6ede444df, 0x22cd29c0c94a6e4f9, 0x23ac80ec331e444df, 0x23221931379ce64fa, 0x22ce29c4490634320, 0x23df80ec3b063c6ff,
  0x2b763aa1d5cc9c4fb, 0x23ea194c1c4e8c326, 0x23264b20c686392b1, 0x22c927e8fae03b22a, 0x302326f13689b84d4, 0x24d7198c1b212102d, 0x20b327f00309b24c4, 0x22cc1c0cd5c5844d9,
  0x2b1c0b700005a02ce, 0x226358b0579656165, 0x216480592aa28e70b, 0x225e81840f206d0e7, 0x309f8c324344d4907, 0x227035214dc9fe007, 0x227205a9bf42c69b7, 0x2ff680543b1d94e72,
  0x253983806c5facfda, 0x302180d0431ff842f, 0x226f2263fde6e5180, 0x2320193042ca0044b, 0x200037ba6dc63431e, 0x2ff6805058a03e4a8, 0x3028815c13dfc7010, 0x300d80bbfc1ffeff3,
  0x30a6192911a05d049, 0x205b34f140491d0c8, 0x23265ba2d996eeb71, 0x29b705a9bf5d95282, 0x24a813bc00a61b1f8, 0x31c7800c3b42c501f, 0x30fc29b0dcc6fe0e7, 0x314b73913fcd4c196,
  8653] : List Nat).map (expandReplayWord 5)

def c_S0_2 : List Nat := ([
  0x248517a46e61ec697, 0x319b844cbae2bb03d, 0x24de16394dca043ef, 0x23201c0a6dc4e4270, 0x2326086add063431e, 0x216280f92a26feeca, 0x2fe18063fe5fb2fdb, 0x23e0848c016003025,
  0x210b8bec61c169018, 0x300a8991d1e311380, 0x21b47f1c042042ff6, 0x24ff8c043f1fac539, 0x23dd19113ea6e4e72, 0x2b760cbc3d5fee6a6, 0x25372818a956e2501, 0x22701c0a6dc9be2c6,
  0x337f7650c9821a272, 0x300a0b1407c95d0d3, 0x20e9810c352034ff6, 0x32e282040220d46f6, 0x2fe380840d62e7356, 0x2fdb806c05e018ff9, 0x2fd77ed3f66009001, 0x2b1d0b946021f8fd6,
  0x20b3134ac5c2c3372, 0x226d73913fdffcff7, 0x22cd17aa4184c290c, 0x207c16281e464a2f8, 0x23222470b0c0d22cb, 0x328787ac4b0590007, 0x26a60cb484654d1bf, 0x304c81ec3da3e714b,
  0x250400342f611315d, 0x22701c0a6dc9be2c6, 0x337f7650c9821a272, 0x300a0b1407c95d0d3, 0x301a296866a042ff6, 0x32e282040220d50d4, 0x25390da40d62e7356, 0x21ab29786b0a621ad,
  0x300c7fcc095fc252b, 0x2fd9800bf6e123005, 0x23222474dbca6e503, 0x330f16693de299381, 0x22cb2788b24887054, 0x274e29b1414885285, 0x2b7429c0c6863c320, 0x23260869d5ce92751,
  0x301a296866a042000, 0x252f0d614c435b0d4, 0x23222474dbca561ab, 0x31bf9c0c3d616b12c, 0x21b092e4c3e54d0f8, 0x264e0ca991c33a64d, 0x2fd5324071cc801c1, 0x2b7428312261250ab,
  0x210d7910c8ca70535, 0x316185abf564b937f, 0x304f80b47161b9114, 0x312c32007061f102b, 0x264e0cac6fe01b017, 0x21c79533f8e0210f5, 0x2fdd7f7801204d35f, 0x30057fcbf8459a4f7,
  0x2fd9800a59416f14c, 0x249832686c0eaa295, 0x312e2c887a2254bcd, 0x32891c0137a2b7145, 0x2443812c032123054, 0x32858c0a1380542c9, 0x310531f089858c442, 0x22a8950ad98399187,
  0x317d5df1281ffc746, 0x2535283842d35e4b9, 0x337f086bb28646538, 0x30168e2c372229161, 0x22945ba1419fb714c, 0x30a083d993035e754, 0x20f91bf91386fa434, 0x2537191add4a110fd,
  0x30dc88a45866fe10d, 0x275414a453202d1c5, 0x243485041ecd481b1, 0x309607b8e041f237d, 0x2537163b9c956e509, 0x31148b0c234646381, 0x30ed8c3c05a38b0dc, 0x32a1882c095fc2fd9,
  0x31889c0042e2faffe, 0x295f0534e0a264747, 0x2fd67ebbf6a6eb0a1, 0x325987c40ae09f0b5, 0x205a81b89412f40c0, 0x226b22489bc89906e, 0x20578cdc32514e24e, 0x22c710939c89ba50a,
  0x23235ba0e04c9a005, 0x30ed82a45326fe10d, 0x31c586e44522c2fd9, 0x32a1882c095fc3016, 0x252d266ce061e8ffe, 0x24ce298933ca721b4, 0x253528314ac99852f, 0x30a14af8298a6c490,
  0x33b687540a9fc5375, 0x20ae19390a20030fc, 0x2096190825e51a972, 0x2b1c0b899642a631f, 0x24df0b9487a2532af, 0x24241388e267a51e5, 0x2b160b026dca04646, 0x221210e142c4c103c,
  0x23811be193400a2c7, 0x20b79bf8434646b74, 0x252d266ce067a2965, 0x24ce298933ca721b4, 0x250687694ac99852f, 0x2fda85094d8920535, 0x31148b0c2d61f8fd6, 0x302b827c05a38b0dc,
  0x24dc16693de4b30f8, 0x250910dc3005b658d, 0x24841b91374a14ab7, 0x222756204fcc7e14d, 0x212702e89065d8a5f, 0x2ff710b80ae706427, 0x2851013c2f8430005, 0x2a6010f47b0854444,
  0x237c3269370a18122, 0x308d1918e0458ee72, 0x2fd9876c5612be0a6, 0x30168e2c372229161, 0x2ffe950c41604afe1, 0x303580441aa1a72df, 0x20ae4bd0300a721b4, 0x24cd9c08c94894972,
  0x252f26714c499e52d, 0x249029a9418a564cc, 0x2fd67ebbf6a142536, 0x302b827c2d61f9375, 0x2fe216693de4b30f8, 0x23e9875ceda1d502a, 0x334d1964d4e3ecb32, 0x24841b916349b84e1,
  0x205a81b890558813f, 0x318286489bc89906e, 0x217981e470136e4ff, 0x250d0af4b821144df, 0x238116388706f864d, 0x200785b0b6e11a323, 0x30168e2c372229161, 0x30257f0bf661db158,
  0x30d396fbffa543105, 0x30548a640d601106a, 0x33b687540a9fc50f4, 0x215326e14316643e9, 0x311a33105de55e659, 0x200f8948848a16ff8, 0x2b2810e19309ba50e, 0x30b616d8001666b19,
  0x217795799642a6007, 0x250f244c46a2ec662, 0x264c32c000d4d2213, 0x242709210ac24d078, 0x201f434003e0ff080, 0x2a6d108a9e43f885c, 0x251000510a42393d2, 0x227234b09d84e805d,
  0x224f45a89000006a4, 0x226c22a09c408c8a7, 0x23231c08b1ca22057, 0x31617ecc1b21db08d, 0x2fe280b47161b9114, 0x30548a64095fc302a, 0x30b59533f8e0210f5, 0x301789643e205704f,
  0x328d4b902ba37f00d, 0x338118f8258642097, 0x24cd2979338a624cf, 0x295f05314ac99852d, 0x232c8c3c3aa20b158, 0x2ffe950c7da6a64d3, 0x317d9db2cc87d32df, 0x29ae085c3ae1a70f4,
  0x303583a402217306a, 0x253528314e4369132, 0x30a129b124064e428, 0x30fc8a5c964d4c196, 0x301e7ebbf5a705375, 0x205a81b9441fb5019, 0x308183742fa3730f6, 0x30c98f34bae2bb03d,
  0x335a8c1466e113292, 0x2ab712747008fa4be, 0x214d855137c2f3174, 0x21087eea6dca0463f, 0x308a326943607837d, 0x25120064a609ba50e, 0x295e29c25cd2f6325, 0x244a7fdc23652c163,
  0x22700b1a5784da513, 0x329629b9a900b6272, 0x2ff3814435219508d, 0x24da8063fe5fe0fff, 0x2fd9800c3b6142327, 0x322b465812918603e, 0x2b8b0ddae0c34f1c0, 0x32f14b90a44a721aa,
  0x248e192944a0ab28d, 0x24f71639446298322, 0x30f416410fe0a82cd, 0x337037e0fde621287, 0x24df0b4c48a423281, 0x22f626e13f5ce44ff, 0x32964af0c8ca70514, 0x30dc88a45861eb08d,
  0x32a67f1c04202d1c5, 0x312c87c40ae09f0b5, 0x30257f0c6fe01b017, 0x30a782a4532018ff9, 0x3381163944652f24f, 0x24cd2979338a624cf, 0x300187694ac99852d, 0x22c82210b349eefd9,
  0x2535221cdc0df8453, 0x30a180514d8921122, 0x21969bac3f16ea508, 0x2fd67fb452e4b26a6, 0x33728c04085fb4fd7, 0x315d81ec1ba1ecff7, 0x33119e7944e1130c9, 0x28b51204090d606a4,
  0x251609d91f88e72a7, 0x2b321c02f3136e538, 0x302305a99349be163, 0x2fe38084021fed00a, 0x3028806c05e05704f, 0x30c17ecc012002fff, 0x31be38907b021642f, 0x307949109c9feb312,
  0x301a82040d60430c6, 0x207e86f0b14101230, 0x25310cd94b43342cd, 0x317329786b0a561ab, 0x32f386a4f465c5356, 0x24f219113f064e445, 0x28b434c945ca0a537, 0x24df0b1991d36e539,
  0x33d376511f958a0b5, 0x30107fb40284e2046, 0x2ff381440ae09efe3, 0x213d806c05dfe0fff, 0x30197ed11f4274483, 0x306e85f3f5e03cfdb, 0x226c22a45d25151e6, 0x203e45700e157c135,
  0x325e9159a784668c3, 0x302014547bcdec260, 0x2446818c0ba09210a, 0x329e8fa4c247e6325, 0x248e82a8c9c162321, 0x26ba1c02401168518, 0x2ac505a99349be163, 0x320f7edcf4dd9447e,
  0x20f51be42581fafe1, 0x3088802c15979b2b2, 0x30fb7eac24dfc509e, 0x30947fc4248c80101, 0x248309e94e0a2d0a2, 0x301e80cbf688fa13a, 0x269928b89c408cfd7, 0x323420a9bc44f1379,
  0x2454916c2f55a5369, 0x214446501362e8272, 0x25393529464488ada, 0x264d26f858cea89b7, 0x300d80bbfc1fff1bb, 0x245c8ab9bf04d91a1, 0x33d18b98434528965, 0x302e824c05064e0ba,
  0x247f28d13f21910a6, 0x264f331996cc92005, 0x264d765191d168e72, 0x22710233f75fde000, 0x232055f84c5faefda, 0x2381136115253a273, 0x286b1f8085c6fc219, 0x2a7a10690a08b1304,
  0x290129c8434a36118, 0x31bb791191cea874e, 0x30048008b2411128b, 0x306482cc0a606b021, 0x309f86bc67a30d079, 0x275448094e4a38007, 0x26473532c796309b7, 0x2088945c6ede44163,
  0x2fe38083fda0142c9, 0x30177f83ffdfe7028, 0x302028dc01200300d, 0x302e824c2de29210a, 0x20a185c420e1fd031, 0x290e12e415608c327, 0x327d37b940121027c, 0x20078cf461a0c90b0,
  0x26a658f2c6120251d, 0x31bb326bc8a70c647, 0x20f51be42581c3005, 0x300a8511d5607d2b2, 0x2088802400602f010, 0x30c129c94725162c9, 0x331237f0758df01f5, 0x225c48409f0dee1db,
  0x327d85841920f290e, 0x251e003c61859a07e, 0x264d26fce18c8e273, 0x3005815c13e7a60b5, 0x205245b80d5fb7067, 0x224735388b64b68a9, 0x215b1bf838644c699, 0x20f580ac53a6f2b1f,
  0x300880541aa1449bc, 0x26f113c2404a3aff6, 0x229d8afc960b221f0, 0x31e980d4100218ffc, 0x232306443527a3173, 0x238028f93f064e0ca, 0x205b1bf22d8c9a6a4, 0x20348dd991c9be163,
  0x226d01909bc066271, 0x30057fcbf861f6fe2, 0x227328f3f5dfb5067, 0x226a00322d08a9015, 0x21018dbc27a111056, 0x2fd556288fe126640, 0x248509fc249fdefdd, 0x22171be8864700ff8,
  0x242822c4c110d63f0, 0x26f729004614f420d, 0x300a8b0058d36e6a6, 0x302b827bf8e020ff6, 0x30177f83ffdfe7028, 0x210a8100a2a3df00d, 0x232522340c605d049, 0x30c8193828614d0b8,
  0x26a6290923a0ab046, 0x25393aa137c2c69b7, 0x2ff680546ecc8e900, 0x3004800c58a01b017, 0x2085162821858e087, 0x26f72902c7c2b62c3, 0x3254979c67a3dd064, 0x22865bb8660dfe25c,
  0x32e180d4100218ffc, 0x20a886a4b8a6ad173, 0x248e193828614c325, 0x2fdf4de26b86fa522, 0x308882b40161f6fe2, 0x2109870c24cc80101, 0x30927f7bf75faa63f, 0x31458974bb2254ff8,
  0x2324291801670715b, 0x23201c00c98634322, 0x2fe27ef9a9c21a31c, 0x24fc9c3bfe5fc30fb, 0x22a787225581a4964, 0x30a05df12820f6746, 0x32b582f148935e4b9, 0x306582c43ca262ecb,
  0x301e7ebbf5a1e3218, 0x32a7813cdddfb5019, 0x213b55b89404e4510, 0x28b701a920427847f, 0x247d18fc96d152052, 0x2ab8124ab18463313, 0x30aa92b45d158024c, 0x214d97a47b0c9a13f,
  0x30927f7bf75faa63f, 0x31458974bb2254ff8, 0x2215292001670715b, 0x212683c1918006a69, 0x307f840109c24842b, 0x220421292f10ac019, 0x252508a90a0014a67, 0x248224209a84d8696,
  0x2fda81209c80ba47c, 0x2ab71283f5e03d019, 0x205823f852d14e24f, 0x2270003120001626f, 0x26fc16402d4a4c4c0, 0x30233271a7cdfe6f6, 0x30798454192009001, 0x302d84fc35e56d186,
  0x21599a84c524a92f3, 0x21635c1a7206fe527, 0x30288121988c9c325, 0x30174b3827e4ceff3, 0x32680863ff050b00d, 0x2ff97f0c3edfc51bf, 0x3004800bf6e1850b1, 0x306582c43c9facfd9,
  0x3262813cdde1ad0f1, 0x306a805462a237189, 0x219f81ac086010ff6, 0x30cb87f14e0876537, 0x252685a41660530dd, 0x32308cb42cc165043, 0x22cd042437858a080, 67171151] : List Nat).map (expandReplayWord 5)

def c_S0 : List Nat := c_S0_0 ++ c_S0_1 ++ c_S0_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  checkFirst_sound F c_K 12 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := ([
  0x274e3aa1d456e0528, 0x22a10001ac4c90760, 0x22a5831c068218ffc, 0x31ea86cc352080960, 0x24fc192833464e09b, 0x30018118b320b9235, 0x2163295105e52f004, 0x30fb802c15a43e37d,
  0x30933200406110fe2, 0x265832319321463f8, 0x30328bb3f75fab078, 0x2a68110216043efef, 0x2126213849042e029, 0x2215292084ca1e42b, 0x2a692960014432444, 0x2fd583c1960c8c64c,
  0x30807f7c0ca2ecfdd, 0x242b093109c24907f, 0x244410a949042650f, 0x230942e00863e4219, 0x242800529b4422425, 0x22ca1614170a5a11c, 0x30018118b30e26708, 0x32e4891c8d5fb3004,
  0x271385d09ba007367, 0x31058ac000016c6fc, 0x252f245ca8416a26b, 0x24de3841988e2705c, 0x32e491abf6605b023, 0x21779184496167003, 0x25302100b28a5a4dd, 0x31358468c98648748,
  0x20c50b192d12b229e, 0x307d8000c7418c31b, 0x3040831c02203706b, 0x232691b4adc9f91ea, 0x300880dc1ae0fb08d, 0x24fc8cd4366081063, 0x20008e5add8d4a532, 0x26b1299921e46518a,
  0x33158468c9c2c637f, 0x249288a42092e009b, 0x23270b18df0de0534, 0x30fb7f140ae09f08d, 0x2fe47eb3f71ff2fe1, 0x315f7f4bfa1fcefe5, 0x20ca82d47a4702103, 0x3377878c194d41360,
  0x326a9311ac4a67027, 0x253524ac02a62d11b, 0x26f9385c170c900b3, 0x308782ec012003023, 0x22c30380b341210e8, 0x264005a94d800f194, 0x26a537e1bc60b86f6, 0x30798324012003023,
  0x325a0b9c35e30d106, 0x338898a47325e62cd, 0x22c637b1900a6e17e, 0x26a537e1be4de270b, 0x3004800c319fb3023, 0x30874844c5e086536, 0x319416181c21d112b, 0x22ca9c4801c59a08a,
  0x3004800c08e0b82cc, 0x31cd003c650586070, 0x26fc3858b18dec2cc, 0x3004800c319fb3023, 0x30798323ffa78f389, 0x22cb29d001e1af186, 0x26fc37c8b20dec641, 0x2fd98119a94dfe69f,
  0x20b480c096225b254, 0x33b68454418c9c526, 0x2e7317b4c509be173, 0x26470b04abcc9a171, 0x253b244c2ae124fd5, 0x2fea84cc72c0ba6b0, 0x2fec7f33fae135009, 0x32328c54624a70fed,
  0x30fe0b292b96ec532, 0x304f8143f85fff016, 0x30657f841aa020fe2, 0x30087f1c162056ff3, 0x311b9350434527262, 0x308b37e9172015014, 0x30dd7fb42563e10b7, 0x30ba912c32e26d083,
  0x253a32014de0530c6, 0x304d87c8b30a722cb, 0x226059485524bcfd5, 0x225e859c21c165043, 0x32a99841c244a4907, 0x248987100148a1378, 0x31cb02e8b34d4853c, 0x2fdb7ee1ac0a76000,
  0x2fe77f2bf9238304d, 0x301f2514c55fd2fe8, 0x297004dc06e104162, 0x304b935842a040533, 0x3306059410c4aafd9, 0x30107eabf761f3307, 0x337682ec20e16efe3, 0x312b89b47c205704f,
  0x3149806c05cc8008a, 0x30cb84abfc1fff0fe, 0x247786ec22dfe7028, 0x244f890a4680ec65a, 0x24638fcbfe212464e, 0x326a8f79a788c26f6, 0x24958051d3851111b, 0x31a78e5817459a53d,
  0x25387f6bfb1fccfeb, 0x301f2514c54d6053b, 0x297004dc06e104162, 0x304b935842a040533, 0x304f865c255fe0fff, 0x300d80bc4da3e102b, 0x30b77f1c0421fd149, 0x30dd845bfce051083,
  0x304d87cbf65fb6fdc, 0x31c110ec15e4da477, 0x312105a8955234076, 0x264e227c4ae0bb003, 0x3092320022a6ed306, 0x26a429e47e5ff1307, 0x307023f1bf090d18a, 0x26f93858b2a30a53e,
  0x3121858421e0bb023, 0x2fea84cc72e572538, 0x31ce801468e615068, 0x25387f6bfb1fccfeb, 0x297004dcc54d6053b, 0x2fff80b858a03e4a2, 0x300d8410434a67010, 0x30b780dc051fc6ff0,
  0x30fe841c9ae12b149, 0x253d942c6060970cb, 0x30a705a4060a7c2cd, 0x24df0aa9bf08a70f4, 0x31314de91fa291157, 0x326a34b1440d3c448, 0x295606a26b821511b, 0x322583a3fda17300a,
  0x30b48b3c0a56ce2a6, 0x33190490b18a53303, 0x2fe17fcc0906fe05b, 0x246287941961e30fb, 0x3214812232d152541, 0x2fda13581244da04a, 0x25420034a2a192fd7, 0x2fd9811c938e1737d,
  0x22cc2a1914e14f115, 0x269837889c4e162c8, 0x31157ecbf6e04924e, 0x20b2821950a009001, 0x328b8ca4942257087, 0x25441c4ca309be17f, 0x2feb8d3c72cd30271, 0x20ca29c3fb5fd8fe6,
  0x2ff795cbf59fb8959, 0x21027face46001319, 0x313687c40ae3449b1, 0x30cf82cc0d601106b, 0x301b83ec0a6042ff6, 0x3004800bf6e097061, 0x328f915a30c080fd9, 0x30cb8f5bfc219d117,
  0x30f9166150e169115, 0x308083fbf75fab04d, 0x30a77ff4d92324fef, 0x264d22f99007fb064, 0x33088bb4de260f247, 0x2425091c0c94d252c, 0x221c5300874852125, 0x2027215848a2f0850,
  0x24bd213002842d1e8, 0x26f9161191859a545, 0x26983789a81ce4658, 0x2fd9802400604724e, 0x314e9bca41c0dd04d, 0x245f05a40604e91ee, 0x2090851a4204f864d, 0x2feb8d3c72cd76546,
  0x2fdc29c3fb5fd8fe6, 0x300098cbfde572fd6, 0x30357face4601106b, 0x3029810bfda19f059, 0x3062825c18603707d, 0x2fda7ecc005fb70d6, 0x32ac8acbf5e03d019, 0x321413681284d6049,
  0x28a92a0cda88fa140, 0x20ca4d88408d32247, 0x313687c40ae344959, 0x203013900184e2544, 0x232192da2dc06a8c0, 0x26a7116cbe6626481, 0x20a14df83862e9226, 0x30aa8a7a6e420a967,
  0x2fe3806c1d64c72fa, 0x3181841c3fa54d1bf, 0x22cd2a2991c86f285, 0x337959905e89bc42a, 0x307983202d2030274, 0x252d84fc7b8e24271, 0x270837b0b1a6fa547, 0x3064853c012003023,
  0x25480360b2082f297, 0x2fee84cc72d6d0698, 0x2164805ce4206f38f, 0x20ca4d88409feb391, 0x249c3a48a7e344959, 0x2b1c10e1961632549, 0x24e02692ccc9bc4d8, 0x24d50ba135c2ea000,
  0x2171594854a5c70eb, 0x2b823591528a1c64d, 0x30379c7bfba1331cb, 0x2ff59c88592017390, 0x331a148c33a22f28f, 0x20008e58b3059254b, 0x2fe77f2bf90d76546, 0x32b97eb3f71fd2fe8,
  0x2ff59c8c002632ff7, 0x32687f9c26e389261, 0x301b83ebf65fb70dd, 0x30217fb433e097061, 0x305981ac0220d7029, 0x3125059410ca8f0ba, 0x217426b85d49be179, 0x3001898c0da1204d5,
  0x2fd780f4065fb506c, 0x238d26c9312575286, 0x31a98d41c2c7ee273, 0x30be34c15222bf107, 0x254a864cd763cd06e, 0x30d590cc1321e66b2, 0x205445a115218f0bd, 0x2ac511f91fc97e8b1,
  0x210532684fe2e9226, 0x30758e1c2aa29e9b9, 0x30eb8a8420e54cfe3, 0x216033105de55f2e3, 0x254c244c2ae234647, 0x2fee84cc72c59870a, 0x2fe57f2016a06f38f, 0x2fd97edbfa5fd0fe7,
  0x307d7face46001319, 0x2ff6867c12e0c301b, 0x303580441ae053021, 0x31c49309aeca8d059, 0x30ba86ec9a1fe709b, 0x323085982ca086547, 0x31cc16514b459254b, 0x306e34c15222bf1a9,
  0x31e69aec2fa19328a, 0x207498a137c2f3125, 0x2fd780f4065fb491a, 0x26b22a52cac4c9107, 0x322882643cccb6168, 0x247e005c2f61ab219, 0x264d359953497f0c7, 0x32bc3521200905282,
  0x227783340ee12f30d, 0x30bd86ac8660990f3, 0x247f25fa2d08a90c7, 0x254e09fc5d158a23f, 0x26969411934c7e485, 0x22778014c365786a4, 0x223f55b053558813f, 0x226c22a229c49c8b5,
  0x30998e58b30a9e057, 0x2fe67f5c26a012fea, 0x32b97eb14e1fdafec, 0x3008835c002632ff7, 0x254682cc0d5feb391, 0x2ff384dc7124c26bb, 0x2ff6867c2ea1bb268, 0x306180dc1f6053021,
  0x303690c26bc97504b, 0x2fd780f4065fb5131, 0x312585982ca086547, 0x22c92a5937c2f3230, 0x26622978b28a5b235, 0x22f68d4cc5239924c, 0x2fd58af99642a6e73, 0x30be34c1521fdefdd,
  0x328a864cd763cd06e, 0x33000b3acaa5fc54c, 0x31298a347e4009026, 0x31f29b447962b521e, 0x237d23e922090a54e, 0x247e00589b46fc26b, 0x31cb138954097f0c7, 0x205a81bce3dfdd099,
  0x224734c1511152051, 0x302494109b1150551, 0x2050135813dfaefda, 0x20008e59ac8aa50ef, 0x26bb2a343e459854f, 0x2fe4907c135fb6fdc, 0x2fd67f4bfa1fcefe5, 0x33918004c65fef2b9,
  0x2ff384dc7124c2ff5, 0x3018137bf661bb268, 0x2fd5954a4884e40b4, 0x307982cc0d601106b, 0x30217fb433cc9a07e, 0x3032855cde20c9029, 0x319248d81d4cb6418, 0x21a9385899d70454a,
  0x2fd97edbf71fb100e, 0x2fd67ebc07a032fda, 0x2fe97f43f9dfcafe4, 0x30cf8004c65fef2b9, 0x2ff58043fda72306b, 0x254682cc0a606b021, 0x2ff384dc9863886bb, 0x30f9166153e1bb268,
  0x320f7f7bf75fab04d, 0x307983202d203026f, 0x264d03f4de1244272, 0x265b20c40ca1572a9, 0x2024109808d0e4216, 0x2218002885c04a215, 0x30f335915484e2550, 0x322d90ca32887504c,
  0x224490a42f61ab228, 0x24830a109c800cadb, 0x221935995500172f7, 0x303b84bcc3657910a, 0x243a82643cc4ef066, 0x30d591448b64328ca, 0x2272003485217f0bd, 0x210d2aa802e6272f7,
  0x2fe47ec19692e470a, 0x31077f4bfa1fcefe5, 0x24ab5edcc6852300e, 0x31fa1c090442c900b, 0x20b516695581db015, 0x265a32425c9654b18, 0x2fe77f2bf9201cfd8, 0x209048d81d5fd2fe8,
  0x26f913e1c2c4ce909, 0x210a810155622d107, 0x30ff89bca88ea22a1, 0x246c8fd05920164b7, 0x210b2abc1781da381, 0x265a32025c8d30960, 0x2fdc8072564194fd8, 0x228c9749d44540fdb,
  0x24b787fc4d626e763, 0x31fa81b272672700b, 0x238082f03b53604b5, 0x23fe818415201919f, 0x270b05a8b302ca558, 0x2fe57f23f60d6410d, 0x2b820d53fa5fd0fe7, 0x307d7edbf70ec4290,
  0x270920cc02203706b, 0x25590da1bf0a85035, 0x26403241ac8d306a0, 0x31929bcbf60cb531c, 0x30017edbf7201d117, 0x25578a7453dfb3004, 0x301897f1554218ffc, 0x20709238b34aac0b4,
  0x301f2ac44863282c3, 0x253482749bdfc4162, 0x227c48009e20546f0, 0x255a003c2c2516908, 0x2fd8819c4704328cb, 0x28720131accaa8fdc, 0x303810629e887afd5, 0x242a222109c61a002,
  0x247c3310861504120, 0x264110ea984244649, 0x32147ebc07a032fda, 0x255934c891d152541, 0x32bd94922c22b9365, 0x200b23e92221a1199, 0x255b26009c0870480, 0x303310c99225046a1,
  0x303d840bf5dfb5024, 0x23801368e06113199, 0x311c10c957000c26b, 0x2fda7ee3f55fb1033, 0x2427186a1c804cfd7, 0x220c21511114f443d, 0x2a610912a08240005, 0x264110e9988431032,
  0x255a3599550c9247c, 0x227302689c40988cb, 0x30be34c1564d4255b, 0x23801368e0490a147, 0x221898ec3bc70426b, 0x255e23b085c04b078, 0x311c3311ae92e410b, 0x2fdb7ee403a4c2fd8,
  0x2fe87f3bf95fc8fd9, 0x27631461dac52cfe9, 0x339380592c61ff1aa, 0x20ed95847ea06c9c9, 0x208482724888b437d, 0x305405991be0182cd, 0x26b22af9509ffd030, 0x331c33119216306ba,
  0x2fdb7ee4039fb065a, 0x2ffc2af464a22efd9, 0x20b480c4bf8aaa10c, 0x21652ac491c59a556, 0x326f7f13f8602d121, 0x302a86f413924445a, 0x208f48409f0594538, 0x232426e16302c6560,
  0x2e7298e1988d74484, 0x2fda7ecbf6dfb8fd8, 0x245a937bf84a6a4d9, 0x25610420b306e4922, 0x26ba086859524437c, 0x2fdc8074985fb04df, 0x2fe77f2bf91fb2fdb, 0x304e4e99169fd2fe8,
  0x32217f99c4c20109b, 0x210d0b2a488ac429b, 0x320f7ec137ccc46ba, 0x2fe47ecbf6dfb9261, 0x25617f4bfa1fcefe5, 0x32687f9c26e72837c, 0x304313902cc4df0dd, 0x2973242137021a563,
  0x2fd88854c70cc46ba, 0x2fdc930c83c64a0af, 0x2fe57f23f69fb2fdb, 0x253526cbfa5fd0fe7, 0x21e05ed125cec428f, 0x307d0b2402cac058d, 0x3021830bfda0370cf, 0x30de491158a05304b,
  0x237205a951c59a084, 0x2713137ce5200637c, 0x256414dbfce44309b, 0x310a98e19216306ba, 0x331d10c9570001011, 0x2fd97edbf7201d395, 0x255f93094d49b2fda, 0x216a4b902ca1e66b2,
  0x216719282be450b2a, 0x22960854080ac64dd, 0x216480592c635476b, 0x292222d0df41f72b0, 0x258d26e0b3410904e, 0x24dc1660df0aca372, 0x300e7ec39c8648484, 0x304e29a9365fb4fdc,
  0x22cc2b31370b18372, 0x2b3319212109b8165, 0x2fd873919212c0b18, 0x307d7fb433e01106b, 0x2fe47ecbf6dfb901b, 0x25657f4bfa1fcefe5, 0x22a07f1c1d62a437c, 0x3035810c184218ffc,
  0x308382cc0a60972a6, 0x271213882d203027a, 0x26f92b394b858c547, 0x227a00002d9630908, 0x27512b4410c4f80b3, 0x210b15000012c0b70, 0x24dc0b295a60402a5, 0x296058c2ccc648484,
  0x2fdc8073f61ce4648, 0x2fe77f2bf91fb2fdb, 0x20901661599fd2fe8, 0x256888b1be4ace909, 0x237d08249c1793396, 0x264835015aa1fa106, 0x255c000404621531c, 0x2fdc8074e5663a219,
  0x25648a7453dfb2fdb, 0x217a95625e81886ba, 0x24850a18c94182b32, 0x216280f95a49ba177, 0x22cc2b2c13a4defe2, 0x256b2b3a42412102a, 0x2000808c42a638648, 0x2fdc9cacc7443255c,
  0x301e80cbf69fb2fdb, 0x29600681a80ad4fd7, 0x20cd58c062207b081, 0x30898cccaf6524325, 0x200b23e92225d50d0, 0x33208faab4c26e480, 0x255e8e0464a22f182, 0x25553a80a8c218ffc,
  0x21f39b22f2093e70a, 0x32470b19581ffc58d, 0x256c2ac0b340eb000, 0x26624588594598481, 0x3089868000202311c, 0x2fd77ed3f65fb6fdc, 0x318299047d55a6137, 0x2ffc2af4702325117,
  0x20b52ac1c28aaa10c, 0x26a124048dc917364, 0x308186840f6049033, 0x248880f40665252bd, 0x216516615b801647d, 0x2fd8819c470cc46a1, 0x256c7ecbf6dfb903d, 0x214356984e246e481,
  0x311735d890e640adb, 0x25550863ff0abd192, 0x248b9b202d4ab070a, 0x26620b2a48890a56f, 0x2ad309c000202311c, 0x26bb121cc815b6143, 0x2ffc2af0434ac5117, 0x311c3311a842ca570,
  0x308986840f5fb1033, 0x22cc2b73f5dfb4fdc, 0x323824295bd246084, 0x318299047d55a6137, 0x2562085957a381117, 0x26623509aecae3020, 0x308986840f40012bc, 0x30197ed4a4a57b081,
  0x24389564565faf01e, 0x24850a191f4280270, 0x24812b9002c9024c0, 0x24df3859bc458d37d, 0x214556984de04605b, 0x319234c8922640ab9, 0x312148009e248f379, 0x26a12b98224594538,
  0x255c000404621531c, 0x2fdc8074e5663a219, 0x301f2b83f66002fdb, 0x30fb7f0bffdff2162, 0x300c812c139fe126f, 0x245a9079aecae319f, 0x208486f02cc4de922, 0x323724095c9ffc2cd,
  0x32478c94c815a6138, 0x276020cc55a453121, 0x2b1824295d0925082, 0x3151808996a638662, 0x213805bc025fd5100, 0x22439902b6c286ad3, 0x255e907c64a22e6bb, 0x301897f1554218ffc,
  0x22cd03ac48648e0b4, 0x326f7f1058a03e558, 0x227c1638fa605504e, 0x25750478b28a70908, 0x252a83c000cc9237d, 0x3036873a72672700b, 0x3398295c3863170e0, 0x31168b02580702165,
  0x249e83a9d44ad1109, 0x2b181c08b342ca577, 0x2fdc7ec39c8c92960, 0x2fe77f2bf91fb2fdb, 0x3036873c189fd2fe8, 0x227a9cc40c2079054, 0x3079832429c169018, 0x252b32681fa6f1307,
  0x2000808c42a638578, 0x2fdc8074c7443255c, 0x301e80cbf69fb2fdb, 0x257332415ae72afd7, 0x232506745392c3271, 0x257524295d09ba186, 0x24dc166159470105e, 0x301f2bba46c0ea58d,
  0x300c35d1581ff2162, 0x336a23e850278f2ac, 0x304c879c7ce422ffe, 0x23e6241002e17f22d, 0x312437b95e4982272, 0x228a89147be2c0381, 0x26a02bd125601474e, 0x30107ec137cc8f2a3,
  0x2fdb7ee40a9fc4fe3, 0x2fe87f3bf95fc8fd9, 0x210b150453a29efe9, 0x2ff5484159c16627a, 0x306437b95e6160ffe, 0x31568bd9c20a8f19e, 0x257b2494208ec0282, 0x303388e0df24ba6f6,
  0x200481315e1faafd8, 0x220653311354f620c, 0x26a02bd413a01c646, 0x30257f0c2261a103d, 0x24dc848c016018ff9, 0x2fd77edbf69fb858d, 0x310c8324228a6a4d9, 0x20a84af82a633d1ab,
  0x2ad309c12106e4325, 0x28af119cc8157c135, 0x226a003460a24f17e, 0x26a61eba2dc0631c0, 0x30110b1842caf822d, 0x2ff381440ae09e000, 0x302e818bf71fe0fff, 0x26980654c2e529224,
  0x311c1be058cafa462, 0x2fdc8274039fb1033, 0x2fe77f2bf91fb2fdb, 0x2fe27f0bfe5fd2fe8, 0x2ffc2be40aa04b00c, 0x257b85a1bdcaf210c, 0x308782ec2cc165043, 0x253816681d61d10de,
  0x216508682ccd6457e, 0x2fe57f23f609be381, 0x319288bbfa5fd0fe7, 0x210d05995fe5fc411, 0x257d7ec40ce23837c, 0x2fe482740382c900b, 0x2fdc7f4bfa1fcefe5, 0x3228916c3ccd6457e,
  0x33988a725864e256d, 0x26f637e02d4b0027a, 0x3004800c08cc8e708, 0x319e8f741e614f064, 0x258103d0b1882f297, 0x2fd57ec40ce23837c, 0x2a7b106001204c578, 0x300e32308194cc44d,
  0x2fe57f23f65fb6fdc, 0x257d8273fa5fd0fe7, 0x3036873a72672700b, 0x30432c040c2079054, 0x246c0854080afe0b2, 0x20758438b308de70a, 0x2fd57ec40ce238582, 0x2a7b106001204c578,
  0x258132308194cc44d, 0x24aa851272c1da37c, 0x29b72c1c07c950163, 0x2feb98dc54602265a, 0x24a829c3fb5fd8fe6, 0x210b2be3fe42c501f, 0x25798273fd46fa0ed, 0x26f905996101d26f7,
  0x312b8118b30de270b, 0x27092c2822459453e, 0x31568bdc5802c7384, 0x25862494208ec0282, 0x309980899689bc163, 0x300e269c78a286fea, 0x2fe77f2bf91fb306c, 0x2fe27f0bfe5fd2fe8,
  0x2ff51be83b421657c, 9359] : List Nat).map (expandReplayWord 5)

def c_S1_1 : List Nat := ([
  0x26f72bc9bc0a68380, 0x30182c240aa04b00c, 0x329826a85761140b4, 0x30f426e91f4e12585, 0x200c8fb4a0458c547, 0x301132d47e0e16587, 0x2fed7f63f99fd71a7, 0x2fd9816bf6dfb8538,
  0x304320b0592016586, 0x30620863ff08de0b2, 0x300137bc474b07054, 0x30df843c456169004, 0x31488de13742cf194, 0x22711c49bfc7cf28c, 0x226a209c84d6ee198, 0x222d806a2dc063263,
  0x23812c402865c26a7, 0x24df2c1000202310a, 0x2fdb7ee0592016586, 0x2fda7ecc01200302d, 0x2fe57f23f5e03d019, 0x304320b3fa5fd0fe7, 0x25870863ff08de0b2, 0x30f3985a5c8aaa70b,
  0x30d591448b643304c, 0x296193895b617f0bd, 0x314887442c20bb398, 0x22c51c311fc97f0c7, 0x2007241002c586385, 0x224895d2ae428c2c8, 0x315f4ac832a352699, 0x249c8d11d2453f1ed,
  0x301188502ccd66589, 0x300b2c3137cb04000, 0x237c87e962201c164, 0x318b4db960e1c1062, 0x30758a9428e1c3036, 0x3001816bf6dfb8fe3, 0x2fe57f23f5dfb5004, 0x304c879bfa5fd0fe7,
  0x30bf85ec35645122d, 0x30838e7a5864e256d, 0x30b097543ae0bb150, 0x22c51c3431e2910e8, 0x24fd9880b22714385, 0x3011885043416658a, 0x300b2c3137cb04000, 0x20d48dac1d2732164,
  0x337b82040220d6697, 0x2fe97f43f9dfcafe4, 0x301a7fb433e0b3035, 0x300e814c084d3e0aa, 0x30e08310df21fa588, 0x30e181b462d36e583, 0x2fdc7f1c1d62a50a3, 0x2fd77ed400605afdb,
  0x32fe2aac45cd66589, 0x31488de13742ceb2a, 0x311616314e4df253e, 0x30818af4c844e2389, 0x226d1f7c8e23332bd, 0x223f45a115158813c, 0x2000808c42821a58b, 0x216480596189be582,
  0x307d7fb433e0e9399, 0x2fd9816bf6dfb901b, 0x2fe97f43f9dfcafe4, 0x3029825c4ca043061, 0x254705a4060b15167, 0x30338c6024a6062c6, 0x301e80cbf7201cfd8, 0x25864db960c9be582,
  0x258881b272672700b, 0x318b4e583b46f90fd, 0x2ff0851c33a1c30e0, 0x30202c5bf8e0eb152, 0x315e985c18205c10a, 0x3228916c8661030f3, 0x31f82c6802e57b292, 0x2fdb7ee3f60216165,
  0x2fe77f2bf91fb302d, 0x246f05a9059fd2fe8, 0x30330858df4b1d018, 0x30360b2402caf8fd8, 0x2fdc7eac6320c50e7, 0x30e1870462d3940ee, 0x20fc84dc28d3a6401, 0x303183abfce2a4663,
  0x32712b8c182528fe3, 0x270b26f8b18d4058f, 0x30367ec39c82ca381, 0x2fdb7ee40f21cf030, 0x2fe87f3bf95fc8fd9, 0x25679cc453a29efe9, 0x257716614e61d0908, 0x210b3241640120649,
  0x216480595f1fb1033, 0x2fe41c04178b1d00e, 0x246c7f4bfa1fcefe5, 0x2fdb7ee1378b1a70a, 0x303081b1c488bcfd9, 0x30d081e9a80b1f0ba, 0x20d0840ac60311089, 0x30548312748200960,
  0x24dc85a40f21cf115, 0x2fda8024005faa58d, 0x232506694d49b2fd7, 0x213791c0b3080b199, 0x22192adcc823eaad3, 0x33648e04c76325182, 0x2580954bff924445a, 0x200310b19348be647,
  0x265b324c4e09130ab, 0x221f8bc000043821a, 0x2592014c946370858, 0x32ad9270b2058464d, 0x3004800bf6dfb8fd8, 0x2fe87f3bf95fc8fd9, 0x246f059410c8befe9, 0x311e2431a908d62cc,
  0x2fdd7f7c631fb1033, 0x2fd97edbf7201cfd5, 0x2fe77f2bf91faefda, 0x339380595f1fd2fe8, 0x305e2c740da1ce9c9, 0x245e8184152078380, 0x24de2c69c288d8712, 0x26a02c7c2ea22b0b4,
  0x313832416421a103d, 0x26462239934b24ff8, 0x30df89282ca086580, 0x22701f341323e725f, 0x3024458a30cb28040, 0x30d57ebbf6a1130d0, 0x21632ca801a17f0bd, 0x2fd80868df0e171ac,
  0x2fe27edbf7209d00e, 0x25962c240a8de0534, 0x305d8119c2e3586f9, 0x22cb2cb823c59453e, 0x302332c82cce104de, 0x21539264c5123005d, 0x22150599c21162598, 0x237c37b1c2cdf8659,
  0x304e807437dfb1033, 0x30017edbf71feb11e, 0x2fe77f2bf91faefda, 0x25948684225fd2fe8, 0x22cd92d05a64568c3, 0x301b83e8592016595, 0x22cb2cb9ac4137063, 0x32f51388e2458c539,
  0x24841bd4be44d4413, 0x20b34b00b30b3212c, 0x300e7ec04346f870b, 0x2fe57f23f6dfb904e, 0x21632cabfa5fd0fe7, 0x31692bb4000df2596, 0x21632c2c55a2c1384, 0x20b391c966e03e4a2,
  0x30df000404421a37c, 0x2fe17edbf7209d00e, 0x30251661654de0534, 0x31f3917449609b250, 0x216526f96708c525f, 0x31a78088e04166b2b, 0x25387f6bfb1fccfeb, 0x28b12ca41323e6fdc,
  0x227a9cc453a29f226, 0x226e1392c60de259d, 0x33840599c2c2caac1, 0x30df791bfaa133011, 0x30088358b364b459c, 0x306380dc1f66f7040, 0x30e781840d8d6209b, 0x24d30b1cd466a503c,
  0x2fe47ebbf6a0d9001, 0x32507f4bfa1fcefe5, 0x2539945936c2fb12b, 0x32e31388e263ec2c6, 0x26490c309a88272f5, 0x24558cca2d00872f9, 0x270b326167847eac4, 0x2000808c8746f80b3,
  0x300e7edbf71feb11e, 0x2164805966e1bf04e, 0x29602cc8b364b459c, 0x30e781840da07b15e, 0x2fe87f3bf95fc903c, 0x32727eebfbe2d2fe9, 0x31458970854b3112a, 0x20b3385967c00b15b,
  0x30968a8c04643a37c, 0x2fdb7ee3fd623c380, 0x2fe87f3bf95fc906c, 0x3351269858e1befe9, 0x30e70b2402cb37352, 0x325a2ce40c2079036, 0x30818af2580b322cd, 0x28c32ca434211303d,
  0x26f020a9930b3d22b, 0x217d58c1676257250, 0x22c629cce6a5164db, 0x226a58e05c62b12e3, 0x301190e8df01665a0, 0x2ff588f0e0212d151, 0x2fda8024005fb6fdc, 0x2fe87f3bf95fc8fd7,
  0x24aa8a39c2cb3efe9, 0x241181b439c2c900b, 0x304c985c0c2078972, 0x28b12ca42fe17b0d5, 0x305d8a84e6229f226, 0x30e8858137c30f0eb, 0x22c51c3431e29102d, 0x33c89430b22714385,
  0x24dc27ec6d2351310, 0x244732685c4c8e160, 0x238138402d4e145a1, 0x291b132c51e04665b, 0x207616381c82c64aa, 0x30e737b151e0002cd, 0x31609c21bdcb440ea, 0x301f254058caf3122,
  0x31578b0043654723a, 0x24998351d505290d3, 0x210d002ca5a4725a4, 0x2fe77f2bf91fb0e72, 0x316937b9689fd2fe8, 0x2fe27f0c015fb6fdc, 0x258091d40aa04b091, 0x321d1be16948a2647,
  0x318c7fac478001011, 0x3004800bf6dfb900e, 0x2fe87f3bf95fc8fd9, 0x30182d045a609cfe9, 0x270a2d0ca5e14e0b4, 0x300b2d242d0dee5a2, 0x26472c040c206c164, 0x23812d3111cc9a45f,
  0x316010e043400a37d, 0x30e09b727241b9169, 0x29bc07ac0d63f3008, 0x270b37c969c1f1059, 0x2fdb86f80025780b3, 0x31f326f4df8b2d150, 0x25a82ca40f60990bb, 0x324e326858c16670b,
  0x2fe3808000202237d, 0x30048364005fb6fdc, 0x2fe87f3bf95fc8fd9, 0x30df843c31a22afe9, 0x33529a8934c2c7194, 0x315e990c458df25a7, 0x2169915a30cb2903d, 0x32508169bc081e4df,
  0x328c945936c2fb12b, 0x2171971c6d23ed158, 0x301190ec93937a5a9, 0x2ff588f0df0b4a000, 0x2fd98024005fb6fdc, 0x2fe77f2bf91faefda, 0x32c00b292b9fd2fe8, 0x2fe27f0bffe00b016,
  0x309384f3fc2111010, 0x2ff6805428a128fe3, 0x20b28219602053021, 0x2972148c41ce165a8, 0x30bf85ec35609930b, 0x31cf8a7c899162594, 0x2187875c1762a1083, 0x3148816c3a21604df,
  0x338a1c28b1470d0c7, 0x24dc27ecc427902c8, 0x20b346196a82e31b4, 0x3099808991cea26f6, 0x2fda168c0ea0d0fea, 0x2fe87f3bf95fc8fd7, 0x259485fc2f61aafe9, 0x30838e7c53e44c8b1,
  0x24df0c3c3ae0bb150, 0x30c78a440b61d10b0, 0x22c89c50e1458a386, 0x31a826e13f6621286, 0x301190ec938b56160, 0x2ff588f0df0b4a000, 0x3004800bf6dfb8fdd, 0x2fe57f23f5dfb4fd9,
  0x29bd2d4bfa5fd0fe7, 0x30a2939191888f0e1, 0x30287ff858a03e4a8, 0x2fe37f9bfc2015010, 0x30432c040a6042ff6, 0x226f01fa30cb540b2, 0x31eb88bc8ac4e6041, 0x30df843c31a22b0cb,
  0x2597166c9682d3194, 0x238938994ba5182cb, 0x31c0978c60a442271, 0x264737b02ccb580c3, 0x30110869c20dfa64c, 0x2fed7f63f99fd71a7, 0x2bcc8e88a522ae538, 0x2fe3808058a03e4af,
  0x30017edbf71fe0fff, 0x28c32d53f6600906c, 0x322b48609a1638269, 0x217026d85bc9aa16c, 0x22cb03e0b140f24dd, 0x31eb848445c59a07d, 0x328c86fc2d222b0cb, 0x200c8fb137c2d3352,
  0x2000808c874e105ad, 0x2fdc7fac4786f85a5, 0x2fe47ecc012002fdb, 0x25ab7f4bfa1fcefe5, 0x2bcc8e88a522ae6fc, 0x30164e410d02ca4af, 0x2fe27f0c014cb00d8, 0x30e1849c27a1110a0,
  0x30a285cc25135c522, 0x31677fb44ca015074, 0x20b480c16b2053021, 0x205a94bcc0e0c90a7, 0x31ee166817e49e2c5, 0x248237896ba420092, 0x317a26f9c2c4e426a, 0x26a410b9a5816a900,
  0x2fda81240ccc9a63f, 0x33887ebc079fb7019, 0x30c983748b8902572, 0x237e23e922090a54e, 0x24bf86391f801626d, 0x2000808c87416a5af, 0x2fe77f2bf91feb11e, 0x317b38416b5fd2fe8,
  0x216280fc8ce390282, 0x31468704c8c6f85a5, 0x31b53a3c622700109, 0x2fe28444014d2e0d4, 0x30a284a4279fc3093, 0x2fdd814c085fed00a, 0x336890f456a252fef, 0x30408044dba3e51e5,
  0x20ee8c6416606b37b, 0x302b827cb026489ca, 0x2fdb7ee40387025a6, 0x3079832422a009001, 0x31ee8c346ad20251b, 0x2074979c27e1af19e, 0x270a132937884091a, 0x252145b147c4e651e,
  0x25ae975c6e62ba6a6, 0x31e958889de2be6f1, 0x303391d8328d32180, 0x2fdc8c63fd623cfd8, 0x2fe77f2bf91fb2fdb, 0x20ee1be1695fd2fe8, 0x22828bd9c20b5a9ca, 0x30050b1407e4671c8,
  0x33238083f89fc2fff, 0x30939924279fe1088, 0x32c084a43826dcfe3, 0x305980540d6145008, 0x30432d7c0a6042ff6, 0x2918128a30cb540b2, 0x22cd02f0b1c0b722b, 0x312b8f59bc081f117,
  0x21632d894e65170cb, 0x3038960c9a6023325, 0x2ff98073fd623c002, 0x20f1385966e09d26f, 0x30119929c287025b2, 0x2fdd0b2402cb62000, 0x303291dbf56318fef, 0x2fdb7ee3fd623d2c3,
  0x2fe57f240120d9001, 0x2972208bfa5fd0fe7, 0x3226458965209930b, 0x339a82ec54273114f, 0x30e8975137c30f0eb, 0x22c31f2cf0459a090, 0x24fe9700b249fb090, 0x27511660b291865b3,
  0x2fea84cc044c900b3, 0x2fd77ed0b46075068, 0x2fe97f43f9dfcafe4, 0x28b12ca42fe17b0d5, 0x3150841c73e29f226, 0x32ea26f861e1d705d, 0x22c51c3431e2910b0, 0x24fd9880b22714385,
  0x33251bec8485925b4, 0x216480596c4001011, 0x318c83fc0ca476fd5, 0x211621484614f420a, 0x31787f7bf76100425, 0x242a9e692f64a31b8, 0x210132088754c2122, 0x3152961c0ae3449b1,
  0x2fdc7fac479fc7075, 0x2fe87f3bf95fc8fdb, 0x24fd8d4cc42574fe9, 0x31e958c86122be4da, 0x311634c0328df227a, 0x24850a3c79a6430be, 0x22c826d96d4adb15e, 0x30230599c20e142cc,
  0x33065950599650151, 0x207216314a5236264, 0x24d2909136858e5b6, 0x3158836408c1666fc, 0x216e97046d23ed353, 0x270a1660b2a4245b7, 0x2fef7ee8002023325, 0x32c381948edfab18c,
  0x25b280705920165b1, 0x2fe383ac5486f90fd, 0x203f13981051865b3, 0x24188483f6dfb826f, 0x2fe47f9c26e728663, 0x311e7f4bfa1fcefe5, 0x305981ac0220d6ff5, 0x3001825c18603707d,
  0x25b516496d1faefda, 0x22712010b1cb6c4db, 0x31c0910c608e2652f, 0x237d26e96e01872f1, 0x300b2d88002023325, 0x2fd58c63fbdfba164, 0x30758a94b0e06523b, 0x309b9ca198c830fe3,
  0x2fe57f23fd623cff3, 0x21857ee3fa5fd0fe7, 0x26f913d2ccc2eeb19, 0x3321910c458e2626f, 0x25b92b8ca522bd2f1, 0x3151808cc94e144de, 0x25b81be43f4b6437f, 0x31bc816bf6dfb84dd,
  0x24df1921aecb745b7, 0x2fdd7ec40cc2ca4dc, 0x303291dbf56318fef, 0x32ac7ee198c8312c3, 0x214335095c566417a, 0x25bb2b4c53a29e485, 0x210d0599dac9be6ba, 0x2fe87f3bf95fc8fd8,
  0x226f934483e4c2fe9, 0x332538516f037a713, 0x216480596c4001011, 0x241881948edfab18c, 0x25b28073fd623c663, 0x2ff384dce506f90fd, 0x25bb26f16e49ba5b8, 0x23242dd25e81886ba,
  0x2b2b5b8137cb7a0c1, 0x31008a8c044c9123c, 0x30158f98e04b38ecb, 0x307545896522a504c, 0x25be2b4453dfc7226, 0x2fea84cc04664a37d, 0x2fd58c63fbdfbaf23, 0x300b2d8cb0e06523b,
  0x2fe45954bf8b78164, 0x25a77f4bfa1fcefe5, 0x22cd92d16f622c6f9, 0x303580441adfeb11e, 0x3029810bfda19f059, 0x31529ca3f64cc6418, 0x31bc83ac26c9ba5b8, 0x332116314e5fc6ff3,
  0x2571910c578e2652e, 0x26a12df830e5e26bb, 0x2fda81240ccc90217, 0x30898ccc0f6102fd7, 0x237e1358df64710d0, 0x33252e0001a3ea26d, 0x2fef7eebb2e133011, 0x32c381948edfab18c,
  0x32712dfc946371178, 0x2fe77f2bf9201c961, 0x25bc0b196c5fd2fe8, 0x25a78000df4b7c70a, 0x21652e095da09c6f9, 0x2fdb7ee3f6206670b, 0x318c05a4060b80fd9, 0x266320c40ca476fd5,
  0x2fe77f2bf91feb11e, 0x301b835c1f5fd2fe8, 0x3059825c0d60c3008, 0x304d26e9314598542, 0x20c435d1589246084, 0x25c20608c90b7497a, 0x2fdb7ee3f6206670b, 0x2fdd05a4060b80fd9,
  0x303291dbf56318fef, 0x25bf928c6e22f12c3, 0x2fe48073fd623c6a1, 0x25c17f4bfa1fcefe5, 0x304e937bf882c501f, 0x337e2a140aa475169, 0x25678a724241204de, 0x237e0019c282c65c3,
  0x30fd078c9bdff2000, 0x2fdc8073f620665c4, 0x2fe77f2bf91fb2fdb, 0x311e8c63f55fd2fe8, 0x30182e040ca476ff5, 0x291b1329c2cb840b4, 0x25c316681d858e072, 0x301b867c1f42c900b,
  0x3029825c0860c2ff6, 0x31518089c28b8a547, 0x305e17eb9c8b8837f, 0x265a10700185b4380, 0x2fd97edbf70c8c208, 0x2fe97f43f9dfcafe4, 0x29c99c9c02c955147, 0x303c82a042c8d90e7,
  0x297220882d4b42ff5, 0x27512d54132617003, 0x33985b88a912c22a3, 0x20008088594b8c1ca, 0x2e722e24038e145c5, 0x2fdb7ee0e020bc2fd, 0x200616d134e3c42f5, 0x21ff3230820c98215,
  0x2fd980093745ec658, 0x2fe97f43f9dfcafe4, 0x303c82a40da1cf062, 0x30b405a960222b030, 0x25997fac00c216592, 0x22a38af437e10e960, 0x303d840937cb38750, 0x227397e165d1865aa,
  0x241516314e2457089, 0x2b182ce9368b6c6f0, 0x2fdc8073f62272184, 0x2fe77f2bf91fb2fdb, 0x22da7391711fd2fe8, 0x237d17e8b345ea006, 0x270a2e2c138c8c208, 0x257c7f1058a03e5c6,
  0x20b32cb3fd605410b, 0x2ffe91d1bdcb45169, 0x313a05ac938b90580, 0x31397eb3f721e8000, 0x337e2a14419fb7027, 0x25c928ac8be7364de, 0x2fe17f13f622486fd, 0x302789cbf59fb9005,
  0x2fe87f3bf95fc900e, 0x22941c0968e2aefe9, 0x310d82b41ee02a754, 0x29c821a422212709e, 0x308284a3fe1fab0a0, 0x30b980dc28935c522, 0x209b7fb41d20c700a, 0x269706a406a36a6b1,
  0x210d2e50fb8d3e0aa, 0x2fe17f1000227525d, 0x31397eb3f7200aff9, 0x2fe77f2bf9201d027, 0x25c837e9725fd2fe8, 0x22821c096162f6708, 0x310d82b437202a760, 0x2fd5991c22212709e,
  0x30a29b74c92128ff8, 0x2ff6820402a0112c0, 0x20aa34f118603537b, 0x27093239d38d3e5cb, 0x20b50859bfce266f9, 0x303a8343faa13313a, 0x2fec7f33fae1350c5, 0x3029912c9a8a70fed,
  0x32b68d5c1921150b4, 0x31bc1638f6633d186, 0x27091be97327143d8, 0x2fe67f5c69e27525d, 0x2fe380814e1fdafec, 0x308385b842a0405ca, 0x308b7f9c0a22bd060, 0x300d80bca520630dd,
  0x26a6050c1261fd149, 0x2fd67ee4015fc2fe2, 0x301e80cbf6a04f139, 0x309384f44360acfd7, 0x30a284a3fe1fab088, 0x314434f972dfed00a, 0x31288bfc49e2fd0a8, 0x200694d89ac85d29d,
  0x25cd005cc4e5ee272, 0x31600b1cab52ca6fd, 0x306a3aa0a4a1a7157, 0x26fc1631bd8b9c499, 0x26ff3789be4d4a69f, 0x2173883408ce160b5, 0x25368633f6459b25a, 0x27092e794ea39a640,
  0x2fe67f5c69e27525d, 0x2fe380814e1fdafec, 0x308385b842a0405ca, 0x31f0815c13e2bd060, 0x30dd845bfce051136, 0x3149806c05e529031, 0x302789cbf59fb90fe, 0x305e2e63f65fb700e,
  0x26b104da5c48f2380, 0x25cd93548ca4c5189, 0x31ef37b173858f26e, 0x24958051d38511122, 0x27081611bf47025d0, 0x2fdb7ee3f624ba10b, 0x2fe87f3bf95fc8fd9, 0x30fe8a4c03602efe9,
  0x308b7f9c0a21e9181, 0x3001813c4e5fad0dd, 0x337b4b29735faefda, 0x3148166c9682ab328, 0x208234b1441246472, 0x22c6296a5581a82c9, 0x210b5b3073a2fb187, 0x24a085c9d1854c9ae,
  0x22ca3239d38d485d1, 0x30f47ec02d4216708, 0x24d30a7135429f281, 0x2fdb813c4e5facfdc, 0x2fe77f2bf920d9001, 0x325a0aacca1fd2fe8, 0x326a34f11222902cd, 12837] : List Nat).map (expandReplayWord 5)

def c_S1_2 : List Nat := ([
  0x3298163151e115029, 0x325d2e900323ed1ab, 0x30177f1c04000113a, 0x2fdc802bf85fc500d, 0x2fdb807409e272fd6, 0x2fe77f2bf91fb306c, 0x210a8101729fd2fe8, 0x25cf8af43fa0c1149,
  0x25c8853c3d222a709, 0x214f269853a3026fc, 0x30fd2e8455e5024d5, 0x309384f4435ce719d, 0x2ff87f7bf75fab088, 0x25d17fb402a145094, 0x2bcc8e88a4a4646a4, 0x265806c4281390434,
  0x22cd02f93742a70e1, 0x32898adc51625d12a, 0x3029912c9a8d3c42c, 0x32b694c0b18a8f08a, 0x290734f974c0191f6, 0x2163059842c9be647, 0x2fe77f2bf9201cfd8, 0x225e92f49a9fd2fe8,
  0x32c43a70a223de6f6, 0x30fd0750df41cd23d, 0x2fdc7ec48e42165d4, 0x20b28219749fb2fdb, 0x30177f9c0a1fc7010, 0x2fda813c4e5fad00d, 0x2fe57f23f5e03d019, 0x3149824bfa5fd0fe7,
  0x20a185bc182117031, 0x315e86eca521fc6a6, 0x22cc2cb42ce32d083, 0x30f995499380cf05d, 0x2ff87eac46a6ed04d, 0x314434f974e6f5094, 0x31288bfc49e2fd0a8, 0x200694d89ac85d29d,
  0x339c005cc4e5ee272, 0x317f894409157c484, 0x200b989cbde03d019, 0x26bb34f1bd8c8e5d6, 0x2fd67ee3f622484df, 0x317f89442a204f139, 0x26fd2e4c5fa24f144, 0x2fdb80cbf6a01d005,
  0x2fe77f2bf91faf01e, 0x24489ce4a75fd2fe8, 0x254191922a0aa26a4, 0x307b56d091a1c88cb, 0x2ad0095120801736a, 0x31c8932826cd6022a, 0x238082f10d2646bd8, 0x243535015ea2d3091,
  0x200613590ba5366a6, 0x32391669918d4a5d7, 0x2fd57eebfbe1f2fd8, 0x30432e93f65fb6fdc, 0x25d4826cc2210e0b2, 0x312137e9724218ffc, 0x264d243468601cfe2, 0x303284fc2ad21a26a,
  0x304e37c94d64df2c3, 0x32391669a78bb0106, 0x2fea9913ff0ba8fd8, 0x20b2821974816f009, 0x26ba2ddc135fe7028, 0x30877eabf75fdf0f9, 0x31397eb3f8a243308, 0x225d58b858601d027,
  0x26a52eb991cbac6f7, 0x290d03ec2acc9a461, 0x2535937cb0e13f032, 0x23812ec841a09c6f9, 0x30f97ec48e459a646, 0x2fdb7ee3f55fbafef, 0x3087059410cba4fd9, 0x25c90863ff0ba9308,
  0x30057f0bf8a2426fd, 0x2fe97f43f9dfcafe4, 0x30ba8b4c0aa04b091, 0x31380029140c90535, 0x32391669918bb4489, 0x2fe17f13f561f2fd8, 0x237c87e976601d005, 0x2ff8844424e13d10d,
  0x2fd891c8b34bb6429, 0x30097f54c89ff85d4, 0x300e059410cba40b7, 0x2fe97f43f9dfcafe4, 0x325e9351a78bb104d, 0x26462ed48f6589316, 0x26f612f0df41cd37a, 0x2fd891c9770af304e,
  0x2fdb813c4e5facfdc, 0x2fe57f23f5dfb4fd9, 0x2fe1802bfa5fd0fe7, 0x30432e93f8e020fe2, 0x25db0863ff0ba80b2, 0x26f92cb0df0b2a2cd, 0x3088849c27a21b056, 0x2ff87f7bf75fab116,
  0x300a851457a129321, 0x314434f82aa034ff6, 0x31278bf08548590a8, 0x339c94dca7625117f, 0x32321350018d48448, 0x30e410c8e0042e37d, 0x285c00fc1ec424005, 0x323e07a99304250a0,
  0x307d80441adfb0165, 0x302789cbf59fb901b, 0x337b358826e081063, 0x313a3588e04bbc515, 0x2feb84d4025fd5099, 0x25dc29c3fb5fd8fe6, 0x307d80a48f82c900b, 0x304b935a5c013701b,
  0x24de2c6c0c206d115, 0x30c632d11e0e2445e, 0x264d2c9470416a5c8, 0x22cc237c70e60d003, 0x2fdd954c79e60f0b3, 0x22cd2ef92262ed0e2, 0x30233589c20c906f9, 0x31c1484824209afd9,
  0x25e08218954166279, 0x300b2ee00022746a4, 0x30749ccc05247c164, 0x307d7fb433e01106b, 0x2fdc831439e06d01b, 0x2fdb807409e272fd6, 0x2fe47ebbf69fb3001, 0x33287f4bfa1fcefe5,
  0x25de825c9ad2e009b, 0x318b87039ce33b0fd, 0x2fe383ac54a1470e1, 0x22cd2ef9be234a528, 0x30a787a02d2030596, 0x24488a4493c9be155, 0x20d49351a58a2069e, 0x30295b38a9a44a956,
  0x20929818b18a8f167, 0x2feb8d3c4e8d625e1, 0x25dc29c3fb5fd8fe6, 0x306b80a48f82c900b, 0x32ab9191a90bc1008, 0x301b83ebfda19f059, 0x2fdb7ee403a1cf036, 0x23812ef25c0136fd9,
  0x304b32c915a02b26b, 0x25c8851c386317056, 0x2fe383ac00e2a40b5, 0x22cd2ef9be234a528, 0x200089d4614bc4596, 0x21648059770d485e0, 0x300e873c0da02923e, 0x2fe77f2bf91fb6fdc,
  0x25961c091bdfd2fe8, 0x311632c915a02a6f9, 0x22a1851c386317056, 0x25e325c44de2a4751, 0x22cc26f0b0858c2ca, 0x302416409a84d8272, 0x2fd77ed4012002fdb, 0x30ef1c309c4805123,
  0x2fee84cc4e85985e4, 0x26b12f081720bf16a, 0x328390b89cc0611b6, 0x2fe77f2bf91fb2fdb, 0x21648059771fd2fe8, 0x25e080441ae02923e, 0x30c682ccaae4646a4, 0x25e2807418a1cf036,
  0x31063841720169018, 0x24df0b98e041bb079, 0x265922b405613f0d7, 0x3152851c386317056, 0x25e3841c2ddfc7075, 0x21858fe4c5225a2ca, 0x25e400044e80065e5, 0x2fe47ecbf6dfb82cc,
  0x25dc7f4bfa1fcefe5, 0x306b80a48f82c900b, 0x32ab9191a90bc1008, 0x3043136468609b059, 0x264d2434c2210e0b2, 0x2fef87cc27d21a07d, 0x2418961c03a18cfdd, 0x29230421be4a6a663,
  0x245e3a88a865cb116, 0x2104938405626e381, 0x316a7f742662745e6, 0x2fe47ecbf6c0b905f, 0x25dc7f4bfa1fcefe5, 0x3008835c39c2c900b, 0x3232352178202923e, 0x30f916617920b32ab,
  0x2fdd7ea993490d04d, 0x226c48681f6342fef, 0x30262f2c00e13e0b5, 0x312a939191888e004, 0x31458970e008ad37a, 0x3289350163e07915b, 0x25e70b11a788591a8, 0x25e67ec087000a165,
  0x2fe77f2bf9201c70b, 0x323e81b4189fd2fe8, 0x30e01be43f48d9014, 0x22cd0b197a07e30e1, 0x2fe4826bf6dfb8fd8, 0x25e67f4bfa1fcefe5, 0x2ff97ecc03a20e70b, 0x30157f80e041e2fff,
  0x20767fac6dc21628d, 0x20b5132a5c852291a, 0x226459505aa00730b, 0x2fe57f23f6059a5e9, 0x270b2f33fa5fd0fe7, 0x2fd97edbf7201d107, 0x300b2f43f75fab0f9, 0x3014002979e47c164,
  0x30159510e048d9032, 0x20908fd1924aeb0ff, 0x207683ac6de2a4909, 0x30b705a8995fc691a, 0x20b32f509e6107003, 0x2fe77f2bf91fb0165, 0x300e80a48f9fd2fe8, 0x319d87e91b0e165e6,
  0x30368c5c39c00f0b6, 0x306283fc0ca1570e1, 0x2429092a9a4a590e0, 0x2fef7eec20084a123, 0x31b78fd43fe545107, 0x33cd25ec946371178, 0x264110ea98424442a, 0x31f0815c689362101,
  0x2fe383ac54a147136, 0x30068b410061070b7, 0x22cd2f49c4a34d26c, 0x305d8024005fb6fdc, 0x323087442c22570b3, 0x2007164822058a080] : List Nat).map (expandReplayWord 5)

def c_S1 : List Nat := c_S1_0 ++ c_S1_1 ++ c_S1_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  checkSeg_sound c_B1 12 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := ([
  0x300e7ec05945925eb, 0x2fe97f43f9dfcafe4, 0x246c80a48f8e165e6, 0x30ff951441c6f90fd, 0x2fd97edbf7236f1fa, 0x2b2b13302d20305ea, 0x306b26d85989ba168, 0x31397eb3fda19f008,
  0x24fd9884f2250d027, 0x216a96f9bd84be4de, 0x28c311d455e3de6b3, 0x20414b28a492be288, 0x24489bd9a7c154273, 0x22cd2f4bf602ca5ec, 0x2fe97f43f9dfcafe4, 0x2fd67ee441ce165e6,
  0x2fd97edc03a04f139, 0x3036867c39e0fb062, 0x30087fb406e47d06b, 0x30159510e048d9014, 0x30e18c5c3820ad0ff, 0x308083fbf75fab1fa, 0x30a3855a9a4a58fef, 0x2425091a74c8031b7,
  0x31788a940c8852125, 0x2ff3928c6e20eb09b, 0x3060818909c97afe3, 0x2a6f088c57a52935c, 0x32634df8380c9e201, 0x30182f543fa29300d, 0x22c7039246c4ca0b4, 0x270812a48d45925eb,
  0x26b104da5c450117b, 0x32ab93548ca4c5189, 0x2ff229340a60b3225, 0x2fe57f43f91d97099, 0x31398073f59fd2fe7, 0x25ec8839c2cbcd027, 0x2fff7fcc0142c501f, 0x20f1001970dfc4fe1,
  0x210b146c055fe0381, 0x2ff5849c27a111056, 0x300a8514251ff0fd5, 0x30a834f82aa034ff6, 0x3232352112273929d, 0x29c821a42820f70e4, 0x301b85cc20935c522, 0x26b104dc6d60c7074,
  0x232038517ba7920d4, 0x2fdf8fea59537837e, 0x231d05a0c8c16eff2, 0x20f1883bfe5fe0fff, 0x328d80aa5c8522381, 0x20b885cc38535c522, 0x20d28dace1e0e8325, 0x29bc1bf1bd86405ef,
  0x317a086cb14df8965, 0x20b419182ddfe4fdf, 0x30177f1c0422c431d, 0x259638517b9fc500d, 0x2381083445a39a6f9, 0x26ff12c4056643254, 0x20b85bb86621c3227, 0x209c18d123a5c2325,
  0x29654de0df8dec5f0, 0x2fdf8bd043658a6fc, 0x2ff07ffc0ae09f162, 0x20c74b982b46405ef, 0x3136865c3e23d6959, 0x27552f882262571cd, 0x317a086cb14d4a6fc, 0x2fe17f12dd4366fdf,
  0x30a04b20a560f7005, 0x31ef37b17c06fe0f7, 0x30153a70a28702579, 0x309384f42220ad2c4, 0x2ff88c5bf5647b10d, 0x2fdf8fe8dfa656429, 0x25798f7c015fc2fe2, 0x32c480a9d38514381,
  0x310d849c27a111056, 0x24297fc462dfab23d, 0x221734f1a580ba5f3, 0x2fd77ed3fd20f0647, 0x317e453893e151144, 0x339c137816253b127, 0x23802fa00184d637d, 0x339d9629a94df837e,
  0x32a52f8bfc9fbf17a, 0x21e65e692622e6965, 0x25370d92dd436658f, 0x2fe38084012003162, 0x2fe2806c05e05704f, 0x308882b405600afe1, 0x2fdd7eac43612709e, 0x2fd77eb3fe1fdeff4,
  0x30a28d0c2523a6fda, 0x2ff686bc02921a26a, 0x24fc19282a21a901a, 0x314c87ac2d6258322, 0x30fe870473e1f11bf, 0x321e894c51a107136, 0x21098a8494232d3c3, 0x32c69b447962b49ae,
  0x31f285cc2ee45d34f, 0x2b17213c95e0e9123, 0x31fe996459e219132, 0x28b411e816a06e5f3, 0x226d02240f60dd0f6, 0x3089864c5744e6047, 0x2f220598e04bea006, 0x300c7fcbf880011c2,
  0x237e37e97d8b2d02a, 0x2ff27efc5ea73b2c5, 0x2e738cec3f4beb162, 0x3005849bf8a13cfe1, 0x30947fc3f5621b088, 0x20a880d3fda0150a2, 0x22688abc352194325, 0x22cb03e1d5052890c,
  0x29c821a428271307b, 0x29652f74750e16262, 0x237e19197dc9f9173, 0x31627efc5ea73b2c5, 0x25f437e97d87025f5, 0x309e7f0c15a02a6a5, 0x310d8444016126fe2, 0x2ff48514251ff0fd5,
  0x30048364006120fd6, 0x3017815c13dfc7010, 0x30f585ac4b1ff300d, 0x33248e7c3e237f14c, 0x32c0841c4da1fd0e0, 0x3150928465a787146, 0x327d26d856135c109, 0x30b99cd13642f934f,
  0x24d5261495e0e9123, 0x31678d5c4c962e427, 0x322e9634cb09bc00c, 0x3037230c7fa2190bb, 0x33ce83742fa1ec05a, 0x318d2a748de1931e6, 0x3173193c0d0639236, 0x339d9628df8bf24fc,
  0x23812fac589fbf17a, 0x3015995c015fc2fe2, 0x310d849c27a111056, 0x300a8514251ff0fd5, 0x23250544352034ff6, 0x318d19197dcdfa5f6, 0x24ad83da6f0be10e4, 0x317a9cecb146425fa,
  0x2fff815c13e2c4fdf, 0x2959063a5cc15aff0, 0x308789b432e1f11eb, 0x25fb0448b28a7112b, 0x339e1bf8c806490db, 0x31d57eb4109fe4fdf, 0x25238c6c36200b027, 0x307b4b802521c831a,
  0x3323898c372141114, 0x31241bfc7581b7328, 0x30278eabf5a084000, 0x2fff832bf860b0fe2, 0x276022ea578146ff0, 0x323d991cb121b9316, 0x23232fe920a5cf0d6, 0x23801bf9aecd4205d,
  0x20003abc5ea73b2c5, 0x3004800c589fad042, 0x31bf88a4532259161, 0x32628db43fa1b90d6, 0x3217941c6584e6433, 0x25e3891cd3e4fb11b, 0x25fe0b12c5c84e4de, 0x237f192a720006659,
  0x30807f7bfec001124, 0x2ff07ffc109fbb07f, 0x201153c07ed0d01fa, 0x24270868864024217, 0x23f043991d885210e, 0x20af32d882672a86b, 0x2201327149e3d6973, 0x242b088a178400a6e,
  0x32892120028426014, 0x339d962a720bfe4bc, 0x25f58b13fc9fbf17a, 0x23212fd0df8bf2381, 0x30657f0c03602f1d6, 0x31d57eb410a0b0fe2, 0x314a2fd8c8cbfb027, 0x3010802400400f0b6,
  0x2ff07ffbfce050fe3, 0x311b8c5498a3130d6, 0x30407fb402201506a, 0x3032855c38e3ff01a, 0x31cf980992673e5fe, 0x310782e9c2cb2d083, 0x26639804e805230e8, 0x3230859c3764d1267,
  0x24de3311802780080, 0x276b82e47f464a708, 0x2713297c99e2c4000, 0x2663001980437b268, 0x20008e1043658a325, 0x2fff7f1c0422c4ffb, 0x264923e196c830ff0, 0x31cf8f5cc052e60af,
  0x2539301165a1070cb, 0x2ff27efc5ea73a0b4, 0x2fe2806c05dfe7028, 0x300391abf662c4fe1, 0x2ecb95a97e47025f5, 0x2fd77eb41620cb1d5, 0x25fa813bf6a03301e, 0x25fb19197f63ac321,
  0x307f10ec15e16d14a, 0x20da4e417fdfdf080, 0x3063830c06e1046b0, 0x24df0aac93215904b, 0x20048131804cc4600, 0x245b90f44a628d1f9, 0x33d28f2c56a58e964, 0x22a78724da085610f,
  0x2bbe25041ee3e4746, 0x24bd43500750bc015, 0x22024d792e6140427, 0x2428005196841664e, 0x21255330456431131, 0x2510953a2d4480a68, 0x2648111191840c272, 0x213f24084f08fe51a,
  0x200b98991f463e485, 0x20008e102d22c8603, 0x25f5801bf65fff010, 0x31be37c07d4b211f8, 0x2eca1788001fa8596, 0x22ff7390bc0702301, 0x2ff17ef41785fa37f, 0x22e6791bfc6139009,
  0x2ffd173bc8dfe31ad, 0x29c876598260d0ff1, 0x2ff19c3164416a919, 0x24df17bb9c85e0f23, 0x2e73305108c9ba2f6, 0x33862c882d5232bd9, 0x2ecb304cc8de46ff1, 0x22fd26e8bd800c2da,
  0x24de211993042a37d, 0x26a407b26f089d05a, 0x260b1364c4a34306a, 0x20b54e43b289be37f, 0x30d68eabf59fbe591, 0x306a8d0c62a313027, 0x24df30607a0df826c, 0x23801662721d94e72,
  0x2ff2791bfc60912c8, 0x31be860bffe240fd5, 0x3017815c13dfc7010, 0x30057fcbf85fc500d, 0x309e8440df212c60b, 0x30e09924dba21b093, 0x31469894021ff12c0, 0x29ae084c10206b094,
  0x30b99714d5a2e70a2, 0x26f70edbfda0e900a, 0x20d18e694d8a0b1b5, 0x260d22d8c8c9e431d, 0x259105aa7209ba37d, 0x336e802bfe5fc2fdf, 0x2b1c0b8cc4a581324, 0x305c1c00b30c1c26c,
  0x2fff7ea3ff5fc112f, 0x26fe0eb405e37d0c1, 0x21f08279be03eb010, 0x32358903f85fc46f0, 0x2609991af603a5229, 0x260c73998280befee, 0x305e30693708464df, 0x30d682c41963aa37e,
  0x318a88dc6264c5027, 0x331237b876e0d500a, 0x2fe0897c17265c5ce, 0x304f8083f51fbcff2, 0x21ec860c05dfff028, 0x26f80fa9bc03e0712, 0x22cc30746f8dfc1d6, 0x24f719093da09b0f9,
  0x231b2798c749e8323, 0x30c28733f5463e4f5, 0x24f8857443e2030b1, 0x312b859c658165043, 0x32a9327019cc90535, 0x30947fc4248c8008a, 0x21da91ecb1262d29f, 0x2b1612e8df41cc6f6,
  0x305c964c9cc2c305a, 0x2fd47ef3fc9fc112f, 0x319f87dc0aa65cfe2, 0x2fe18063fe6123005, 0x232127b41361f3025, 0x24f318e93d06464f7, 0x2ff47ea8c7c9ea31b, 0x301980f3f5dfad0e6,
  0x310f880c2c6184fda, 0x33c3059410c9f10ae, 0x3125859816cb4f196, 0x32c632414d62a112b, 0x325f954c09cc9c067, 0x2ff884942ecc8008a, 0x32c498b4a7e6f5094, 0x314488646a207923d,
  0x31288bfc49e2fd0a8, 0x226b2174a6e73929d, 0x200519014dcc22006, 0x337d26fb9c8dec74f, 0x22cf88744be0b8381, 0x310c8453f51fbcff2, 0x300c7fcbf5a0cefdd, 0x306380dc20a2ad229,
  0x231d22ebfc1fff0d9, 0x30fb8153f8a3a9061, 0x219e93a424600b19f, 0x31ca0522578516b6f, 0x245b8a347e6158324, 0x2746153c39258e964, 0x24b98502ef894107b, 0x227f8e6cba20609af,
  0x31cc92a1a94906b0f, 0x33889a84c463fd12d, 0x30bb9174b19fef1fc, 0x323783743d8902572, 0x2325309153a1933ce, 0x25330c73f81700536, 0x2432880c2c4a5a18d, 0x26f63a78014640613,
  0x2fe0897c1709bee72, 0x32c99973f51fe4ffd, 0x3156914c482018ff9, 0x2fff86cc18e037082, 0x31d48308c748baff0, 0x24fc1929848a6e611, 0x22cb277439270e964, 0x20f98501bf0a7307b,
  0x312f82e1bd8642614, 0x332e7fccb25fa8fe0, 0x22cb277a59016d00c, 0x30d383d9bf0a730e4, 0x221c002a590c2a4ad, 0x31ff7f948a92e031c, 0x261604d49c86485f8, 0x305c26fb9c8dec005,
  0x2fde7ea3ff5fc112f, 0x31209648c84c28ff2, 0x30677eebfbe21908a, 0x32298063fe665cfd6, 0x30d9831c06e105156, 0x31d418e9175fe0fff, 0x295f884184e054fe2, 0x30f78d247463c8615,
  0x312d917c73620c6fd, 0x30bb87347f063e4ee, 0x312932602e21c70ac, 0x31e58ad01748c321e, 0x24248f93fde6d13d2, 0x26f64b2985cb7e649, 0x2fe0897c1709bee72, 0x2fd57ea3fc9fbcffd,
  0x232130a000a070616, 0x3067886422a2412c9, 0x32298063fe665cfd6, 0x30d9831c06e105156, 0x31d418e9175fe0fff, 0x30058cfc3ee054fe2, 0x303085041ee1c9091, 0x31cc92a48be39b106,
  0x33889a80c7c9dd12d, 0x30bb9174b1a1cd1fc, 0x205a81b9184c980b8, 0x308185f46e4902572, 0x23f88f64bd24ad237, 0x24df4b214dceaa618, 0x229583d800225f296, 0x303035206c6140b74,
  0x248016598644d91a1, 0x20b526fb9c800605b, 0x20b78099bfcde26f9, 0x3350896c7324a9067, 0x30bb9174b1a3f9388, 0x325691bc20617d1b9, 0x26f630d0fe23d92f4, 0x2fe0897c1709bee72,
  0x2fd57ef3ff6138fd4, 0x332e7eb3f5dfb5067, 0x32298904031ff32c9, 0x218e830c06e105156, 0x2ff07ff94b431a533, 0x302a7f1475063a45d, 0x2fe1848c01633f0fb, 0x200281c185a30d064,
  0x23242fc2594c2f26f, 0x261893a42ba2030b1, 0x2ff7988c3f16eb17c, 0x33891659864902572, 0x290f0324844584007, 0x245a9a847cd24607f, 0x30f685fcb1a0986ba, 0x290e30d80d44e43e6,
  0x24df4db8b280b6270, 0x308d82e0e04dff37d, 0x2065833bfc9ffb09c, 0x32c6161001e6a02c5, 0x33ce96fc3d9218078, 0x29b7165016cc38504, 0x309c7f044be0b84df, 0x332e7fcbfc9fa8ffd,
  0x32119c4c48259300c, 0x30ca80d3fda0151f3, 0x3156914bf5dfb5067, 0x2fff86cc18e037082, 0x31d48308c748baff0, 0x304c812bf86123005, 0x312393ea438c370bf, 0x317d59909ca4af367,
  0x22721f326b821725f, 0x261283a14dc8630b9, 0x261d0694e1e36a325, 0x231a7651d380ba746, 0x30348240c8970031c, 0x301a298866e042327, 0x252d0c694cc31d0ca, 0x20d2297872e36b132,
  0x318093a42b86491ca, 0x26f716198787dd382, 0x23225c00c706344df, 0x31227f93f8225f296, 0x2907034c085fed00a, 0x32df58b0985218078, 0x25370cfc34cd3c161, 0x24fc8040c94c2506a,
  0x231a58b8e04c3f1e4, 0x304826f8c921b6b80, 0x30c49994cc2663013, 0x30e48c6c05a56e2cf, 0x30257fcbf8614107b, 0x32c986342ea06100c, 0x261e4db4ef04c1120, 0x30ca80d3fda0142c3,
  0x22cb27725581a5387, 0x2bbe250448ce8c2a7, 0x210b8bea6bc973257, 0x2fdf34f8e0136c620, 0x30960744015fc2fe2, 0x332a8e8499a6b719d, 0x3038214bf56316003, 0x30db5c00c68d3e621,
  0x333081a41209be324, 0x261f92f405a56ef23, 0x301284c1880b211f8, 0x226080d1bdc3b674f, 0x3387166180e1940b5, 0x231a1c02f18c444f5, 0x304826f8c921b6b80, 0x32b7791ccc2663013,
  0x218e8df4305fff016, 0x252b0c614b431a533, 0x302180d1bdc3b6ff6, 0x260f298866e1950b4, 0x24e3297938a70e2c6, 0x25362480b349ea535, 0x231a1c0188c9c9120, 0x304826f8c921b6b80,
  0x2621791ccc2663013, 0x25330c72c5c2c269f, 0x32b72958630a5a18d, 0x21da5e3188a183016, 0x226105a40604ba6f6, 0x22c83078b1c0d6906, 0x252f2650c823944e7, 0x24eb29a93a8a624cb,
  0x22c637b1890920537, 0x232486d8c68e166fc, 0x2ff2791c0be027048, 0x31cd964c31a02d2b7, 0x26258e513b8642614, 0x24df192436d70031a, 0x3332817c8fe069048, 0x318d80b4adc59f0c4,
  0x2ff97f0c2820f70e4, 0x216134f9885fad067, 0x300c8128e00c46b17, 0x3120964c31a175030, 0x29b69de18921af079, 0x22cb036c02920c261, 0x325702d9872246ff6, 0x210b3a318762fb027,
  0x262625caef89409ae, 0x309c7f044bd37831b, 0x24e0162937dfa8ffd, 0x22cb2760b249ca2c7, 0x22c2003ccb859a4f3, 0x226b48601e2061120, 0x3048192436c702627, 0x2ffd7f93c8e05f013,
  0x307b872463602d2b7, 0x2ff97f08c6cc4d0a0, 0x30c685d40c2019025, 0x31208914b24dec624, 0x30827fb455a015229, 0x3387830c32a03701a, 0x29c931410689be625, 0x20da0000e00d60658,
  0x2b80314c1781b037f, 0x20b54b81a789ba537, 0x2000897af34700591, 0x2fe17f13b2e76e237, 0x2bd9248c9d0ec2283, 0x26590a9c3d0e121d2, 0x237e82f10d1392628, 0x2482813c1620cb1d5,
  0x269e0869374a6e62a, 0x2bcd1c0164416a970, 0x27601412e00c52fdf, 0x2434991c370d60190, 0x24dd315c2581b637d, 0x2bcd1c00b24642532, 0x30c17ea3f79fc112f, 0x2bc60edcdc237cfff,
  0x25312659a7cc4123d, 0x24c82969324a5e4ca, 0x33c7943a5c412e52b, 0x253624814d49d0ffe, 0x232486d8b24c5862a, 0x31ad05bc8fe069048, 0x26277ffc05a56efd4, 0x274829846f8b211f8,
  0x318d37807c178049d, 0x231b31342820f70e4, 0x33102698cbe575287, 0x24e726c93109ae331, 0x2ffe190123a78e31f, 0x24c929593212b20c7, 0x253126594bc99452d, 0x21c026d85f61f1388,
  0x24de0061374c56533, 0x249029b93aca6a4ea, 0x30348240c921b662d, 0x32b7167cb2e05f23f, 0x307b8724636051016, 0x21ec2c847e0c4f0a0, 0x22c63078b24c58712, 0x324f8c3c41523205b,
  0x2bbe0fc45f5ffd2a1, 0x32b582f148935e4b9, 0x313119017ee3aaecb, 0x30277ed3f5dfad218, 0x3328139144059a4f6, 0x31c126f10a97b2433, 0x32363170954e121d2, 0x32b7791ccc2069048,
  0x231c316bfc1fff016, 0x24f4164939858e4e1, 0x31209971d808ba2cd, 0x332338409521b9235, 0x30481919bf4c5e0dd, 0x24f74af8299e46ff1, 0x31c586e44522c22cd, 0x25908fc1452241016,
  0x24ce298933e70314c, 0x252b26614b499a52f, 0x24985e607a12ca0b7, 0x2b7414a8df4868754, 0x330f82114dca1105a, 0x30d17f8c122406507, 0x20ae4af829a2c20b7, 0x22cd27ba5e8180972,
  0x276a14c9d8851f114, 0x2be224daf6892f0dc, 0x31f828a448202d1c5, 0x262f8df1c483d8590, 0x2631307c2ea18c6fd, 0x2fe09cf0b18df8163, 0x260f7ffc305fbcfd4, 0x26a03190fde37c2c8,
  0x31631c00594c90960, 0x2bc99cb15a16e21c8, 0x30960828df4209270, 0x2fe09cf0b18df8633, 0x2ffb920480e182fd4, 0x31017eb3f5dfb4ff4, 0x21e7857443e1850b1, 0x3000804058cc62bcd,
  0x3399867c1f6081035, 0x30747fb406e4090fc, 0x3132810c06a0c7061, 0x33828c0438e159274, 0x2632980bfde147311, 0x319995ea2c22b9365, 0x213c91c09b47df0d0, 0x245445a88fe3eaac4,
  0x2fd47f04e7858c634, 0x2ffb920480e182fde, 0x30c2858c405facff4, 0x21e837e18ce15d10f, 0x301f2579d50930bcc, 0x30a0164183dffe162, 0x24945e3076e6e11be, 0x219e34f988247a74e,
  0x3166053a578516b6f, 0x3027898c7546fd05e, 0x229532691856ea1b1, 0x22c70b198d4170964, 0x308d29bbb28700591, 0x2fd77ed441630efde, 0x252e38907b2050fd6, 0x2ffe5e607a25426fc,
  0x24b95df07e22fb0a0, 0x31d51bf4178a449af, 0x2272288409e431131, 0x2b800c8af64867328, 0x2ff18244b3050501b, 0x2ffb920480c16f0d1, 0x310f86142c6202ff4, 0x310516318d21830ae,
  0x33128358592016635, 0x249b5f187b0e2652e, 0x229a4bd8a6656076b, 0x26bb0de198c184b8b, 0x243926f91686fa0fb, 0x2696324016cd42637, 0x2fda7fa41e0d3c6a4, 0x319995ec0f6102fd7,
  0x213c91c09b47df0d0, 0x245445a88fe3eaac4, 0x269602d89c8902638, 0x2fda8121918d3c6a4, 0x2abe0992b44252fd7, 0x248309547d558813c, 0x23ef45a88fc90a134, 0x29d349118e48a826d,
  0x245a7ef4f2c6f86ba, 0x292326f18e88724df, 0x2fde8760594c906f9, 0x30de7ea46b5ffb09c, 0x2416816c8c058a080, 0x315082ec00e1200b5, 0x200797543ae7350e8, 0x263b2624b827822c8,
  0x21653241a80df2923, 0x303c873bf51fbd0ec, 0x24de31d437a0a9062, 5263923935662414] : List Nat).map (expandReplayWord 5)

def c_S2_1 : List Nat := ([
  0x25471668241ffc908, 0x270837b1920df3277, 0x20b313d3c8e05f013, 0x20908583ff9210567, 0x25371c0c9e0a8e2cd, 0x31ad7ef3f5211a325, 0x2fd67fa3fedffb09c, 0x306b867c39e0fb062,
  0x2ff681e406e0a9399, 0x301a831c1860e9008, 0x3274899410206b021, 0x320487e46021c70ac, 0x33017fbc28e623382, 0x25685b88720d42637, 0x263b81549c1793396, 0x22cb0418b24104923,
  0x218797543ae735277, 0x20b520b40b67824df, 0x32e0801c2405863e5, 0x20b558c9370c7c4fe, 0x308d73914de5464de, 0x339a875bff5fa91ad, 0x2ff48063fe612102d, 0x32e016493f63793c1,
  0x2b2b0b2ac582bd148, 0x324737b098163816e, 0x22c629c4488df826c, 0x24ff83509c47130d3, 0x22945ba06ca0106a4, 0x22c21630b28df863f, 0x30789234df49ba646, 0x2fd57ea3ff6138fde,
  0x21719c4c48e20d0c6, 0x2272855c8466ce64d, 0x217781919682ceb32, 0x2b1937b9900830662, 0x232529b8e049bc0b5, 0x32787fdbff5fa908d, 0x302d9579370c7d016, 0x2fef8063fe604afe1,
  0x300a8913f55fbaff4, 0x215f9bac38e034ff6, 0x22c3034a4184c2b17, 0x263f16581b458e06b, 0x2b758be40fa5653bb, 0x227027fc8121f9040, 0x32878190b208050ab, 0x26410b3c844cb6591,
  0x22c816225785942c6, 0x30c4999c1205984dd, 0x3101920480de471d7, 0x32cc857443e1850b1, 0x30257f0c48202d278, 0x3389161001e018ff9, 0x2b32139484524607f, 0x20b033105dccb4167,
  0x264228925e8184972, 0x325d26e9924c8c2c7, 0x2fe17ef423464a381, 0x26fc2973f55ff7025, 0x26620bbc34d6643e9, 0x30407fc402223506a, 0x2b1932182e4c98447, 0x2f23817c04e0904de,
  0x30c2858c406481203, 0x301693c4b3215d10f, 0x2ff98cfc3ee24102d, 0x2fd57fdc24600b00c, 0x26f73204abc9b863e, 0x21608c3422a0c90b4, 0x22c7321257c14e647, 0x31561651904e10547,
  0x33889a8420a399254, 0x26400bf19382b301b, 0x31297fc42b2125063, 0x24249e947962b521e, 0x24de16413752bc644, 0x3203791c0be027048, 0x30c2858c406599240, 0x2ff980b49e215d10f,
  0x302a7f1448205b00c, 0x30b0484159d632643, 0x265a0b3c8467130e8, 0x2641812bf852e40b0, 0x20c29b3a5eca242c4, 0x26450bbacc84e4663, 0x2ff182413785904dd, 0x30b1880c902406f23,
  0x327896642ba21f0c2, 0x295e322448205b016, 0x2160962191814f316, 0x26469de098247ab16, 0x20b7809c1209bc2c8, 0x3240901bff5fa909c, 0x310196640b5fe8ffb, 0x3278857443e1850b1,
  0x2b19321c0a9fc5016, 0x30b08a443a1210567, 0x2fd77ed4031ff3120, 0x3156138900a452fd6, 0x264593a4186037082, 0x26fd20f0b0c7ca4dd, 0x226f1c31bd8a73123, 0x205d114c02a5eb122,
  0x244b810c069feeff6, 0x304826f191c33e69e, 0x31ad05bc3463af10e, 0x30c2858c406481203, 0x301693c4b3215d10f, 0x30fb8153f89fc7010, 0x300c7fcbfce05119f, 0x3090816bf59fe8ffb,
  0x24d50c0ac64c87120, 0x30e8484159c9b2183, 0x32ba9438b20c8d148, 0x337037e0fdc9ae331, 0x217d891434e711211, 0x3008971c02a0d44db, 0x265a0b3992430cff6, 0x20b0980c086035035,
  0x25128e7c6021f8972, 0x2663061452e6e497b, 0x21bb35d95c5fef268, 0x32a326f82d4592648, 0x2fd47ef4235ce4537, 0x32877eb3fd2018ff9, 0x30d3908cdc0df83f7, 0x300880541aa3e7122,
  0x30fc810c06a06aff6, 0x337213813fe301375, 0x264911c3fdd186040, 0x303482402d44e46f7, 0x31017fdc902406327, 0x32cc857443e1850b1, 0x264826f191e02d278, 0x300a8913f59fe82c9,
  0x2b170b0c602042ff6, 0x206d16381ad20c261, 0x244802e417cc382cb, 0x226c893c6862886a4, 0x20b54af1928a086fc, 0x320305bc345fe3048, 0x30c2858c405ff7240, 0x301693c4b3215d10f,
  0x2fe216499209bc647, 0x2fd67fa4095fc302a, 0x26f7324cdd61c6fd5, 0x3187875422858c61a, 0x310c5990fa4df852e, 0x30bb92fc34e2fb1fc, 0x300885cc1a935c10b, 0x30fc899410206b074,
  0x2ff7855cdca705204, 0x26622b89920c6f032, 0x26a135209c8c9647c, 0x2ff483c191cd3c6bb, 0x2ff79b93f59faefda, 0x203a13810e2429159, 0x2abf11992049808ae, 0x304805a993026b237,
  0x24de323bc8e05f013, 0x30b1880c9024072cc, 0x301693c42ba21f0c2, 0x2ffb812bf86054fe2, 0x264a1649921facff4, 0x32c4323029e62c95e, 0x261a1be839a07923d, 0x252e87544161142c6,
  0x31fc35d116a2186fc, 0x303580441aa1770d3, 0x28b502389c8c970fc, 0x224a35890c25ef25b, 0x2322326c0dc8e605b, 0x3240791c0be027048, 0x30ae887c4061630c2, 0x2fe17fcc05a4f12cc,
  0x260305a993204b00c, 0x30de843c2ce0062cc, 0x32037f044ecc21121, 0x2fd47f044f627864d, 0x265027cc13602913b, 0x26bb3581a8400a05d, 0x3008835c33227a165, 0x3262850bfedfed0cf,
  0x2b740d92db833f189, 0x30e34b28a492be288, 0x26bb164194488f204, 0x33a391e137d246381, 0x2ffd84e3f52198537, 0x208086f41520c4fde, 0x30a17eabfee4602c5, 0x31cc9264bce46afd6,
  0x31a99cd9bfc86d12d, 0x3263884c7b64271ba, 0x2fe3815c0360eb1a2, 0x30b783047c2449049, 0x314b83d49663e3118, 0x205a81b9941ff1092, 0x238132915060dd159, 0x33a48b6137d2469d3,
  0x316d89e3f79fa8fe0, 0x300381b406e0fb000, 0x2fdd83fc201fdeffb, 0x301489dbf5a142fd5, 0x30308129bde23a42f, 0x328616419464bf125, 0x23f718e939a5753c8, 0x31478d4c6d235070b,
  0x31a286747b645f10c, 0x32248174256056ff0, 0x32598f8c1ca6d91f0, 0x24488544ca204f377, 0x2b800c899348c2272, 0x22804b282e09085d5, 0x200530ac2b2458971, 0x2425091c0c94d252c,
  0x2a6010ec5e0852125, 0x24bd215848a4a31b8, 0x23802c89ac4ca73cd, 0x22cc91e137c58c9d3, 0x3312835bc8dfe2006, 0x21d283e9bdc3b70cf, 0x31c11bf836e0c4709, 0x324f4e5900660d015,
  0x26540f09c2ca730ce, 0x21654e98e00d609cb, 0x30a181b4330a6e006, 0x30f11bf4178802fd6, 0x24627fbcc46263065, 0x2b690e126c4204699, 0x265524e1d2453b1a2, 0x33a48b6137d2469d3,
  0x313c86f3f51fbcfe0, 0x2fd57fdc00e00116d, 0x25908fc194a02913b, 0x30079669950d62653, 0x30729b625ca4f338d, 0x265682f03b86fe0f0, 0x2fe09d245b09be923, 0x30008b6c4f1fa8fde,
  0x316832ac052277003, 0x30a9845a5ea19b006, 0x237f07f0df41f936d, 0x2712138413966417a, 0x24df1c09a60cae100, 0x2b690e14330a6f23c, 0x26f113a1d2453b379, 0x26b032c12d63db135,
  0x33573894e94df805d, 0x2ffd84e409230a4df, 0x30d748689aa343189, 0x206a5878ffe24709f, 0x269e1f746a23fc906, 0x27129d28174cb2162, 0x25379d1c8f09bf357, 0x309b8933ff61390cc,
  0x29af25d42a6062ff3, 0x305483140c206d2e8, 0x2fd57eebfee03707d, 0x2fd780f4065fb50a1, 0x31c15c00644d60658, 0x32978564c192e2280, 0x3187875456058c417, 0x3109917ccb23751b4,
  0x227228841d654f1fe, 0x2fe324084f08fe13b, 0x30608ba4c4c8fa31f, 0x311a8bb41e8c9a13f, 0x33573890e04cb4489, 0x2fde7f014de2d84df, 0x300380045b6278fd4, 0x242f80a44edfad0a1,
  0x2ff384dc498def11d, 0x265934c195e6db08b, 0x254183745640b5037, 0x276a4e9816cd7665b, 0x30a186644f42ca380, 0x297b14c45657141bc, 0x22473318309152541, 0x2b690e10df41f6699,
  0x29b10811d2453b05a, 0x29d31be997096b135, 0x2fd57fdc33064a165, 0x30ce32d83b9396401, 0x265d1463fc12e60af, 0x2fd47f04e922d84df, 0x303680045b6278fde, 0x313b7eb4286007062,
  0x22c9041248ccad014, 0x31f832d4b94596083, 0x276b24daf8c3d8590, 0x26ba22d0df4cb92b0, 0x30d6898816ccb705a, 0x276a1c01978a2b027, 0x30cc89e8594d769d3, 0x30a183140d86fa65c,
  0x313102d996e0b4fd6, 0x276a32f945604f0d6, 0x313d059ca80d769d3, 0x2b8a0de3f79fa90cc, 0x2ffb83140da03707d, 0x2fd6850bf55fbafef, 0x265e33183092f6298, 0x3125818415204a380,
  0x24dd0bb93542e90ba, 0x32ba26d13f459052f, 0x218458f8560e163f7, 0x26ff12cc51e352b19, 0x321386747b4df227a, 0x3075931bfc2345109, 0x2fe3806c0ba12b02b, 0x30498394db23e1224,
  0x311892cc7c616f060, 0x30278494dde29707a, 0x287310c9ac0ca0ff8, 0x20265c0064550621a, 0x297114010a423e219, 0x3129856085c7f3304, 0x22c933000163cb15a, 0x32a04bd8e040ba970,
  0x2ffd7ef433064513d, 0x3334854c0c206d0ac, 0x2ffb80441ae0e9399, 0x2fd77ed4285faafdd, 0x31471398e34e163f7, 0x30e283940b9fe10ce, 0x32ab8a32590c2aff8, 0x25105b38a9a1f92c7,
  0x205d4b8198439a696, 0x318595025ec702713, 0x2fd47ef433064513d, 0x30ba81840da4610b3, 0x3334854c1520c5125, 0x2ffb7fb433e01106b, 0x22c93304285faafdd, 0x31cc9260b28a5b235,
  0x31a998a1bfc86d12d, 0x3263884c7b64271ba, 0x2fe3815c0360eb1a2, 0x31f188c4182449049, 0x2ff858c061a12507a, 0x30944b21854c9850e, 0x2461912c3f253f2ab, 0x271302e998833e69e,
  0x313d8c2ca812f73a5, 0x2fd47febf7a198322, 0x305483142ea061036, 0x3008835c1d27330a9, 0x2fdd7f7bfee03707d, 0x326b4b81986142fd5, 0x22cb2cbc9d0cb0099, 0x25398a44d6636d189,
  0x3217941add036470b, 0x2485096120c2553c5, 0x2696292a594525147, 0x2ff05b307364090ce, 0x263f069c0b92ae2a6, 0x32ec8953fe21c5072, 0x20059c1c56e28b12e, 0x316c35da74c702663,
  0x313b7ea3f79fc13a4, 0x30008b6c4f2007014, 0x297a866997c9be65d, 0x242f7eb42860c5036, 0x303082a4094def11d, 0x303733148c21750b3, 0x224745495062b205a, 0x274914eada4384699,
  0x312b3784cbc96b135, 0x2664296ca2c592088, 0x2fe09d245b0d769d3, 0x306280045b6278fd4, 0x265c80a44edfaaffb, 0x30d61bf43f4cc637d, 0x26b30782f6a59a654, 0x2665146ae0c34eff0,
  0x318526f1aecd6605b, 0x30197ed3ff5fa9024, 0x30f38264ab1faf01e, 0x322d85fcda88fa140, 0x22ca2154c4c4e43e6, 0x22cb3330e3a629174, 0x2fd49829378cc6712, 0x2b331384c51244083,
  0x24dd32c0b18cce178, 0x323c331ce94e242ca, 0x2ffd84e3f521993a3, 0x208249189c1664178, 0x2fdd7fdc0c206c2c9, 0x30ce8a39c2ca72fd5, 0x2ff887141ca05cff0, 0x218a58e05c628d1f9,
  0x24dd32c19a07feb0e, 0x3185950198e74a712, 0x2ffd84e3f52198325, 0x29231382cc82f11ad, 0x30361659998592082, 0x26677eebfee121030, 0x30ea8ac24640b62c6, 0x24d927f46ea369297,
  0x26490c34425632549, 0x26691503f8e603075, 0x32a0331ce94e244dd, 0x2ffd84e433064b185, 0x303081b4ba135e4ba, 0x2fdd7f7bfee0a9062, 0x29231382cc82f0fd5, 0x215332c19a0592082,
  0x22c620bca5e60cb28, 0x31ba8da461e1d5158, 0x218a88499342e332c, 0x307a8303f8e0ea63f, 0x312e97644a9ff111a, 0x266a002ce0e2b7145, 0x2272389198c58e381, 0x232529b934a479212,
  0x20c28dd43a9fa90cc, 0x30cf80441ae66897a, 0x2ffb81b406e0faff6, 0x31267eabf75facff4, 0x309b8849bfc7cf030, 0x2ff383ac84c9b45b6, 0x308b7f1c98d62217d, 0x30b78304034de2274,
  0x307a89841263db36d, 0x302b88d446234514b, 0x329f92cc2523e0ff8, 0x21b2352192e301225, 0x297030aa594524b74, 0x205a81b99424e926b, 0x22c733595060dd159, 0x2fe08b64848e24663,
  0x2ff47fdbf79fa8ffd, 0x30ae887c30a163101, 0x30008b6c52237913c, 0x310580a44ee121003, 0x2be30f616423f066a, 0x237d32e4ac0ed649b, 0x238033610e4d7665f, 0x2fde7f045b09bc712,
  0x310f86142c6202fd4, 0x300380045b62790ae, 0x2be30f6430602913b, 0x237d32e4ac0ed649b, 0x266d07ec168d7665f, 0x27083770b18e142c8, 0x33327f8c616424381, 0x22c31f2c6b459f0c4,
  0x24db2dac2423793c1, 0x24d6006448c9b24fe, 0x266e13eac38313257, 0x2fde7f045b2424712, 0x30c2858c406378fd4, 0x30008b6c4f215d10f, 0x300383140d935e4ba, 0x266c4db90be02913b,
  0x303082a449a078380, 0x30317f9c26e7832e8, 0x270b29c8b1ccd70a9, 0x24fd491020859066d, 0x266f0bb2ccc4e04da, 0x304c8121accd4205b, 0x26f81c099c0b2903d, 0x231c3851bc0dfc6f6,
  0x25378c2ca804e4713, 0x30749ccbfca198325, 0x2fda7fa3fee01106b, 0x2fd583fc201facfd7, 0x30ce884c84e3db147, 0x302b7f841d64c71a2, 0x32248174255fc700d, 0x30729b642de0c1049,
  0x307a88c47c46460c8, 0x305f337bfe212514b, 0x266306125eccc405c, 0x202654188690e6219, 0x242b09010a423e219, 0x2a6c08d9098015304, 0x2227326084d4bc127, 0x32ab963a5908b663e,
  0x25109c143f16ce2a6, 0x316c99a9aed7b4671, 0x316d89e3f522c6b83, 0x276324bc052277000, 0x232305725cc51d1fa, 0x20ed4e99990cb60b0, 0x238033942581fc37d, 0x26a15c1c5b24b0713,
  0x30037ea3f7a2c73a6, 0x30008b6c4f21bd0b3, 0x306283ec33e06d06b, 0x30c17eabf7602913b, 0x331237b876ce121d2, 0x308b4bd433600c1ed, 0x276280399c66db0a9, 0x2597839473605d1be,
  0x26b03283fe21c4659, 0x305e07a8dfc1b71f9, 0x32a0389ce94e16673, 0x2fde8b1ccda35810b, 0x305483140c206cfd4, 0x252f8e6c2d21bd0b3, 0x297a0611964b2e662, 0x209819119892e2099,
  0x265b26f1c4ccc6674, 0x33368d6042c2cb3a5, 0x297a061001e4d33a7, 0x20a67fc0c88cc50e2, 0x3204871a59416e95f, 0x270a26f1c4ccea447, 0x33368d6042c2cb3a5, 0x2fd47fe82de0273a7,
  0x30728173fc219d147, 0x303618e917603707d, 0x3125850c1520c5030, 0x266333a13542e90ba, 0x32ba16414bc9ba177, 0x31a926d13f44e638d, 0x225958c861163e158, 0x26763381be44f46ff,
  0x33369d08e04e144de, 0x313b791c0be0273a7, 0x313c37bc47485f014, 0x271333ac00e00116d, 0x2663334c4989b866e, 0x267714b3fce4cf09b, 0x33a799b4e8470270a, 0x30008b6c4f1e46ff1,
  0x30ce8a3bf5602913b, 0x24de33b41ca05cff0, 0x20b74af829864465d, 0x3204871a5e8180965, 0x2678244c38a1570a9, 0x30139d3ccda742381, 0x30008b6c4f1e4702f, 0x30034db90be02913b,
  0x26f92cb1c28cef03c, 0x31308303f8e0eb109, 0x266e38999cc9be65d, 0x309b33199a624c4dc, 0x270b33c8a59fe7267, 0x2fde8b1ce9a2d9258, 0x31f833c4052276fd4, 0x30060f69c48cd8590,
  0x30a9818cdb571526c, 0x3312835c0022db13c, 0x307d37b876e19f0ba, 0x2bda0f1400ce121d2, 0x21f57f84734df2596, 0x327084a9964b2ebc9, 0x31ea35099c92e2099, 0x30154e999906fe105,
  0x33a68b64960cf40fc, 0x30008b6c4f1fa9163, 0x301489d96423f0678, 0x30060f69c48cd8fd5, 0x336d854c22d2f50cd, 0x31fa5ed8784e16679, 0x20ef35986a1706671, 0x20fc4e990046f9096,
  0x2ff19d3ccda74267b, 0x267889e44ee142f23, 0x307d80045b6028381, 0x232232e9378cf501b, 0x327432c02664d7161, 0x210b1be99f264c456, 0x2be28b41972798165, 0x2296933bfcccc60fc,
  0x23800b2842ced467d, 0x237e82f19f000113d, 0x267e32f41965611aa, 0x200089e8e002ca10b, 0x305e33e3f55ff7062, 0x2b8a93619f61ac37e, 0x32cd32a27481fd36d, 0x21a77f81acc1e0bda,
  0x23800b299fc51ab83, 0x2fd6850bfec00113d, 0x301b9ccc1ae19f07d, 0x2ffc33f41d2010ff6, 0x302180d418e0c210c, 0x30ac93a44ca081035, 0x338290243f23010e3, 0x2632980bfde147311,
  0x31241be9a00c6e6a0, 0x2ffb802bf85fc53cc, 0x309e8444436126fd5, 0x33168514a7e128ff8, 0x339e3239a0492b00a, 0x2fd67fa3fee798163, 0x30278ea8dfa0bc680, 0x3005832bf860b0fe2,
  0x2fd780f4065fb50d8, 0x262091ecb1262d29f, 0x31278bf42a228869f, 0x226b2174a7625117f, 0x2484341001a53739c, 0x26bb3508174d3c272, 0x317f89442a20486a7, 0x30197ed45fa24f144,
  0x329b13590b9faf01e, 0x339e34f09c8d06006, 0x237e82f1a02798163, 0x2fd682c3f89fe8ffb, 0x2482832bf8604f1d5, 0x306380dc20a62a6b0, 0x317e893c5123a90ac, 0x3005878bfe4c8e681,
  0x25517eabf763ad0d8, 0x28cb2a09a908908a8, 0x30088352b6848d18a, 0x30a30029856409040, 0x2ac10a51210d05032, 0x223b45809315a6475, 0x339e34f1a10b288c2, 0x2647340bfca798163,
  0x305e3403f59fe8ffb, 0x30587f1409e3aa37e, 0x26b0241475a0cafe1, 0x301b841475262b0a8, 0x325b1391a0e159063, 0x325656009309085d5, 0x24614b2116cc9852b, 0x24ad83dc62a1c86a4,
  0x23250858b20cb0685, 0x29b78b70dfe1b6005, 0x2ff38144dc5fa8fdf, 0x30957f83ffe1bb08b, 0x30fe8a4c03602f0cb, 0x31f94b88265fbb0aa, 0x2ac409fa590c2b146, 0x26a4120aad829b2c7,
  0x29ae0854628d2c250, 0x245c83a402217306a, 0x26ee242ad9c54c6fd, 0x26b13840b34d0c1ce, 0x304d05bc345fe2659, 0x2253972470523005f, 0x316e1bf842cd0f018, 0x2fde7febfc9fbe9b7,
  0x30aa34f039e35afd4, 6799103115792341] : List Nat).map (expandReplayWord 5)

def c_S2_2 : List Nat := ([
  0x2ff07ffbfce05102b, 0x3149824cdc601b017, 0x3224845c0c605d095, 0x30fe85342e216f060, 0x30dd82ac11a1910cb, 0x311837b94021cd083, 0x309285a41ea3e30a9, 0x209a32c1a16128ff8,
  0x26b01152b40258970, 0x304b935c06e105315, 0x24d38f11a1a50b181, 0x2ffe1631108166596, 0x329887a422a3ed353, 0x26880064a063572b6, 0x316e1bf843464a659, 0x2ad009625c0134fdf,
  0x331586e1ac0455114, 0x210d1929ac4d124a1, 0x26593443f7e2dc37f, 0x30657f0c1115a212b, 0x2fda7fa42aa1e2ff9, 0x28c0115cc55faafd7, 0x227101789bc05d082, 0x238106e412e0c301b,
  0x21343239a04d3c684, 0x226b01ba2b846cabf, 0x203e8c109b271c03b, 0x223b56d091a6b48c3, 0x200323a9a5849ead2, 0x314685cbfe135c10a, 0x23253450a9e58f074, 0x2fdf8b70dfc21a322,
  0x30f287dc161fc51d6, 0x30aa878bfe60cafe1, 0x30807f7bf5dfb4ff4, 0x26593443f55fbb07f, 0x32623589a252e2099, 0x20308c5446e36d189, 0x30087fb41aa014273, 0x2615902438e08101a,
  0x252c851aafc268005, 0x214a45708da064a69, 0x24290929094246ac1, 0x242645809304de039, 0x28a9028a30cb28270, 0x213855c09255a423b, 0x2a6010ec5e23d865a, 0x24bd215848a4a31b8,
  0x237f0868c88d173cd, 0x2fe28224759fbf16e, 0x30d8802c3ca1f7058, 0x23253453f55fe90aa, 0x313185041ee1c918d, 0x264d09fcc5654f328, 0x20dc825c186037082, 0x33169d40c80bf6381,
  0x30a834f988247b2c4, 0x28b701ac8b04e4448, 0x2231855c96d152052, 0x2ac01262ae0492ac6, 0x23f892b47b25e9032, 0x26b334c800c4e268c, 0x30807f7c2a800116e, 0x20514618101fbb07f,
  0x2ab8124ab484768a9, 0x220a8bc47b0cb4138, 0x32518dc298043aa7a, 0x2122214846084a116, 0x2003346cf3497a42b, 0x26bb34c9a85180272, 0x2ff485500022dc6b3, 0x24261389a31faefda,
  0x28b102a232c09626e, 0x214356009315b4246, 0x20b434711f24ac662, 0x30138921bc4df22cc, 0x312b82ec00e0880b7, 0x268f3010b241110b0, 0x2fd47efc5b86fe10d, 0x2fe187943ee0b0fe2,
  0x2ff485543c5ff3065, 0x2fe38083f55fbafd6, 0x2322345c11205704f, 0x31148a643d616b161, 0x313686e435a39f0f8, 0x33598db46264c5083, 0x32fa8c5446c4e6433, 0x30218043fda0d500a,
  0x3026346c166053035, 0x22cd243451a3f2004, 0x210a34b094156c14d, 0x31678991d1e311380, 0x22c8241c19016868e, 0x2fdf8b70dfcd2006c, 0x2fe38083f56154ff2, 0x30177f83ffdfe7028,
  0x30490854080d1f00d, 0x29b7343c18206302e, 0x3055823432214d0b8, 0x30a983942a21cd2e7, 0x242987148b20f5118, 0x26a53269bf0d23038, 0x269f37b1bfe48c6f9, 0x30b4791c0be026641,
  0x22cd2430b2ca750ba, 0x29b63529934d24539, 0x2fe27f93f7c21669f, 0x30257f09be272e620, 0x303c848c016018ff9, 0x2ff07ffc89205704f, 0x3049806c05e19102e, 0x2ff3814429a08d0b8,
  0x308b8f8c39a0ab031, 0x21a3298869212b260, 0x245b299865229252d, 0x25cd4de4eecd22964, 0x21b280442ba0d4539, 0x269729c1a4c524b74, 0x26bb3239a7d36c957, 0x2fd47ef3fc9fbe10b,
  0x303c1c01881ffb09c, 0x2ff07ffc2d2018ff9, 0x3049806c05e19102e, 0x2ff3814429a08d0b8, 0x3260845c39a0ab031, 0x252d0d194c4349095, 0x30ae7f094cc329149, 0x2b660e6c4f0168664,
  0x31863a30a9a115064, 0x31bc5df12823572b6, 0x328c4d792e458641f, 0x264c34a09fa30f2e8, 0x2ff27efc5b82169b6, 0x30aa7f13f79fa8ffd, 0x2ff07ffc181fc7010, 0x3049806c05e19102e,
  0x2ff3814429a08d0b8, 0x30a983d439a0ab031, 0x2ff887141c9fab118, 0x269e11aaaf826b094, 0x300c7fc9be272e620, 0x21448e3c0f2123005, 0x2ad209c9ae848aada, 0x2fdd7fa3fbc6fe690,
  0x327256284f92ca0b8, 0x2ad023a25c0c2b12a, 0x26b0115456e28b12e, 0x263e1132138055289, 0x26961282ad829b2c7, 0x24795b78680a70693, 0x26868c094dc33e709, 0x31c105994fa3a62cd,
  0x210b4db1a544aaffe, 0x30108553fc9fbf16e, 0x302e7f83ffe0c0fe3, 0x30b8824c03602f0c8, 0x30317f9c0a214d046, 0x3118854c1ea1cd055, 0x30947fc438a0e4fd5, 0x269434f08d557c135,
  0x26a53492b1027e64c, 0x2fdf8b7042cd2c241, 0x26907ea3f79ffaff2, 0x30107eabfd215437f, 0x2ff07ffbfce050fe3, 0x302e84ac12601b017, 0x30a685c42de0c1031, 0x3072873415608d0c8,
  0x2ff887141ea2310a9, 0x269e11aaaf826b094, 0x26f72802f1e130695, 0x3083865963c3b3371, 0x31d329b867d6de1a0, 0x2596059410c4c125e, 0x2697037a41c4bc2cc, 0x2ffd7efc5b8d3e9b7,
  0x26961bf9a41fe4fde, 0x21a099594e22deffc, 0x2ff485514dc33eb6f, 0x30057f9c0a1fc7010, 0x21d97fb0e041d300a, 0x30888e9c06a02a58f, 0x30d4323039464a680, 0x226056304be4bd0ca,
  0x225e8019a984600b5, 0x22c6301467a3dc907, 0x32218dd4b961d5105, 0x31309b9cc865e3116, 0x2fdf8b71a7cd30523, 0x26907ea3f79ffaff2, 0x25388b7bff0d2c37f, 0x2fef8552dbc34132b,
  0x2fe17f13f55fbaff4, 0x269729b867e00aff9, 0x30918e38e00c409b7, 0x323a8b4c0aa04b00c, 0x325e85d46061691d3, 0x20b28218980598539, 0x225e327113cc90535, 0x33089bc42ce10e907,
  0x248989c00148532a9, 0x20b337c9bfc702699, 0x2fdf7390434c8c2cd, 0x31ee48381ba6ed05d, 0x2fe17eabf75fdf044, 0x30878b4c096018ff9, 0x25918194c2000a450, 0x22cd0599be4c9e69a,
  0x337682ebf51fbf16e, 0x322c8541a7cd3104d, 0x237f3480431ff8696, 0x2ac6097bf85fab0aa, 0x215c35308c121c068, 0x30fd34c9bf84b4b1e, 0x24297fc427a21a37c, 0x237e16682ccc9c69b,
  0x20671be83800009bf, 0x20e237f896209c90f, 0x2fdf8b70b3416669c, 0x269091642a0d3e698, 0x2fe17f13f5615437f, 0x26f934d1938d37005, 0x310d8498df21fa106, 0x237d34e90a5ff109e,
  0x2fe27eabf7dce4646, 0x3088886c24e00afe1, 0x305088810a5ff109e, 0x2ff97f082de1a2ff1, 0x237f3483fd2155005, 0x332b29c45bdff8696, 0x269d91642a0d3e698, 0x3025806424470105e,
  0x253985d4606475169, 0x20b480c1a709bd37e, 0x2515917ce6e20d0f4, 0x227226f82d421a69f, 0x3044000414259ceca, 0x310c883422a47532b, 0x26460859a8089122f, 0x2e739be0821fe4fdf,
  0x2fff7f9c0a1fc7010, 0x302e824c03602eff0, 0x30c885342e20c1031, 0x30a9839439a0ab046, 0x3038214c38a0f5118, 0x2ff18284b38c8c6a1, 0x2fe18153f8816f0d1, 0x3091802c031ff3025,
  0x26a0765c1ce6f8208, 0x316999594e22deffc, 0x337e29cc2ea30323a, 0x269f05a4060d324de, 0x339b46000c21e8272, 0x248435d9a84d44229, 0x20003539a79d9405d, 0x26a32eac2a04e4682,
  0x30138284b39d9410d, 0x2fe23231a85e4702f, 0x300c7fcc095fc302a, 0x332b8224442123005, 0x258085d4606475169, 0x304d8018b30a720b5, 0x26a621ac54224b37a, 0x26a288642ee4bf1a8,
  0x2e7234f1a9cd766a4, 0x320293ac0d20a12ce, 0x339c8544441fe80b7, 0x28a82a8c49e2fd144, 0x31283521121196541, 0x30107f7bf75fab17f, 0x30600854080d46fe3, 0x301782ac0c5fe7028,
  0x2ff07ffc2e209300d, 0x30e6864429a08d02e, 0x308b7fc44e20e507a, 0x30b7296868e12b260, 0x31c78153f8a03d019, 0x21c856d0918d426a2, 0x31d329c10ee6d4537, 0x212a8a7468490400b,
  0x26b011502cc4f4ad0, 0x225537e09b2382ffe, 0x297123ca594b9a708, 9749] : List Nat).map (expandReplayWord 5)

def c_S2 : List Nat := c_S2_0 ++ c_S2_1 ++ c_S2_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → EntriesSat a c_B3 :=
  checkSeg_sound c_B2 12 c_S2 c_B3 (by decide +kernel)

def c_S3_0 : List Nat := ([
  0x32ce7391a78d746a5, 0x2327998c80a21d050, 0x24489ce42a2220ff4, 0x31278a245fe2506a4, 0x30107f7bf75fab17e, 0x30600854080d46fe3, 0x301782ac0c5fe7028, 0x2ff07ffc2e209300d,
  0x30e6864429a08d02e, 0x308b7fc44e20e507a, 0x2fda296868e12b260, 0x30257f0bf5e03d019, 0x2adb12294dc3771c7, 0x24830a1474ca7043b, 0x226f23f002e41f1a1, 0x20067ff09bc97e0b3,
  0x22171be9bf04d826a, 0x25cd10c8e0042a37a, 0x201f8ff884800a965, 0x26491359a9842485c, 0x2484739196ccc664f, 0x313810dc1f20af269, 0x22171bebf69fe8ff8, 0x286b8f40e0042a37a,
  0x2a7a106cc10424005, 0x221221484610b801f, 0x232018f4b448b064c, 0x25007f943b021631a, 0x264d1369aa01d26f7, 0x2e7232d998cc9e649, 0x221b83e415e4d2484, 0x237e7ed3fd1ff1138,
  0x3304435c7a0702217, 0x211853d0834850458, 0x210b4db19344e26a9, 0x204645700e8001050, 0x26a41201a784688b4, 0x2e7232689c8d54692, 0x2ff4193c0d20a12ce, 0x300d80b842a0406a3,
  0x302e7f83ffe171049, 0x3055818bfce051046, 0x30a688809c4d532d1, 0x3118854c1ca1cd0c8, 0x26a883d4181fc7010, 0x2fd77ed09acd4c26d, 0x28b6019a2d08a90c7, 0x269235308bcd48240,
  0x31ae3521ae8d4a69f, 0x301e80c8000908eca, 0x2481190cbdc8fa31f, 0x242b23f9ab0017313, 0x200024239c84d4215, 0x24bf7ebbf6a35cff4, 0x33cf1bd89c463826f, 0x32ce739120c4de6ad,
  0x224556d0508001050, 0x28b6019aafc2666ba, 0x223635308bd15e039, 0x2e722419ab8d4869f, 0x320293ac0d20a12ce, 0x2fef7eebf560fe0b7, 0x3020351bfd1fc7010, 0x30317f9c0a20c010a,
  0x30b8824c03602f055, 0x30a682340b9fe0fff, 0x313883941ea1cd0c8, 0x264d35546ba220ff8, 0x312a213846d4da213, 0x242908e420260915b, 0x3272944c4ba28b35c, 0x26a688c42a52e009a,
  0x21a384ac98211626b, 0x2fda8f840ae09e52d, 0x212a8e3c67e1f6fd7, 0x226d1be2ae428cad0, 0x22708779ab4d6022a, 0x21c234c8925152051, 0x24798e994e0876537, 0x20b512acde6382709,
  0x26f658b9abe030274, 0x2fd47ef3f7c702647, 0x22cc2fa82ca086260, 0x332535801bd20e25e, 0x26a1791bfc60a12ce, 0x210a8101a8dfe8646, 0x2fff85c412601b017, 0x2ff3814411a05cff0,
  0x26af81e4b460ab031, 0x3091802c095fc2b17, 0x304d892cf0c5985f5, 0x26b1352443258d25f, 0x248623d11f8904abe, 0x200b89445fc000484, 0x30348284b39ce46b2, 0x2fde7ea3ff6138327,
  0x302a7f11918d431ad, 0x2fe38084442018ff9, 0x30177f83ffdfe7028, 0x2ff483fbf75fab00d, 0x26a380cc079fdf080, 0x30318174124215020, 0x3046864429a171060, 0x3118854c1ca1cd055,
  0x226b3533fe227107a, 0x26aa8d742d20792d1, 0x312e536884e25464d, 0x211c213846e2b7145, 0x26ac9ae4c12512429, 0x2b17357920cd5c47f, 0x26b08d5ca609aa15d, 0x319e8c34190169018,
  0x269e11aaaf8d63090, 0x22c69c50f963792b6, 0x24da00647f23ed0ea, 0x2fdf192042cd66184, 0x2ff07ffbfce050ff2, 0x3031817412601b017, 0x3055823432214d0b8, 0x205d0b1cb38d6848e,
  0x264635082de1a2ff1, 0x22f81668bd5ce46b2, 0x26b305a4060bea325, 0x316999594e22deffc, 0x26f70869ad4b0123a, 0x32052bcc111fbe381, 0x2fe38084440001050, 0x30177f9c0a205704f,
  0x26b4802bf85fc500d, 0x3058832c361d972b5, 0x26f6074c02a2372d2, 0x26b30854080d6aff6, 0x210b4db1adc88c324, 0x314a359c440001050, 0x2fd77ed46b9d97073, 0x302883940b9fe0fff,
  0x300d80bc2a6062ff3, 0x30607f1c042231049, 0x264635009acd4d07a, 0x20e634f9881fc5205, 0x317e82d42a228837d, 0x30c782c44a22ff127, 0x2abe13709c0d7042b, 0x265b331993cc926bb,
  0x20079348174908e72, 0x2fda8d73fd1ff10e2, 0x226b3533f5e03d019, 0x319b7eec1fe100fef, 0x22191c0885c6fd182, 0x330456d0918c9a6a8, 0x312e9b529b442712a, 0x26b1214847084e11b,
  0x26b91be4d72512482, 0x264935d9a64d42abe, 0x2484739196ccc664f, 0x301e80cbfd000005d, 0x227035c4a6e25117f, 0x224923f8c71152051, 0x26ba0a31208d62ab8, 0x26f63859be4d3e0b3,
  0x337e2cb3c8dfe2647, 0x26bb12f497a6f44de, 0x26f637fc918df269f, 0x30d18ebc312666647, 0x301835d42d235a0b7, 0x24d50aec1921140b4, 0x319e8c34ada357298, 0x328c8480b0c7b11bc,
  0x24da00647f23ed0ea, 0x237d5c09964d78184, 0x209a1921acdfbe10b, 0x276014027201b2970, 0x30348284818925082, 0x311090282de405275, 0x2fff7f9c0a1fc7010, 0x3149824c03602eff0,
  0x3060845c0c605d095, 0x23243599918d410b7, 0x30727fdc15608d0b8, 0x2fdd7eac1ea2310a9, 0x2fd71359a9a1c4ff4, 0x2ff88d73f6a03301e, 0x26f72804dc536c6b7, 0x26bb841c3761970fe,
  0x30a88a20dfc1ce69f, 0x31278bf4054d48448, 0x247f25fc31e25117f, 0x21c82411ac4d4242b, 0x2ad0095163c3e8537, 0x314e8e09ac04551d3, 0x270812a82d203027a, 0x20d88fc9964d7917b,
  0x24999b71d50a329c9, 0x264d3789be4d4a6be, 0x31241bf3b2936ebcc, 0x30447febfc9e46ff1, 0x258f0f3416606b008, 0x31d31669218a6e1b2, 0x29c835f946416868e, 0x2ff590300020a037e,
  0x30a29d5415a02b205, 0x311086a4069fed00a, 0x26807ebbf6a35cff4, 0x31b77fcc279fc2325, 0x3044849bf8a111005, 0x336e815c13dfc7010, 0x26a88204b02011324, 0x30f585a8c88bf026d,
  0x26be841c4da39f0f8, 0x227102322d44806a5, 0x232781a41424f4454, 0x305680ac815feb206, 0x300a8514ea864a680, 0x26bf8654352034ff6, 0x301b8c6c20a3a89c8, 0x30a086cc1ee0c70e4,
  0x295606926b8a45387, 0x26c12501d1854f0b9, 0x2ff590300020a037d, 0x30d8802c195fc327a, 0x32d282c3f8a221042, 0x30ca80d3fda01511b, 0x2fd780f4065fb51ae, 0x2ff9902c3ca1f71d6,
  0x31b78444436127056, 0x2fdd7ea8c94d0109e, 0x2abe35c89acd4cfef, 0x247f0988c88bf6ff8, 0x332486b4530906133, 0x31299604d6636d0e0, 0x31e58ad4f1642f21e, 0x31f2240002e6d13d2,
  0x30ef1bfc7d4850458, 0x26a57390c90c9a6c2, 0x2ff59033c8dfe3050, 0x31d693d3f8e021044, 0x304286c40160cafe1, 0x311b9694161fc5110, 0x32058654069fed00a, 0x30838e7c3d46445fb,
  0x313687c42d605704f, 0x305981ac0220d518a, 0x258d26dbf686fa6c1, 0x268e1669218a6a1b0, 0x217188313706e40b4, 0x26ff3789be416a6c3, 0x26f635289a84d86fc, 0x308a7ea40904e469f,
  0x30d78f74ada0f3064, 0x25e332014da05b09f, 0x2e721921b10a742ca, 0x2f23817c04e0a06b0, 0x327a8223fd640cfd5, 0x3008835462a313042, 0x328390bc6da0b3035, 0x311086c40160cafe1,
  0x300a88dcb4a0b0fe2, 0x30ca80d40a6042ff6, 0x2fe380848163ad1ae, 0x25fb806c05e05704f, 0x31bf87ac2d6258322, 0x308389b43fa39f0f8, 0x20b28219b0cc9a6c2, 0x305d895c65859868e,
  0x264004519380cf04d, 0x290712f424a4bd376, 0x20b4362911e6f0ff8, 0x30138921920df26f1, 0x305d1661a3a0060b7, 0x264837c9bc4d8c090, 0x2f2399840d20a06b0, 0x33598d7444208527a,
  0x33c5941c6d890612a, 0x33800851a58a4b217, 0x30447fac818e8f188, 0x303580441aa315189, 0x30d8802c195fc3059, 0x300a88dcb4a0b0fe2, 0x300d80bc0a6042ff6, 0x307983242281686c5,
  0x30d78f74ad8dfe6c3, 0x2b1f12daddc33109f, 0x264e27d8b28bc702d, 0x2e7236390809ba15a, 0x2ff590300020a09c8, 0x30d68d7444208527a, 0x32838db120c255359, 0x210a34b149642f3c5,
  0x31898da9d1e311380, 0x304482040220d518a, 0x302b827bf8e021205, 0x2fef84041fdfbafd5, 0x32043239a046486c4, 0x25fe81942acc7e0d3, 0x330153494b0c9339f, 0x31cf214849484a123,
  0x31e98af9bc4d8d083, 0x285010e298043b1f1, 0x200a10c809c856122, 0x2a5e093a9b0236426, 0x222542e884442e4bd, 0x26c8002ce0e25c84f, 0x2ff590300020a09c8, 0x3005832bf864f5044,
  0x30587f144420850d8, 0x30217fb402a2372d2, 0x31d68d7432a035029, 0x302b827bf8e021205, 0x31b68c4c35a01b017, 0x3008835485e50718a, 0x22f57391b1e0b3035, 0x23222fd8c945f02cd,
  0x30f88dfc3d616b12c, 0x26c3841c4da1fd1cf, 0x26f13241b24d1c0b5, 0x31ad791bfc60a06f9, 0x32003644111feb206, 0x327a384c30e339041, 0x3005832bf84d600da, 0x30587f144420850d8,
  0x30217fb402a2372d2, 0x26c593b8b34bbf029, 0x339a163151e1200b4, 0x32989a9c22a5d50eb, 0x26f93789b280192b6, 0x22cf965c0be027050, 0x2fe18eb49e9feb206, 0x3110821436200b065,
  0x300a88dcb4a0b0fe2, 0x26c8902c32a034ff6, 0x308219217ee3a89c8, 0x306182242b20c701b, 0x2fd57eebfbdff704b, 0x30213580368c8e681, 0x2fff7ebbf6a35d029, 0x264c2959920d92ff0,
  0x29bd8d247463c80b9, 0x33800851a58a21131, 0x31678dac4c8e8f188, 0x25918194d98c7e0d3, 0x30cb8f5a5cc15e65b, 0x20b43470b348ef0b4, 0x26cb0490b1887f303, 0x26f63841bc0c820b5,
  0x22768320b3e189333, 0x22c3042c7ba14e901, 0x2417166822c58e087, 0x30138281be45986cc, 0x30447fac819e4702f, 0x30d8802c195fc327a, 0x32d282c3f8a221042, 0x3029810bfda01511b,
  0x30c38ce41064006c8, 0x301a8eb1bc4d94709, 0x23242fdc75240b0ca, 0x31f18f4c57e05704f, 0x30b04844c5e0866cb, 0x2ffb856418e1d7150, 0x2647340bf55fbafef, 0x26023859659fe0fff,
  0x22919884a1a20e2c8, 0x24fd95b41ca350972, 0x329a7fc44e255e4dc, 0x211397b44a54ce206, 0x26f936690922b4425, 0x3206791c0be027050, 0x30419001b22088ff5, 0x31d693d1c2618719c,
  0x304286c40160cafe1, 0x311b9694161fc5110, 0x32058654069fed00a, 0x30298108c90bf71d4, 0x26ca815c13e1e50fb, 0x26cb8f8c7a62be6f1, 0x24de9bf1b30165043, 0x2275588060120008b,
  0x2fde7febf51fbf170, 0x2fff7f9c0a1fc7010, 0x2fe17f1403602eff0, 0x2ff59034816221005, 0x306586c410a4f5044, 0x31ae7ed3f5e3ad058, 0x301a7fb402a2372d2, 0x29c836440a6195021,
  0x25fb358036a1051d4, 0x2647340bfee036324, 0x2fef7eebf560c7061, 0x311637c9b3615904b, 0x20b932614ae0f5321, 0x31314dec6923a31e4, 0x204334b144116a240, 0x227102309bc08a26b,
  0x237e85cc66d35c10a, 0x313283a0864702217, 0x336631f834e2cf1b5, 0x265b2c8a17041f032, 0x20af10a8080cc647c, 0x31eb10900164ce973, 0x30dd865a17c029268, 0x247788ac2d0c9e200,
  0x30fe8dfa59c13e2cd, 0x22c622102cc89f181, 0x232536789fa30effe, 0x2fe38083f51fbe6f8, 0x25910fa8e0420cfe2, 0x210c7fe0a8622d258, 0x2ff41be9a01ff7170, 0x26d02454755fad05a,
  0x2ff27ea3f7cdf0e72, 0x2fe27f1c04064a6cf, 0x32582c887d4702106, 0x22a1913c4c2643116, 0x2fd67fa45c0218ffc, 0x33aa1be4258a80ff7, 0x30d480d3fda0150a2, 0x20948c68c6891d0ca,
  0x30dc83dc4521c8970, 0x2fdf1bf9b46400434, 0x248a7eb4756085170, 0x2fdf1be8c9179a6d2, 0x300a8514eaa0acff2, 0x301a0863ff0d66ff6, 0x29c821a42821a90ca, 0x30b9841475135c522,
  0x30d98dac18e0e901b, 0x232405a9b4e3940d2, 0x2f238ebc312667386, 0x26d129c45bdff86b3, 0x310d003c2da33b096, 0x2ff6805428a754ff8, 0x32a581f1b4a1a901a, 0x30e08a60c88bf0965,
  0x27478c44e00213146, 0x321e7f7bf762cf132, 0x31f28f2c56a253368, 0x2ff9802bfd0df06d0, 0x302b827cb02648fe1, 0x26a535f44da1f10b5, 0x308a7fbbf5a2e132b, 0x2b0f13fa404a37064,
  0x20858cf47ba30d1ab, 0x2074165484010e2c3, 0x270a132937884091a, 0x31fe45b147c4e651e, 0x25ae8dcc574d4c521, 0x33861921b5025a482, 0x3096368bc8e05f013, 0x300a8514ea9ce719d,
  0x2ff77eb3fd22e0ff6, 0x26f83683fe221afd5, 0x30057fcbf8605704f, 0x301a29c45bdff86b3, 0x2965952c0f8da50d4, 0x30f88a642d46445f8, 0x314696044da1c1324, 0x31889c00424d4a6be,
  0x3043369c59e264747, 0x31509280b30d1c0b2, 0x322e85da3f812704d, 0x31fe85f41ba07b32c, 0x24852a7479a1930d0, 0x26a41391934daa56d, 0x302f91fc0d270c754, 0x2e738cec258da2f23,
  0x295e9ba1b521453aa, 0x2ff918d828863e0a4, 0x2681190c6801611b7, 0x2ff437b9400215020, 0x26f83683fddfad170, 0x30cb84abfc1fff371, 0x308a8cf4191ffd2d3, 0x30fe8a4c03602f1ab,
  0x26bb86ec22dfe7028, 0x31368f840ae09e69f, 0x22c793711712c80b9, 0x24de21044b63991cd, 0x323785d9204ae51fc, 0x2ac409f9aecc97081, 0x26d611fa2d0a31292, 0x3330998c04e70c64c,
  0x319d84b1b4459f2cb, 0x337436a428a754e73, 0x231b0510c7c14895e, 0x23218d002c236eff9, 0x26f7280042a040681, 0x26d07fbbf5a2e0ff4, 0x30957f83ffe6e26f8, 0x319e8323ffa5a70cb,
  0x2fdd7fc4435fab0b4, 0x29ae29149c937a0f4, 0x263e08442e57026bc, 0x22c621fcb1e0e904b, 0x227e8b3c61d6ce2a6, 0x2fd47ef3fc9fbf207, 0x2ff381445c06fe6d1, 0x305680abfe5fe0fff,
  0x26f83683fd27551b7, 0x232436a3fddfad0a2, 0x29720584a7c21a681, 0x231f0520c6c145014, 0x25009b8c22e12b046, 0x2ffe969c3761966f7, 0x26d68cf46ae0c908a, 0x32b207aa59017264c,
  0x22c79371170eab03e, 0x227328f13788411cd, 0x22cb36c1b54d4a519, 0x2e7216609c82162c6, 0x26463503f51fbcfdf, 0x30b8824c03602f207, 0x302882340b9fe0fff, 0x303c968c156062ff3,
  0x30257f0c6ad62e6af, 0x30058153f8a018ff9, 0x31707fa1a7cd77091, 0x2fda7ff4b4dfeefd6, 0x31cc92a467e1f6fd7, 0x33889a8137884112d, 0x32c624095ca45d1fc, 0x303d87b48de0dd0bb,
  0x30898aeaaf826b0c9, 0x26d901c22bc46719b, 0x33a313925942162c6, 0x2ffd84e3f51fbcfdf, 0x300c903bfe5fe8ffb, 0x2ff77eb45c2054fe2, 0x3049806c05dffd2d3, 0x30468173fc1fff0b8,
  0x32d182ac0c5fe7028, 0x2646350461a0c903c, 0x301085a46ad62e6af, 0x30b1880c43e16efe3, 0x26fc29c8b2cdb10c2, 0x25392e68b0800f389, 0x31f385713787cb211, 0x22724b29b68cdf14b,
  0x2fde7ef8c94ea82cc, 0x2ff77eb3fd1ff7170, 0x2fe186142c620310f, 0x2fff7f1c04204b207, 0x30950854080526ff0, 0x26fc2970b18db30b7, 0x314b9b642b8a725cd, 0x2b191be042cdb666f,
  0x231e19024889a84d6, 0x2e722691a904e431a, 0x2fe2875bf7a35afdf, 0x2ff9812bf86055207, 0x2646350424600b00c, 0x26bb58b9abe0792d1, 0x24de00646ae53069f, 0x26dc325c2ecd7445a,
  0x231a18f0c80c982c7, 0x2fdf7391348d48272, 0x302a903bf89fbcfd4, 0x3353875441604afe1, 0x30d38fe1bf0a5d1f6, 0x316f7fe1b6c6fa0f4, 0x22cc0869b74b46538, 0x32077fcbc8dfe325d,
  0x254291d45a608900c, 0x2fdf7390b30df86de, 0x32077fcbfd1fbcfd4, 0x2fd68b840a9fc500c, 0x302036ebffa5a6ff7, 0x300d80b9918d4010a, 0x302e7f83ffe171049, 0x3055818bfce051046,
  0x31ab58b9abe0792d1, 0x312d8e6c2ea04afe1, 0x31fc1391b609bc420, 0x227336f892a4b70bb, 0x2fd47ef3fc9fbf3a3, 0x2ff937e1b79ff6ffd, 0x302a7f13fd2019207, 0x2ffe969bfddfad170,
  0x300d80b842a0406dd, 0x302e7f83ffe171049, 0x3055818bfce051046, 0x2fdd7eac2d20792d1, 0x307a8303f8e020fef, 0x30a68643fe2271072, 0x26d18e3c30a163149, 0x222d92da2dc06a37f,
  0x243b29b865a44c6a7, 0x314e4b297363a6538, 0x2479484159d2e0615, 0x253737010fe160709, 0x336c0004af1706b71, 0x27541661b84cdf14b, 0x2fd47ef3fc9fbe325, 0x32077fcbfd1ff6ffd,
  0x2fd68b840a9fc500c, 0x30197ed3ffa5a6ff7, 0x2fd57eebfbdfaf01e, 0x237f368c71e1850b1, 0x2fff7f9c0a1fc7010, 0x30907f0c03602eff0, 0x3095824842a0406dd, 0x26a085bc18206302e,
  0x3046864429a170646, 0x32d189c41ea0ab072, 0x30b41be839a078ff8, 0x26da1399b7cdf86de, 0x26e04b81856408965, 0x24728e994e0876537, 0x26ba22d1c248f2923, 0x26dc956456458c43f,
  0x226d02509ac0926a4, 0x223e9b511f4281214, 0x248309e89c000cac4, 0x200b240930090a13e, 0x200092e8b342166e2, 0x2ff07ffbfce051207, 0x3031817412601b017, 0x305582342e0c8c6a0,
  0x26e39de097e5a337a, 0x2fd47ef3f7c64a754, 0x300c903bfe5fe8ffb, 0x2ff77eb45c2054fe2, 0x24de9bf1b85ffd2d3, 0x316929c45bdff86e2, 0x30a791d4100dee6b5, 0x3106323960240908a,
  0x3277851c8be219307, 0x319934b18de1030bb, 0x26e40a648e156c24d, 0x32077f13f79fbe325, 0x2ffb8b84031ff302a, 0x2ffe969bfddfacff4, 0x26fd87bc6923a26e3] : List Nat).map (expandReplayWord 5)

def c_S3_1 : List Nat := ([
  0x264d03f0b30dbd079, 0x2ff54b282e02166e2, 0x26e50d9c1116e8295, 0x2ffd84e3f51fbcfdf, 0x31707f13f85ff3005, 0x302a812c032123207, 0x316f7fe1acc64a6e4, 0x323a37b9ad62d2538,
  0x253985d42d2303115, 0x2fd67fa41361f22cc, 0x2580853bffa5a6ff7, 0x264d22fc41a114647, 0x3277851c8be219307, 0x319934b18de1030bb, 0x301c0a648e156c24d, 0x30b296a402cdca000,
  0x21648592f64dd1393, 0x24a80b242ca4104a3, 0x24a90b242c978e6ea, 0x26ec257059216518f, 0x333c2578592164bcd, 0x2bbf37712e82c90b2, 0x20008c812ec2c90b2, 0x26ea00047660826e8,
  0x303e37600023b5012, 0x31883770000e8e6f2, 0x26f28468b34df26f3, 0x31907f9476a3b2747, 0x319a8f5418dfbcfd4, 0x32b186cc06a3ff040, 0x2090851c2b1ff70e3, 0x30447eb3fd209a909,
  0x302182cc0d62cf132, 0x25df93bc12e0c3029, 0x2ffe85d82cc4f26b1, 0x310c58789fe20d08a, 0x305f31bcc463fd22f, 0x2ff28ed476611b33d, 0x318f9044b52039190, 0x31ea820466a0c733c,
  0x30e380d47fe5630d9, 0x2ff4980c28e158ffb, 0x23812bb445a088fd6, 0x21049382f2672c568, 0x32e786b41606fd05e, 0x305f31bcc46431131, 0x308d29b0174d486f5, 0x2bd937447663211da,
  0x2fd47ef3ff5fe52d4, 0x30218220b34de733d, 0x31ea831c12e0c3029, 0x30d980d47fe08119a, 0x30a38563fee1c72b1, 0x258f0e8cca1fe9277, 0x31c185dc74c6fe0db, 0x33064844c5e086255,
  0x31a89430b20a530b0, 0x25d5139112215110c, 0x224c560852a4b6484, 0x31d984694d80ba6f6, 0x318f8c84768e8e6f2, 0x309c7ef3fc979a6ec, 0x30631669bce67affd, 0x32b186cc7aa08119a,
  0x31678994111fe8ffb, 0x3061814c0860b3035, 0x237f07b9a90deb04b, 0x226c8d0c74cb1e1e6, 0x290d135242262f043, 0x312399f435e1d10b0, 0x325748301a9230417, 0x310c9cdccb235124c,
  0x339e3529bdc7dd1fe, 0x318f8c8476a3b2000, 0x2fde7febfc979a6ec, 0x30408cd418e038fd4, 0x2ff47fdcac61b31ea, 0x303737b14dccfefd6, 0x30441669bce67a05a, 0x31ff825c186053021,
  0x3277851c2b21c701a, 0x303581945d9fbb1c3, 0x258f0f30dfc1ef059, 0x301545a08f558823e, 0x2273023921427d1d3, 0x20b513648e23430bb, 0x305d10c956e0071f5, 0x30e88584c7521a26a,
  0x2713296ce5667d0d7, 0x276b14dc886729267, 0x20b326f9be093509b, 0x2ff28ed42340b637d, 0x302182240723b3190, 0x31ea831c12e0c3029, 0x30d980d47fe08119a, 0x30a38563fee1c72b1,
  0x31767eec70e4ef33d, 0x30bb7ebbf69fe9032, 0x30d0844c66607b081, 0x22192adc60a3eb238, 0x226f9cac83e63b1c0, 0x229b910ce524ce713, 0x20b537c926a13676b, 0x2fd48ed476632108d,
  0x30358220b34de733d, 0x304b830c0a6043059, 0x26fa03d0b18a8f079, 0x31d93a39bca11a90c, 0x309c7ef4641fe51da, 0x333d80e46b5fa8ffd, 0x30e84844c5e0866f9, 0x270b2cb0b34de70b0,
  0x30408cd47aa0c7090, 0x30e3958c3660351ff, 0x3021822428e158ffb, 0x32ea93bc12e0c3029, 0x31767eec70e7350eb, 0x31327f7bf59fe9032, 0x2417891ccfa1af167, 0x24c292ba4180d4918,
  0x329899646a24984d5, 0x310c9cdc2ec9bc00c, 0x308102d40dc7dd1fe, 0x26a431b885cb7f03d, 0x32381c01bde1a1199, 0x255b83947d52e4411, 0x338437d8fc22f0219, 0x2fde8ecc6423b4000,
  0x333d7febfca038fd4, 0x20b28219be459a6f3, 0x3029810c110e16596, 0x319a8f5418e097061, 0x32b186cc06a3ff040, 0x3277851c2b1ff70e3, 0x2ff481945d9fbb1c3, 0x253731ec71dfdefd6,
  0x26f64b91045370107, 0x201b8bc3fde0e405d, 0x31f28dc0854038213, 0x21871bf8414d425bf, 0x308d26a9bf06e64df, 0x26f999ebf51fbd190, 0x26f3858242262f043, 0x214f825c1860882cd,
  0x25299830b24660b28, 0x31da8ecc64211a6fd, 0x31ad80e3f79fa8ff2, 0x3063830c112679208, 0x304b82040d604301a, 0x3059814c7aa3350d9, 0x30e38563fee5631ff, 0x327799ebf5a146ff4,
  0x32ea875ce6859a6f3, 0x26fa059410cdf3090, 0x26fb26c85ba36890c, 0x26a537b94dccfe381, 0x24d537e016a06e6f6, 0x237d37c42ec9bc00c, 0x30d08ccc16a07b081, 0x302c31c48e24312e7,
  0x237f37fc080dfa000, 0x32089e99920d42696, 0x32e7739cdf044918f, 0x26483509c00c6f131, 0x318f00044f870005b, 0x22247ea40b2039208, 0x2fd77ed419dce737c, 0x30d0844c66607b081,
  0x224d8faaadc299238, 0x31c010c956e304697, 0x26ff38989be41f31d, 0x30ab8c5c3846f9096, 0x2ff384dce5272b032, 0x21bd92c422cb221ec, 0x313f1c01be1792701, 0x25910fabf8dfa810a,
  0x264838107264b10b7, 0x301c9828e009be05b, 0x26f913d4538d42700, 0x237d08249c1792701, 0x2e721be9c0e12c105, 0x25758c7c820000649, 0x2ff87eac62e1c2003, 0x20003248df4e08447,
  0x237f58c1c14e07056, 0x21880b242ca27c380, 0x29b90829be44f46a1, 0x205b38312e1792701, 0x210a8b8c2ca27c380, 0x27043241c0a0cefd4, 0x30bb58c1c146fd05e, 0x2263947c648d6666f,
  0x25910f0bfc219c70b, 0x271338386a64b1095, 0x2f237f8c6b2759357, 0x270803f8b08a5b0b3, 0x237d0031c28e24539, 0x3221883c07021513f, 0x31aa87f9dac52f2a2, 0x238038490065611fa,
  0x318f823c6b0e1105c, 0x339b92648d6038fd4, 0x205c82f9c19fad067, 0x265922b0dfc1ef189, 0x32bf382001c3ff015, 0x259682eccfd7911fb, 0x27083899c1e1d070b, 0x21e15f187b2182539,
  0x270a200c7ea560bdb, 0x232781a25ed39437d, 0x302e7f8433a05901c, 0x267c9b9ccd20ab046, 0x232224726fc808325, 0x270b142c036259263, 0x305c5c58b280b6323, 0x318f99e411e358708,
  0x2ffd84e3f79fa9208, 0x2380384bfca05901c, 0x314738594e606103c, 0x25310d24255fe10ce, 0x252b0da94b436d260, 0x30678e3cba0a7246f, 0x30f585ac4b1faefda, 0x22a09749d5c50b381,
  0x24a689bc4d64f6751, 0x309193826c096a9be, 0x32509e1ca1605519f, 0x30bb9174b1a247150, 0x31b987b495d20c06a, 0x303d35999be10306e, 0x32eb9e745766591a8, 0x25370d3a32ca830c9,
  0x319b987c7fa219089, 0x28ae01c198837525c, 0x200321e3f549083ef, 0x2ff897a495957e233, 0x27121651c3085322c, 0x3208823c6b0e1105c, 0x2ff28164071fa918f, 0x2ff384dc498700709,
  0x303129686da4c108b, 0x2539237cdce669055, 0x339b92648d6079030, 0x270b29cbf5a0cf2e4, 0x30ce7fbc51c0ba658, 0x25310d240ba12aff0, 0x310f8730c8ce17046, 0x305c3891c34cbb0ae,
  0x2fde7ea411e358708, 0x2380384bfca05901c, 0x2ff384dc498a7246f, 0x305599a4dce117031, 0x22ca3864980a5a1b6, 0x243619093bd244083, 0x217a909accc4e06ff, 0x300d29b86ee4c66bb,
  0x209e191123a09336f, 0x30478d61c220b870e, 0x2ff28164071fbcfd4, 0x246f1c01c265c9235, 0x29d20801c48e1a539, 0x31cc92f8b28e0f125, 0x231b2760c7c9dd12d, 0x243619093bc63a4ed,
  0x31ed909c6ea3526ff, 0x300d83ac68a4c7109, 0x31f08a4c125fc702b, 0x21bf299865214d0b7, 0x30c287314bc38a531, 0x33ac1c09c3ccc90ae, 0x301c7ea482208f1ac, 0x32ba1641c39fe502c,
  0x303c385898a50f1a9, 0x25478f6c51ca7246f, 0x231f2738c749cc0b5, 0x2ff08d143386364e5, 0x31f091240ba12b02b, 0x30462988690a5a1a3, 0x30e629987006460c8, 0x237f388197615d0b1,
  0x30d68c7cb5204805d, 0x237d18e9c44a2b131, 0x305680e40b2320000, 0x276322ea5ec17afd5, 0x31fa8d543fced6296, 0x237d4e59c488032b0, 0x2ff296a482231e000, 0x270418e9c4603902c,
  0x3337918bfea3f72bf, 0x318b870415a44e323, 0x2429092a9a4a590e1, 0x31767eebf5484a123, 0x267c83fc201fdf032, 0x31784e9900636e325, 0x221500e084c03709b, 0x24bd818c7c9fe71b8,
  0x23202474d726e6427, 0x221d4ac831d4c2122, 0x31354d884065d2641, 0x30478d64eb0e264b5, 0x2fd6833bf5205901c, 0x270b1314a1c59070e, 0x205c82f9c1870270f, 0x32cd3890df212c710,
  0x30952c88784ec5007, 0x26f81c01c50353258, 0x2fd6833859216513e, 0x30275e49c040b6706, 0x27041be4258e21270, 0x20004bd8df4e2b2bf, 0x29ca38b1c29396712, 0x231a18f14b0a5c322,
  0x313e48d8e04a7031c, 0x20f2193ceb62e30b2, 0x2ff0595899219c70b, 0x21a78174254d6616a, 0x27172474dbe08c537, 0x252e19114c8a60325, 0x265d82394e016852c, 0x2b6e29a9c60864537,
  0x325c0002dc5706b74, 0x21b0324071ccb41a6, 0x2fdd7ea991c33a64d, 0x2719244c2ae270fef, 0x200089f0b1ca70b83, 0x31da7f93f5267918f, 0x31ba87540720591d9, 0x24e148d01c8700714,
  0x32e58828c6c9c031d, 0x3055818bfce137126, 0x310993014b436d08b, 0x27168984181fc7075, 0x21c685bacaa5fd045, 0x32e88c394ac36a533, 0x31b481845623fd32c, 0x2fda83382d44d722f,
  0x27172988691facfd7, 0x232024725909f8325, 0x32254ac831e7512ab, 0x26f099792d626b2e9, 0x249029a9c6245d250, 0x314b8c019348c0536, 0x31e7813c70c0b66e0, 0x28b701ac2a04e4510,
  0x2484355c96d152052, 0x2ac01262ae049322c, 0x23f8819495a3d90ab, 0x26a7118ab1c25c64f, 0x228658f856d6ee196, 0x321393d9bfc4b2757, 0x30478d60b1ce344a6, 0x31d98ed3fca038fd4,
  0x30ea882a4680e502c, 0x246f1c01c523752e5, 0x231d270c42624c539, 0x2ff383ac26c6364e0, 0x30b7830422e062fe3, 0x252d0db14ac36b055, 0x2716299871a261260, 0x27198f9acaa5fd045,
  0x24fc9b794dc350b83, 0x33a89558c8091c964, 0x325c987c894a624cb, 0x21b0324071ccc41ba, 0x311a7ea991c33a64d, 0x24df8bd1c6c9130ab, 0x2fd496a40b2039305, 0x238196e9c4d7b26e8,
  0x27142c88749650252, 0x259692c1ac02a86f8, 0x30158838dfc1b670b, 0x24ac87fa72ce252a2, 0x22c738d411e35871c, 0x313e29cae08e3a71b, 0x2fd6833c07021513f, 0x23812364a88e161aa,
  0x30278fd016ce0d0ff, 0x271e84b1c406fa712, 0x2ff189f0b18e16380, 0x2fd6833c48610ef23, 0x302737c1c500b6706, 0x27041bf9c40c90535, 0x25391c09934e3f05e, 0x302c7ea463e60a2cd,
  0x27202359a9490d030, 0x32d400044f858c539, 0x271c80e40b2679208, 0x2fd57eebfbe1f22cc, 0x270a9101c75fad067, 0x30541c01c7a611087, 0x30b3389117a5d103c, 0x264d38fbfe21c52a9,
  0x2686895191888f272, 0x315b8a2c4ba6f46b1, 0x284e01544325131a8, 0x332c47f024cc7c226, 0x26f99d5c0dc7dd1fe, 0x30753a88a86213116, 0x2ff189f14e0e4249e, 0x271c80e3fca058f23,
  0x232327b8c849ec2cc, 0x24f518d93cc63a4f4, 0x23812352e2c8d031f, 0x25330dc94c43710e6, 0x243229b99fe1630c2, 0x27211661c7208f209, 0x30ea8ac0b18e40538, 0x238138fc6e8c9807d,
  0x296418e1934e46714, 0x32d48238e01236b83, 0x2ff28164cf231f208, 0x2fda833c5ce5c501c, 0x245b1be83d5facfd7, 0x30f585ac4b20b4322, 0x3131973c358c9c408, 0x32e93ab8a16179218,
  0x313593dbfdcea22a0, 0x29be253000c80f137, 0x30f286c49c13604b5, 0x303d83746e61ed058, 0x3089864cbae79d15d, 0x24841f7cbe63372f5, 0x2fd531f953a5f50aa, 0x264c1919c90913366,
  0x291b5c18c6864031c, 0x302c80e4b5208e380, 0x30677eec79e386ff2, 0x20c08963f59faefda, 0x2757142c3d616a97a, 0x27511504ba46fa715, 0x24a689bc4d60b527b, 0x264e20442f21ac9be,
  0x2ff786c49c13604b5, 0x2003203c3da0b10f2, 0x2ff89e740f617d06e, 0x327297ac2263cd0c9, 0x275039284b25f3237, 0x20b7809c6bc64a37f, 0x2fd6833c0b203933c, 0x2ffe904c861fef0bc,
  0x2b180c441624e1137, 0x20ce37c09ecc906ff, 0x27261512dc0394960, 0x31da00046bc7002c7, 0x301c7ef3fc8e8e6f2, 0x2fd6833bffa41302c, 0x31878754561234072, 0x21aa8becb7ce14265,
  0x22925b3073a2aeb82, 0x32e28b9a55c54c965, 0x31c33269c8c63a0d1, 0x23233923fbdfbb1e7, 0x263f0698df4cf92b1, 0x2750392bfde17905a, 0x307a99fc18179049f, 0x328f35999be1771fc,
  0x313883940b9fe10ce, 0x31458974bb2254ff8, 0x26b2393801670715b, 0x33ae86d8dfd2c8649, 0x302c80e3fc9fbd047, 0x314a2fc3ff5fa9190, 0x31c38ff88760df0c0, 0x30ce947c649ffd209,
  0x3072865c0ba12aff0, 0x26157fc4486271247, 0x30a7825c9ae4e4970, 0x2005394017c59843f, 0x2ff28ddceba1b6964, 0x25f87ea40b23b3190, 0x26158ff887657114a, 0x326b323111e4e4970,
  0x3029853c89609729f, 0x2964394951c59a05f, 0x33ae86d816d2c237f, 0x301c8163fc9fbd047, 0x2fd77ed419dffd209, 0x307a7fdc7fc6485f8, 0x3234393bfbdfbb1c3, 0x303839442fd5a5369,
  0x322833191f0cb72c2, 0x23e63b58a5a35d267, 0x317225947123546bb, 0x272b24582de0260b4, 0x22ca1640b185882cc, 0x200784e0b3e21c2c2, 0x232018f0c6864872c, 0x248e193c0d0638322,
  0x32d40000dfcd6272d, 0x32d48761c24e5c0db, 0x20001bf9a7ce5e0dd, 0x30ec37b9cc01d1208, 0x237f3529cc41d5208, 0x26fd39903de31e000, 0x269739983e631f0ec, 0x27340854cf000037f,
  0x2735085ccf21d86ef, 0x2bd93740000e12591, 0x200037b9644e6c1d2, 0x259139b876d78e6ea, 0x27380f42f34dd937f, 0x302c8c800012e2b81, 0x313f3aba598e72280, 0x27575bb1ce850a10a,
  0x295f9a00a1821513f, 0x33af144476421513f, 0x273d146042a27e763, 0x228d08544fcec6b82, 0x302c8ed00012cb20b, 0x313f3b5a5e8e7e292, 0x276b5c51d0052c10a, 0x29583a08a5c21513f,
  0x274214e042a27e749, 0x229d08544fce92b68, 0x22a008544fcea3242, 0x210a89f9d456e0744, 0x27505b8a584e8a2a1, 0x2b673a30a8821513f, 0x2747379042a27e957, 0x21648592f3a7602a6,
  0x2164859272a6824a6, 0x21648592f8a4f84ac, 0x21648592f025aa4b2, 0x21648592f226844b5, 0x2ff126a8b24e984b8, 0x24d91659d34660f23, 0x24de3a70cd9e46ff1, 0x2ffd8121638a6c37e,
  0x33352c81d3c6e6ff2, 0x24dd3a81379e46ff1, 0x2eca0598b1490a26d, 0x27511c20b3e21c4de, 0x310e26f3b284de2c3, 0x24de1379d4870a2cf, 0x2386167c43858aeca, 0x22c576513784e2753,
  0x22713aa0e2059f10e, 0x23897fec09058e4de, 0x22c576513784e6755, 0x24de3ab0e2c59f10e, 0x238c7fec0904e62c7, 0x2fd47f00b14636757, 0x22c729c0c74eb04df, 0x231b3ac9385e46ff1,
  0x24e5791bfc4592538, 0x2ff116494e063a75a, 0x253818f9d6c9ccf23, 0x275c273bc8dfe22c9, 0x2fe01908b249ba535, 0x231b3ae93a5fa902c, 0x275e2763f51fc02cb, 0x24ed7ea3f8059631d,
  0x2fd47f00b2c63e75f, 0x2fe01658c84ec04ee, 0x253526e9d849defd4, 0x210a89f8b2c646538, 0x253818d9d889e0fd4, 0x231d3b193cdfa9264, 0x276427a3f524c8538, 0x24f57ea4990a7031f,
  0x2fd493214e0642765, 0x326429c0c8cecc4f6, 0x232529b9d9c9eefd4, 0x2fd48163f809be2cd, 0x2ff126f0b34ed04f9, 0x2ff1166134ced3143, 0x26ff1619da87c4f23, 0x276b1fa02de026708,
  0x20b78099c2ce102c3, 0x26fc3858b24ed83f6, 0x26403b68fdc16f013, 0x302432d0dfd3969b1, 0x227326f1db87f701c, 0x310e9ab8b19d942cc, 0x237d4e99dbc8002cf, 0x24010b242c9396006,
  0x24de1660b204e2770, 0x22cf8870b18594eca, 0x23231bf9938ee2402, 0x2772204042a2e30b2, 0x24160b242ca52c4de, 0x2ff126e1378596773, 0x227326f1dd0840f23, 0x22cf8870b31d942ca,
  0x26ff3840b2ceea42a, 0x23243bb10d816f013, 0x301c193c0d16eab81, 0x22c248c0b30eee43e, 0x2f237f89bf016a70b, 0x30db4b21934ef0453, 0x231d3bc916c64f034, 0x277a22ec640000763,
  0x26fc05a8b08e1064d, 0x245f84e0b3e21c2c8, 0x326426fae2ca7077b, 0x23813be11a2058fd4, 0x246c81640722c070a, 0x330529c8b3070277d, 0x24de1649df88df02c, 0x2f237f893509b44dc,
  0x305c48c0b30efe4fd, 0x27133c014a5e46ff1, 0x2ff19d60b0a6ae2cc, 0x26fc3899e04a5af23, 0x278229702de0262c7, 0x291b1640b185942cc, 0x26f63c194e1e46ff1, 0x270b1630b28df82cc,
  0x22cc3c214e5e46ff1, 0x2ff137e02d4e1070b, 0x22cc37b1e14a84f23, 0x2f237f88b18e100b5, 0x2b195999378f0c547, 0x24d226c196163821c, 0x2b183c3952635a000, 0x256705bc04cdf2908,
  0x270b05a9bc4902788, 0x2fd49e98b189be2cc, 0x20b53841bd8f12572, 0x2580791bfc4df8647, 0x2ff1385c6b0df278a, 0x24de1659e2cb2cf23, 0x25977ea4c14cb2708, 0x237c4911ae93a678c,
  0x24de3c698e42c90b2, 0x30b237c9920702923, 0x33cc1be9e38c74164, 0x25373c799f205901c, 0x267f0b242c8700325, 0x23253269924006790, 0x30807f7bfee04837f, 0x25915360841fbb07f,
  0x242508d29a044065b, 0x21244b982bc85611d, 0x21213b19cf08513cd, 0x324332088761fea61, 0x27414d89db52b20c9, 0x2b683c8c128e94749, 0x20008d78dfcc9a6b2, 0x2409378871241b209,
  0x27920c02c444ee698, 0x296137c8dfd2ca325, 0x320d904c11e75c05b, 0x30d799f41e60b320b, 0x30673529cc4d2e733, 0x2fd583d1930170ffb, 0x277a16681f9fdefdd, 0x30ac4b89ce22f6708,
  0x31298a3001204c790, 0x33688f2c56a58f21e, 0x33038b3c7c96ce746, 0x20741651cac58a091, 0x270a132c4b639891a, 0x266f840c2ed630787, 0x27918684af607a6b3, 0x25ae2409e20de1318,
  0x254e46000b246e26a, 0x23243269e4c05e270, 0x205b37c8c786fe6fc, 0x320d904c11e75d0db, 0x207e833c35e67d079, 0x27388bd9c20ef42cd, 0x33a81901cb21b2971, 0x276339e4d012e60ad,
  0x3186921c1921ff029, 0x26a13378b28e570f1, 0x22cc3ca1e1e29d12d, 0x231e37e0c90e162ca, 0x27083c246ee75d0db, 0x27388f7c5ecdec783, 0x30ca86ca57ce76971, 0x22cd3248c84f2a72c,
  0x264c56989a84d8270, 0x322d00046bc0b637f, 0x2fdd7f7c79e387219, 0x30197ed419e41b209, 0x2959063cea1faf01e, 0x31358149d24e83340, 0x30ab8794de25ab064, 0x335d94540ca17d06e,
  7059152896222609] : List Nat).map (expandReplayWord 5)

def c_S3_2 : List Nat := ([
  0x23243599e5a78c4bf, 0x205b37c8c786fe6fc, 0x264d3c9c11e75d0db, 0x2fd77ed419e41b209, 0x266f879c13165416a, 0x30bd86a9c284cc6a1, 0x30e84841e1e29d0bf, 0x23213cacdd8598794,
  0x20bc4b3827063472c, 0x327b9d89d5ce7297b, 0x306586c49f27611aa, 0x279701a89c87cd0f6, 0x231e1bf937cdf8324, 0x20009d7436c0b66f9, 0x2ff09a0ca3cd66796, 0x2798396411a51b3af,
  0x30db02da584df237f, 0x2964394c89e08f3ae, 0x27971929e4a0b320b, 0x238086d816cea2799, 0x249f1639c980011af, 0x2798913ccfe484bc8, 0x27121929e386f9096, 0x20bf9a0a5ece2a9cb,
  0x33af18d1cb1fe0321, 0x20004dc8df4f340ab, 0x30db02d9e6e57e704, 0x22c7393000235e380, 0x30197ed419e41b209, 0x2bc99cb1e65faf01e, 0x272f1bf4178f35342, 0x26973999a94e6269f,
  0x21888c6c16064a725, 0x264837fc0f6102b18, 0x32bd9491be04f720b, 0x231e3cbc1661a1089, 0x327c8d54ec52f60be, 0x32ac8ac9988ae3065, 0x203a23e85004e0438, 0x248126022d008c8ae,
  0x317456288fd57e233, 0x2fd5916193427f0aa, 0x30db3ce122615711a, 0x2fd6833800235e380, 0x309638801720be79b, 0x29cb3890c94f1c37c, 0x33414dc9e692f6715, 0x2fe37f84b586420bf,
  0x272c913ca364853af, 0x20008d78e0063a79d, 0x3067906c82458e726, 0x297004abf59faefda, 0x20d14bd82f52bc0a3, 0x237d3889d8cef2956, 0x27469d8cd01702738, 0x3029825c16a1feb67,
  0x30a785e490e2cf1aa, 0x30f1981c9f0598785, 0x263f049c3e660eff7, 0x20070ffc3ce099065, 0x30bd86acab22b3366, 0x227200348520650bf, 0x23803cf1aac90a475, 0x2fd77ed419c0011af,
  0x23223ce0c74f3afd6, 0x30f585aa5e818112c, 0x27411be9c54eae739, 0x305a93d9d44e86749, 0x26b1396cec226f135, 0x30bc34b9cccd3e72f, 0x30d89a14b54c9c771, 0x31b987b41621e4ff7,
  0x264837fc0f617d06e, 0x3089864cbae79d15d, 0x24841f7cd6a5eb19b, 0x31ec8552adc49d2f9, 0x30927ea98fc29b2fa, 0x20008d79e7c913366, 0x279e7eb419e41b209, 0x26f73981c24e5c380,
  0x277c3779cd0dfa732, 0x3106845429e1e870a, 0x276c58789fcc8e789, 0x22cc3c20b0ced62c9, 0x277a8ff48be21939b, 0x30a3988cc1e1f264d, 0x29090481a84c6eff7, 0x310988b1be4f0f14e,
  0x27a024f4b58ea2744, 0x276529c9e7e08e2cd, 0x231d3b18c8cecc321, 0x277b18f9d90636762, 0x25310dc0c90e58b8b, 0x30ae858c308a661b9, 0x23813993f82488767, 0x200083b1d3cb22737,
  0x27a029c9e7e41b209, 0x333e84fc1e64882cd, 0x272e384095123077f, 0x30773a79644e6a381, 0x24d33d21da09bf2d7, 0x20b53d29da459b102, 0x2736166c408df8591, 0x278583c9c24e6a6f7,
  0x33351929e980f42c6, 0x310f880c2c6184000, 0x23213d390c8a6e78f, 0x31b08814cd5218eca, 0x30d784fccf9fac4df, 0x31913d29640e9f244, 0x29730569c24e6a0b2, 0x273c1659d812f40bf,
  0x22c43958df4e2a763, 0x336782d43fce26780, 0x30f185e490d7c61ec, 0x278c35d9995fef27c, 0x30777f024306367a8, 0x22c53abc35e13f33e, 0x30db3d49cac59675d, 0x252e29614c0a6490c,
  0x24df8d8440a66a536, 0x30d784fccf86367a8, 0x27362c81d3c64a7a6, 0x21ab905c6364886f7, 0x2ff47eac97261e52b, 0x23213d3bf69faefd6, 0x275f4bd82f863c72c, 0x272b1389dc27622cb,
  0x22733b71c2cf062c4, 0x21e11379d4a6cf1aa, 0x276f921c9f2304bdb, 0x224282d1ae8f1837d, 0x231d3d5122a17805b, 0x24df8d8440a66a90c, 0x297b05ec35e13f33e, 0x275e1be9c44ec6779,
  0x272b82d43fe7622cb, 0x30bc821490e3542c4, 0x27531399d566cf0f1, 0x2fda7ebbf5a4f8271, 0x27ab3c61aec7ccff7, 0x252e29614c0a6490c, 0x24df8d8440a66a536, 0x324437b9cd8b2074f,
  0x23223d48c74f5509f, 0x252b26643d52f40c0, 0x330f3a89d0c6fa715, 0x334285e410a26f05a, 0x26b3337c161feefd6, 0x22ca3c1c6fa68328f, 0x22c63d61d849b8773, 0x253629714b0a60532,
  0x27ab26fc6c2205335, 0x22c503c8b2c0f890c, 0x25903a7c91064a7a6, 0x26f739b02ca3227a5, 0x32435ed8784e16783, 0x30bc765cad60bc712, 0x33b27ed3f5dfad0f1, 0x266535099be098ff7,
  0x210585fc2f61aa6bb, 0x33b396b431e3889b9, 0x2ff399fbf8c586751, 0x27408a8490859072b, 0x231d3ad1354e98b8a, 0x313018d9d6463e75b, 0x24dc3bf14ac36b0eb, 0x27ad3ae4c3c64072c,
  0x253629714b0a60532, 0x324426fc6c2205335, 0x20b28c89e94b2074f, 0x27ac16581f12187ab, 0x27133c0c3aa20a2c6, 0x2bc9380af8c3d91ba, 0x237e82f1e6a68527c, 0x305885e4108d7478c,
  0x27549d93f69faefd6, 0x30898acc0f5fee271, 0x20001c014ccf5c438, 0x21c65b487016ee194, 0x27493a11d5ce74b71, 0x313789ac9ecea2744, 0x305e3cd4d0a5ab3b0, 0x272f3589cb5d972b5,
  0x305885e1a5ce6669f, 0x2fda7ebbf5a1e50d8, 0x264837fc0f6102ff7, 0x32bd85f41ba3730f6, 0x32f5864c5761a1089, 0x24841f7cd6a5f319b, 0x31ec8552adc49d2fa, 0x20070ffcbd0c7e14d,
  0x25313d792266cd092, 0x21ad5b7066c000324, 0x295f39d8c8c99eb74, 0x27b02fc43512ca73e, 0x2b800c6800064852d, 0x24c918f931c63a4c6, 0x297139c0c8c99a321, 0x252f3d8825063472c,
  0x21cb5ba06b0000324, 0x296539f0c8c99cb66, 0x20d118e17e12ae746, 0x21058b18dfcd407b2, 0x274496b2dc43909b9, 0x316302d8dfcf67396, 0x26b33379a80f650a1, 0x273d9a0ae0c34f28f,
  0x25910598df4f6931a, 0x29cb3890b36204380, 0x31be96b4d0537279a, 0x32447f0476cf1533f, 0x20b28c89e94b2074f, 0x27af2999eb864a7a6, 0x252f3d894b4f60531, 0x27b47eb4284a6c7ad,
  0x305f3d9c2f06fd05e, 0x20001921d8d2c27b6, 0x231d3bcca3608d3af, 0x23223db9cb2261227, 0x231a19014d458c005, 0x30767f00c90e1431c, 0x32458edbf764b9077, 0x27093971bbce69172,
  0x275b9058c78e5918d, 0x24dc33699343602c9, 0x215392649c923077f, 0x252e29614c93947b8, 0x2fd682141d9fc037f, 0x336f29b9ecdfef0bc, 0x273134b9ccca627af, 0x33418b949163b66a5,
  0x231d3bcbfc0e160f2, 0x252b0d14ebd70473d, 0x21a692e4c3e08d28d, 0x27b610dc1f20af26d, 0x33425e4ce58e86961, 0x26ff81ec1760b102a, 0x2ff889c4342160648, 0x273885ac5846447b7,
  0x26590c79d24e82b81, 0x30f296ac51a3f3135, 0x254e8f3432617d06e, 0x252c2991ee4ada485, 0x307683bbf806fe52e, 0x27b37fbc2f1fad042, 0x31db2989ebe6de537, 0x270a8229ee22e5245,
  0x26bb3329be4f150f1, 0x2fe39d9cb5a389109, 0x273f5b81d12484ff3, 0x3130913ae28e8097a, 0x318d29586d6669373, 0x33a8905cc3c64072c, 0x26620dd192038f25c, 0x311a7eacd00c9a1b0,
  0x27ba223bfe0c8e19d, 0x307683bc3b06fe533, 0x27337fbc2f1fad042, 0x31729229a7ce5e697, 0x21943849cb8dde734, 0x2b710e32da4380b77, 0x27443a49d08eae73a, 0x33b089bc4d64f6751,
  0x319f86c42466852d5, 0x22cb3ba8b0ced502a, 0x278a82ec4ae3730f6, 0x2088975c57676470b, 0x272b26e19b61602c9, 0x24841f789b0bc62c4, 0x24d100014b4f76750, 0x205b7651ef0f60325,
  0x30777f00df97066f9, 0x305d8b949163b7076, 0x2730875c5421610e8, 0x2fda7ebc91238e6f7, 0x304c9b64ec8a6c74e, 0x30bf85ec354d76665, 0x276b3a0431d7161bb, 0x31aa1619d4458a752,
  0x33c894349f059072b, 0x302526a9d31244082, 0x277e3241e363691a8, 0x2171323858224a4dc, 0x26620bbb9cc5ec64d, 0x248988d42ac00e208, 0x252e2992e0dd967bd, 0x25310d214b4f76fe0,
  0x22fb7390bc0a561a2, 0x27be24814d45f2537, 0x30767f00df97072bc, 0x27bc29b1d3a38f1db, 0x2744884adc4dc06f9, 0x33363df927a5ac751, 0x32458edc1d9fc0537, 0x23241649f00cf6ffb,
  0x30767f00c70634320, 0x275b95d45ca48b1db, 0x31ed1911cb235231f, 0x27493a0af00e950b5, 9372] : List Nat).map (expandReplayWord 5)

def c_S3 : List Nat := c_S3_0 ++ c_S3_1 ++ c_S3_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg3 : ∀ a, EntriesSat a c_B3 → EntriesSat a c_B4 :=
  checkSeg_sound c_B3 12 c_S3 c_B4 (by decide +kernel)

def c_S4_0 : List Nat := ([
  0x2fe029714c8ec67c1, 0x27b983b41dca5a7bb, 0x272e8b949163b637f, 0x273d18e9de638e709, 0x27bd8234a3675eb82, 0x274e13acace37afee, 0x27bf02e417cf7c536, 0x33963a1a584f6c325,
  0x30b082ec0aa684bc9, 0x27071649f027650e8, 0x33b389309c4ee0713, 0x272c18fc534e7eff3, 0x32745c09ce22c2322, 0x226e213485e5071b6, 0x231c3e11d445845e3, 0x2fe04b094dc64805d,
  0x322789842860ed077, 0x219199443f241718d, 0x272c86ca5c4e70b80, 0x33401659d82750320, 0x231d3e191223013b2, 0x27308edc1ddfc070b, 0x275e1639d624886f7, 0x22721639f10f062cb,
  0x30767f014dc0b626e, 0x32448edbf5dfb50a1, 0x31261389d50e26781, 0x21bb7f9c702767182, 0x25371921f14e80b8b, 0x30a183bc1d9fc070b, 0x278a8b949163b6fd6, 0x27447f1cb5a2126f9,
  0x324218e9f0e296b70, 0x324437b9cc244f130, 0x308981e816a06e7c2, 0x22ca3c18b1cf890d0, 0x272c1909d8063675d, 0x30777f01c2ca6e7c6, 0x32458ed8c74f87076, 0x32d68849be4f15172,
  0x2b703a244c2484fe3, 0x27093971bdce610df, 0x27c57eb452e143244, 0x205d3dfc1e9ce714a, 0x303d7fbbfbdfbafd5, 0x27831639f121a1089, 0x277332c9e2e3982ca, 0x21674b882663524dc,
  0x2bc03a544e23da65a, 0x296430ac7e6056ff8, 0x32c7905ada0e85146, 0x306e5b39d1a1f9259, 0x254e8f343267050be, 0x252e2991f1cada485, 0x252d3ddc1da0eefe0, 0x27b98e3c5ca48b1db,
  0x32435edcc68f8237f, 0x32d68849be4f1500c, 0x231d3e1c4c2484fe3, 0x336f7651d38a6e7c6, 0x318d2989ebdce42f0, 0x252a248482ca6a2f9, 0x30777f014ccf901ab, 0x27348b949163b7076,
  0x21948e39c24e5c6ef, 0x2b820d2adbc338b77, 0x21c65b487016ea1ae, 0x275739d0dfcf74b71, 0x327b3a89d10e92742, 0x334296acec226f135, 0x22cb3bac0aa33f091, 0x20883859e2a0bb12b,
  0x22f626e19b61602c9, 0x25363a7017dfdd073, 0x30fc8c04ec80b67be, 0x20002979f24891027, 0x20008aa1ec464a4d2, 0x27c72999f20a5e7c9, 0x30768aa41de1d87cb, 0x27cc395491416677d,
  0x29cb389000064837d, 0x2ff096b4d0537279a, 0x27cd3a1a584f6cfe3, 0x27511bf8c90e166fc, 0x307683b8e04f96000, 0x278a99faf2093f154, 0x30bc7eb410816920c, 0x2bdb98d1eda484ff7,
  0x3219916c3ce1e3243, 0x2fda86ac2f617f04c, 0x32278983f5e03d019, 0x309f3841e1220d079, 0x319a86ca5c4e7117b, 0x33a81651e5064072c, 0x24dc3b9c4b52b20c7, 0x2b183c39d24e83340,
  0x302932685c5ce62f6, 0x2fef7eebf5655f135, 0x30f232385825ab08a, 0x328a81942fa0dd0ab, 0x3228863996cb2335d, 0x23243859f3a78c4bf, 0x23813e58000ea237f, 0x249f898490a0ef154,
  0x20b49061e2a67ebc8, 0x296539f455cdf87cd, 0x304b18e17e1702776, 0x33404ab03452bc0a3, 0x27858b3c0a56ce746, 0x2b753e7824a6062c6, 0x31549150dfc6486b3, 0x30bc7eb410a0ef076,
  0x2fd77ed42fe098ff7, 0x25f85c09dd92ca73e, 0x20bd4af028e09631c, 0x31aa814cec668097b, 0x23e605999960cb27c, 0x27851639d5a41a272, 0x26fc1631c20dec7d0, 0x33b48811be46fe6b3,
  0x30bc7eb410a0ec538, 0x30d585ec2fe098ff7, 0x20b28c89e15faefda, 0x30eb35d99960bb150, 0x30c79d9ceca3890e8, 0x22c33a88b14ea4ff3, 0x30dd1641cad714740, 0x277e26a9d32791286,
  0x22f68da46a224a4dc, 0x26470b019342e2e73, 0x30ab7ea99882ef2af, 0x26b318d9f4491311a, 0x30bc7eb410800037f, 0x2fd77ed42fe098ff7, 0x27394bd82f12ce09c, 0x33b08d549ee762757,
  0x23e687b41961b127c, 0x270a1659f4806a272, 0x312d48d01d00006f9, 0x27d390609e416a265, 0x27cb0001d446fe324, 0x30428aa41de0ec381, 0x2fd77ed3fde178fd6, 0x2bc824fc89e261242,
  0x32435edcc68f6d33f, 0x30bf85ec3560990f1, 0x26fd8381f3ce167ce, 0x33b21659f486367d1, 0x22c53a91aec7cd0c7, 0x2ff39d9c710586751, 0x33345c51d012f473f, 0x22c73c08c80e590dd,
  0x205c9a00b20e573a8, 0x20b512fc0a650c919, 0x27d4128c5c8e107d0, 0x237f19299244e40b3, 0x315483b937e5ae6f9, 0x30427eabf75fdeffb, 0x30197ed3fde178fd6, 0x273134b9ccdfaf01e,
  0x310782e9c2cf146a5, 0x331a39ec2c05967d2, 0x30f382643c6486bdb, 0x30bf85ec354d76665, 0x33b3863c71245b219, 0x275223f92fd14c058, 0x224e7f98b0cea22c5, 0x297a39f8b20e56ab7,
  0x315f88d46a61532ba, 0x32d589a9d24e84ff8, 0x264d2a6cd7617d0f2, 0x312e31f8536255174, 0x202a944cbb22b7145, 0x227205a8b28e147d5, 0x30769150dfc64a649, 0x30427eabfee2a9077,
  0x2fd77ed3fde178fd6, 0x276339ea46c4cb107, 0x30f1921c3fc58e072, 0x30c785fc2f61ab04c, 0x27511629d48d763e6, 0x33b31641cae3882c3, 0x297a39fcb7dfe73c8, 0x296539f42a6669157,
  0x22c63eb40e0e5111a, 0x270b1620b08638005, 0x315483bc8a816a2ca, 0x276c4b21ca059072b, 0x26b33eb86d24166fc, 0x264913902d4594270, 0x315483b48a86fe325, 0x2fdd7f7bfece147d5,
  0x2ff785e3f5a084fd5, 0x26bb1f34131faefda, 0x33b3863c71217b0d5, 0x2ff31619d4458a752, 0x33345c51d012f473f, 0x27d67fc446a1bb0a9, 0x317d37e1e0630e2c6, 0x296539f2d9839d157,
  0x20d33269de12ae746, 0x31458974bb225463f, 0x22c73ec001670715b, 0x232505a9c2c638005, 0x2fef7fdc5520ef22a, 0x32978c3a4640b6fdd, 0x21ce8abc5f4df8777, 0x29573a32594e7cb66,
  0x312a31f834cc9a778, 0x33838adc51625d2ec, 0x22ca3859d8cfb2005, 0x30779150c94c920b5, 0x2fd57eebfbdff7154, 0x31388394ebc63a779, 0x29643940b1cfb0ff8, 0x27083c241e60b320b,
  0x27381621f5a2f70d7, 0x31468bec2b24ae971, 0x27da3a34b1d6cc1ce, 0x232532489c816a2ca, 0x30bc7eb410a45437f, 0x331a3ec9c28faaff7, 0x27d782643c6486bdb, 0x26583319f6c080270,
  0x24d826e8b1963231c, 0x27a491539c8c920b5, 0x2fd57eec5520ec4d3, 0x27867fc2cc82f111a, 0x26fc1362590e50b1c, 0x237f1391f7036920b, 0x30761c09f2c000751, 0x306f8604528fa7154,
  0x304283d490800f08c, 0x2fd77ed3fde178fd6, 0x27d499faf2093f130, 0x205d1651f6816920c, 0x277326c9d3625a918, 0x270812a0b1c0b64dc, 0x297139c45ed630787, 0x32673319f6e15919a,
  0x3159832c9f23553b1, 0x28c302009c0871214, 0x33af7f84d0651f22b, 0x29643943fe2271072, 0x305958e05c64171f9, 0x20003a88dfcfba26c, 0x324283b41dc7027cb, 0x304299faf2093f130,
  0x2ff77eb42f0d6272d, 0x27dc83d39ce2947d3, 0x2484355a300060272, 0x32f91639d58594774, 0x24dc3b99364e9b12d, 0x2b183c382cc4f32fa, 0x27db8cd48352e2099, 0x33b156d850e4ce663,
  0x27498e246a8d76243, 0x23253c700006fa7de, 0x237d3ef00023b87cc, 0x31dc0004b661fa7cb, 0x31dc0001ac4fc22ff, 0x31dc0001a7cfc472d, 0x31dc0001a94fc672f, 0x31dc0001a5cfc8731,
  0x31dc0000174fca733, 0x20003a89f98e212d9, 0x200002f9f9cfbb1dc, 0x200013b9fa05c12d9, 0x20002439fa45c32d9, 0x200023d9fa85c52d9, 0x200013a9fac7ab2d9, 0x200002d1fb08f72d9,
  0x27ed8a99f9c0ba7e5, 0x27ee9cb1f98000bc9, 0x274b5e49fb40009b8, 0x29b83f70000d407ef, 0x20003241fc020b1dc, 0x26973f24770d407ef, 0x26b33f89bfc0b47ec, 0x205a3f61a80fde000,
  0x20005601fc8cdf2d9, 0x224b02d1fb0d407ef, 0x26a03f780011607f3, 0x29cb3fa09280b47ec, 0x20ef8ee1accfe2000, 0x2ac03f900008fe7f5, 0x27f2000120cfec148, 0x20001379fdc292ac0,
  0x22733fc01511607f3, 0x27f902aa2c0fe6000, 0x27484e59fd0000bda, 0x30073fc8000ec47fa, 0x27623fd000063a7fb, 0x27fa0002e08ff8779, 0x20004b91ff4e7a762, 0x270a3ff1cf0ec47fa,
  0x21a98aa2e08ff8000, 0x29723fe80006367ff, 0x27fd0000c850000ab, 0x31dc0000c8d0031a0, 0x27f71399fe04ee7e8, 0x27f696c89d4fd626f, 0x26b13f09a7cfc4483, 0x27f002d1fb0d2e7e4,
  0x264e3b8c2d6258648, 0x327b3a49d04eae739, 0x30f286c4b56761135, 0x30c98aec2fa0dd0f6, 0x24841f7cd6a5eb19b, 0x31ec8552adc49d2f9, 0x30927ea98fc29b2fa, 0x200035da008913366,
  0x27f713b9fa0d407ef, 0x22733fc09d4fd626f, 0x247b3f5121cfd32d9, 0x27e22419fd88fe7f5, 0x205a3f61a94fc669f, 0x25719564564c907f0, 0x247d0a009c0870662, 0x24c045a011915c03a,
  0x223f55f88ce2e8481, 0x264d09fc8b2154ac5, 0x2803244c2ae234fd5, 0x31dc35da0080009d3, 0x28030002f890080fd, 0x20003b52014e929d3, 0x20004bd201a00c804, 0x2b8a4039cfced4805,
  0x28083a01da900a000, 0x28098a6a01800031f, 0x31545c5201c000712, 0x28080000c910141bd, 0x23234008c8500031f, 0x272c18d9ffc63a7fb, 0x314a4050001ce680b, 0x232440500012c080c,
  0x26624068338c907f0, 0x297a4030c91014000, 0x280b000001d01c0c1, 0x2e73405c87d01f0b6, 0x247c3312034c907f0, 0x296040600016e2810, 0x20044089d14ea27e6, 0x3327407000d01e000,
  0x2b714080000df2812, 0x27fe982a04c395154, 0x315483b9c4901270a, 0x226f3fb89dcfd11dc, 0x32d913a9fac4e67f8, 0x27ec34f9f88d407ef, 0x2004408b9cd01605a, 0x30873241fc0cc480d,
  0x22ca3c1437a2430b3, 0x31a937f8962399254, 0x275739d457d6ee198, 0x33b089ac9ece92742, 0x31b987b43ca1b12d5, 0x31e6864c57617d06e, 0x32f445700e246f19b, 0x281409ac25157e233,
  0x2815906204c0000b4, 0x27f805a20500002ca, 0x23244051920fe0273, 0x28163ed0c8d0031dc, 0x281205a2050000b19, 0x200026e205c4f66f9, 0x28183b9c1d8594815, 0x2b1940b137102e000,
  575941445616] : List Nat).map (expandReplayWord 5)

def c_S4 : List Nat := c_S4_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg4 : ∀ a, EntriesSat a c_B4 → False :=
  checkLast_sound c_B4 12 c_S4 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg4 a (seg3 a (seg2 a (seg1 a (seg0 a ha))))

end PEqualNP.Outside.V_meta_77098__k8.Positive20NoNot

namespace PEqualNP.Outside.V_meta_77098__k8.FactorWitnesses

open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_77098__k8.FirstBinary

def fn (x : Fin 5 → Bool) : Bool :=
  (997247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 14, 21, 26, 31]

def witnesses : Fin 5 → Fin 5 → Fin 8 → ℕ × ℕ := ![
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(12, 14), (5, 7), (6, 7), (5, 7), (5, 7), (6, 7), (5, 7), (12, 14)], ![(10, 11), (3, 7), (6, 7), (3, 7), (3, 7), (6, 7), (3, 7), (10, 11)], ![(6, 7), (3, 11), (10, 11), (3, 11), (3, 11), (10, 11), (3, 11), (6, 7)], ![(6, 7), (5, 21), (10, 26), (5, 21), (5, 21), (10, 26), (5, 21), (6, 7)]],
  ![![(12, 14), (5, 7), (5, 7), (6, 7), (6, 7), (5, 7), (5, 7), (12, 14)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(9, 11), (3, 7), (5, 7), (3, 7), (3, 7), (5, 7), (3, 7), (9, 11)], ![(5, 7), (3, 11), (9, 11), (3, 11), (3, 11), (9, 11), (3, 11), (5, 7)], ![(5, 7), (10, 26), (5, 21), (5, 7), (5, 7), (5, 21), (10, 26), (5, 7)]],
  ![![(10, 11), (3, 7), (3, 7), (6, 7), (6, 7), (3, 7), (3, 7), (10, 11)], ![(9, 11), (3, 7), (3, 7), (5, 7), (5, 7), (3, 7), (3, 7), (9, 11)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(3, 7), (6, 14), (3, 11), (3, 7), (3, 7), (3, 11), (6, 14), (3, 7)], ![(3, 7), (5, 21), (10, 26), (3, 7), (3, 7), (10, 26), (5, 21), (3, 7)]],
  ![![(6, 7), (3, 11), (3, 11), (10, 11), (10, 11), (3, 11), (3, 11), (6, 7)], ![(5, 7), (3, 11), (3, 11), (9, 11), (9, 11), (3, 11), (3, 11), (5, 7)], ![(3, 7), (6, 14), (3, 7), (3, 11), (3, 11), (3, 7), (6, 14), (3, 7)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(3, 11), (10, 26), (5, 21), (3, 11), (3, 11), (5, 21), (10, 26), (3, 11)]],
  ![![(6, 7), (5, 21), (5, 21), (10, 26), (10, 26), (5, 21), (5, 21), (6, 7)], ![(5, 7), (10, 26), (5, 7), (5, 21), (5, 21), (5, 7), (10, 26), (5, 7)], ![(3, 7), (5, 21), (3, 7), (10, 26), (10, 26), (3, 7), (5, 21), (3, 7)], ![(3, 11), (10, 26), (3, 11), (5, 21), (5, 21), (3, 11), (10, 26), (3, 11)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]]

def index (sa sb : Bool) (op : Fin 2) : Fin 8 :=
  ⟨(if sa then 4 else 0) + (if sb then 2 else 0) + op.val, by
    have := op.isLt
    split <;> split <;> omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : ∀ a b : Fin 5, a ≠ b → ∀ (sa sb : Bool) (op : Fin 2),
    let r := (witnesses a b (index sa sb op)).1
    let t := (witnesses a b (index sa sb op)).2
    r ∈ rows ∧ t ∈ rows ∧ rowFun 5 fn r ≠ rowFun 5 fn t ∧
    (∀ i : Fin 5, i ≠ a → i ≠ b → r.testBit i = t.testBit i) ∧
    gfun op.val (signed sa r a.val) (signed sb r b.val) =
      gfun op.val (signed sa t a.val) (signed sb t b.val) := by
  decide +kernel

theorem noFactor : NoFactor 5 (rowFun 5 fn) (· ∈ rows) := by
  intro a b ha hb hab sa sb op hop
  let A : Fin 5 := ⟨a, ha⟩
  let B : Fin 5 := ⟨b, hb⟩
  let O : Fin 2 := ⟨op, hop⟩
  have hsep : A ≠ B := fun h ↦ hab (congrArg Fin.val h)
  obtain ⟨hr, ht, hdiff, hbit, hv⟩ := checked A B hsep sa sb O
  refine ⟨_, _, hr, ht, hdiff, ?_, hv⟩
  intro i hi hia hib
  exact hbit ⟨i, hi⟩ (fun h ↦ hia (congrArg Fin.val h)) (fun h ↦ hib (congrArg Fin.val h))

end PEqualNP.Outside.V_meta_77098__k8.FactorWitnesses

namespace PEqualNP.Outside.V_meta_77098__k8

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_77098__k8.ReadBudget PEqualNP.Outside.V_meta_77098__k8.FirstBinary

private def criticalRows : Fin 5 → ℕ × ℕ := ![(6, 7), (5, 7), (3, 7), (3, 11), (4, 20)]

set_option maxRecDepth 8192 in
private theorem cofactorEssential : CareEssential 5 (rowFun 5 FactorWitnesses.fn) (· < 32) := by
  have check : ∀ k : Fin 5,
      let r := (criticalRows k).1
      let t := (criticalRows k).2
      r < 32 ∧ t < 32 ∧ rowFun 5 FactorWitnesses.fn r ≠ rowFun 5 FactorWitnesses.fn t ∧
        ∀ i : Fin 5, i ≠ k → r.testBit i = t.testBit i := by decide +kernel
  intro k hk
  let pin : Fin 5 := ⟨k, hk⟩
  obtain ⟨hr, ht, change, bits⟩ := check pin
  exact ⟨(criticalRows pin).1, (criticalRows pin).2, hr, ht, change,
    fun i hi uneq ↦ bits ⟨i, hi⟩ (fun h ↦ uneq (congrArg Fin.val h))⟩

private theorem cofactorExtremes : OneNot.Extremes 5 (rowFun 5 FactorWitnesses.fn) (· < 32) := by
  refine ⟨0, 31, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
  intro i hi
  exact (show ∀ j : Fin 5, (0 : ℕ).testBit j = false ∧ (31 : ℕ).testBit j = true
    from by decide +kernel) ⟨i, hi⟩

private theorem cofactorNeedsNot : CareDecrease 5 (rowFun 5 FactorWitnesses.fn) (· < 32) := by
  obtain ⟨lo, hi, hlo, hhi, hb, ht, bits⟩ := cofactorExtremes
  exact ⟨lo, hi, hlo, hhi, hb, ht, fun i h _ ↦ (bits i h).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem cofactorFloor : ∀ t, HasCircuitSize 5 FactorWitnesses.fn t → 7 ≤ t := by
  classical
  rintro t ⟨C, hFan, hcount, hcompute⟩
  by_contra h
  have bound : C.size ≤ 6 := by omega
  have initial := valid_ofCirc 5 6 (rowFun 5 FactorWitnesses.fn) (· < 32) C hFan bound
    (fun _ _ ↦ hcompute _)
  have existsModel : ∃ m, ∃ M, Valid 5 6 (rowFun 5 FactorWitnesses.fn) (· < 32) M ∧
      meas2 5 6 M = m := ⟨_, _, initial, rfl⟩
  obtain ⟨M, hvalid, minimum⟩ := Nat.find_spec existsModel
  have hmin : ∀ M', Valid 5 6 (rowFun 5 FactorWitnesses.fn) (· < 32) M' →
      meas2 5 6 M' < meas2 5 6 M → False := by
    intro M' valid' smaller
    exact Nat.find_min existsModel (minimum ▸ smaller) ⟨M', valid', rfl⟩
  have normal := nf_of_min2 hvalid hmin
  by_cases many : 2 ≤ (notGates 6 M).card
  · have nodup := (tight_normalForm hvalid normal cofactorEssential (by decide) many).2.2
    have care : ∀ r, r ∈ FactorWitnesses.rows → r < 32 := by decide
    exact no_factor hvalid normal cofactorEssential (by decide) nodup
      (NoFactor.mono FactorWitnesses.noFactor care)
  obtain ⟨p, hp, op⟩ := need_not hvalid cofactorNeedsNot
  have hcard : (notGates 6 M).card ≤ 1 := by omega
  have hpNot : p ∈ notGates 6 M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, op⟩
  have alone (j : ℕ) (hj : j < 6) (hjp : j ≠ p) : M.op j ≠ 3 := by
    intro hnot
    have hjNot : j ∈ notGates 6 M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hnot⟩
    exact hjp (Finset.card_le_one.mp hcard j hjNot p hpNot)
  have care : ∀ r, r ∈ Positive20NoNot.rows → r < 32 := by decide
  have formula : Positive20NoNot.F =
      OneNot.encWithoutNot 5 5 (fun r ↦ !(rowFun 5 FactorWitnesses.fn r)) Positive20NoNot.rows :=
    rfl
  have witness :
      FormulaSat (OneNot.encWithoutNot 5 5 (fun r ↦ !(rowFun 5 FactorWitnesses.fn r))
        Positive20NoNot.rows) :=
    OneNot.complement_sat_without_not (n := 5) (s := 6) (rows := Positive20NoNot.rows)
      care care hvalid normal (lex_of_min2 hvalid hmin) cofactorExtremes hp op alone hmin
  exact Positive20NoNot.unsat (formula.symm ▸ witness)

private def fn6 (x : Fin 6 → Bool) : Bool := (65287976831 : ℕ).testBit (tableIndex x)

private def wiring : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

private def arranged (x : Fin 6 → Bool) : Bool := fn6 (x ∘ wiring)

private theorem dependsOnLast :
    ∃ x : Fin 6 → Bool, arranged (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ arranged x :=
  ⟨fun i ↦ decide (i.val ∈ ([0, 1] : List ℕ)), by decide +kernel⟩

private theorem cofactorNonconstant :
    ∃ y y' : Fin 5 → Bool, arranged (Fin.snoc y false) ≠ arranged (Fin.snoc y' false) :=
  ⟨fun _ ↦ false, fun _ ↦ true, by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem cofactorEq :
    (fun y : Fin 5 → Bool ↦ arranged (Fin.snoc y false)) = FactorWitnesses.fn := by
  have h : ∀ y : Fin 5 → Bool, arranged (Fin.snoc y false) = FactorWitnesses.fn y :=
    by decide +kernel
  exact funext h

theorem lower : ∀ t : ℕ, HasCircuitSize 6
    (fun x : Fin 6 → Bool ↦ (65287976831 : ℕ).testBit (tableIndex x)) t → 8 ≤ t := by
  rintro t ⟨C, hfan, hcount, hcompute⟩
  by_contra hbad
  have small : HasCircuitSize 6 fn6 7 := ⟨C, hfan, hcount.trans (by omega), hcompute⟩
  have hArranged := Relabel.relabel_size wiring fn6 7 small
  have reduced := Restrict.gate_elim 5 arranged false 6 dependsOnLast cofactorNonconstant hArranged
  rw [cofactorEq] at reduced
  have bad := cofactorFloor 6 reduced
  omega

end PEqualNP.Outside.V_meta_77098__k8

theorem PEqualNP.Outside.V_meta_77098__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65287976831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65287976831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77098__k8.upper, PEqualNP.Outside.V_meta_77098__k8.lower⟩
