import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1768

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def col {t k : Nat} (i : Fin t) (r : Fin k) : Bool :=
  r.val.testBit i.val

private def weight {t : Nat} (k : Nat) (i : Fin t) : Nat :=
  ((Finset.univ : Finset (Fin k)).filter (fun r => col i r = true)).card

private def raw {t k : Nat} (r : Fin k) : List Bool :=
  List.ofFn (fun i : Fin t => col i r) ++ [false, true]

private def Joined (t k s : Nat) (x y : Fin k → Bool) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ s ∧
    ∃ a b : Fin (t + 2 + C.size), ∀ r : Fin k,
      (C.wires (raw (t := t) r)).getD a.val false = x r ∧
      (C.wires (raw (t := t) r)).getD b.val false = y r

private def Change {k : Nat} (π : Equiv.Perm (Fin k)) (h : Fin k → Bool)
    (x : Fin k → Bool) (r : Fin k) : Bool :=
  Bool.xor (x (π r)) (h r)

private def constF (k : Nat) (b : Bool) : Fin k → Bool := fun _ => b

private def RawSet (t k : Nat) (f : Fin k → Bool) : Prop :=
  f = constF k false ∨ f = constF k true ∨ ∃ i : Fin t, f = col i

private lemma two_pow_lt_k {t k : Nat} (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k) (i : Fin t) :
    2 ^ i.val < k := by
  have hle : i.val ≤ t - 1 := by omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hle) hk1

private lemma k_pos {t k : Nat} (hk1 : 2 ^ (t - 1) < k) : 0 < k := by
  have h1 : 0 < 2 ^ (t - 1) := Nat.pow_pos (by omega)
  omega

private lemma raw_length {t k : Nat} (r : Fin k) : (raw (t := t) r).length = t + 2 := by
  simp [raw]

private lemma raw_getD_lt {t k : Nat} (r : Fin k) (w : Nat) (hw : w < t) :
    (raw (t := t) r).getD w false = col ⟨w, hw⟩ r := by
  rw [raw, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hw])]
  simp [hw]

private lemma raw_getD_t {t k : Nat} (r : Fin k) :
    (raw (t := t) r).getD t false = false := by
  simp [raw, List.getD_eq_getElem?_getD]

private lemma raw_getD_t1 {t k : Nat} (r : Fin k) :
    (raw (t := t) r).getD (t + 1) false = true := by
  rw [raw, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

private lemma col_zero {t k : Nat} (hk : 0 < k) (i : Fin t) :
    col i ⟨0, hk⟩ = false := by
  simp [col]

private lemma col_unit {t k : Nat} (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k) (i j : Fin t) :
    col j ⟨2 ^ i.val, two_pow_lt_k ht hk1 i⟩ = decide (j = i) := by
  simp only [col, Nat.testBit_two_pow]
  by_cases h : i.val = j.val
  · have hji : j = i := Fin.ext h.symm
    simp [h, hji]
  · have hji : j ≠ i := fun e => h (congrArg Fin.val e).symm
    simp [h, hji]

private lemma col_ne_const {t k : Nat} (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k) (i : Fin t) (b : Bool) :
    col (k := k) i ≠ constF k b := by
  intro heq
  cases b
  · have h1 := congrFun heq ⟨2 ^ i.val, two_pow_lt_k ht hk1 i⟩
    rw [col_unit ht hk1 i i] at h1
    simp [constF] at h1
  · have h0 := congrFun heq ⟨0, k_pos hk1⟩
    rw [col_zero (k_pos hk1) i] at h0
    simp [constF] at h0

private lemma col_injective {t k : Nat} (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k) {i j : Fin t}
    (h : col (k := k) i = col j) : i = j := by
  have h1 := congrFun h ⟨2 ^ i.val, two_pow_lt_k ht hk1 i⟩
  rw [col_unit ht hk1 i i, col_unit ht hk1 i j] at h1
  simp only [decide_true] at h1
  exact (of_decide_eq_true h1.symm).symm

private lemma constF_ne {k : Nat} (hk : 0 < k) : constF k false ≠ constF k true := by
  intro h
  have h0 := congrFun h ⟨0, hk⟩
  simp [constF] at h0

private lemma joined_zero_iff {t k : Nat} (x y : Fin k → Bool) :
    Joined t k 0 x y ↔ RawSet t k x ∧ RawSet t k y := by
  constructor
  · rintro ⟨C, _, _, hsz, a, b, hab⟩
    have hgates : C.gates = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsz)
    have hwires : ∀ r : Fin k, C.wires (raw (t := t) r) = raw (t := t) r := fun r => by
      simp [Circuit.wires, hgates]
    have hmem : ∀ (w : Fin (t + 2 + C.size)) (f : Fin k → Bool),
        (∀ r, (C.wires (raw (t := t) r)).getD w.val false = f r) → RawSet t k f := by
      intro w f hf
      have hw : w.val < t + 2 := by
        have := w.isLt
        have : C.size = 0 := Nat.eq_zero_of_le_zero hsz
        omega
      by_cases h1 : w.val < t
      · right; right
        refine ⟨⟨w.val, h1⟩, funext fun r => ?_⟩
        rw [← hf r, hwires r, raw_getD_lt r w.val h1]
      · by_cases h2 : w.val = t
        · left
          funext r
          rw [← hf r, hwires r, h2, raw_getD_t r]
          rfl
        · right; left
          have h3 : w.val = t + 1 := by omega
          funext r
          rw [← hf r, hwires r, h3, raw_getD_t1 r]
          rfl
    exact ⟨hmem a x (fun r => (hab r).1), hmem b y (fun r => (hab r).2)⟩
  · rintro ⟨hx, hy⟩
    have hidx : ∀ f : Fin k → Bool, RawSet t k f →
        ∃ w : Fin (t + 2 + 0), ∀ r : Fin k, (raw (t := t) r).getD w.val false = f r := by
      intro f hf
      rcases hf with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨⟨t, by omega⟩, fun r => by rw [raw_getD_t]; rfl⟩
      · exact ⟨⟨t + 1, by omega⟩, fun r => by rw [raw_getD_t1]; rfl⟩
      · exact ⟨⟨i.val, by omega⟩, fun r => by rw [raw_getD_lt r i.val i.isLt]⟩
    rcases hidx x hx with ⟨a, ha⟩
    rcases hidx y hy with ⟨b, hb⟩
    refine ⟨⟨[], 0⟩, ?_, ?_, le_rfl, a, b, fun r => ?_⟩
    · intro g hg; simp at hg
    · intro j hj; simp at hj
    · simpa [Circuit.wires] using And.intro (ha r) (hb r)

private lemma xor_not_left (a b : Bool) : Bool.xor (!a) b = !(Bool.xor a b) := by
  cases a <;> cases b <;> rfl

private lemma xor_xor_cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

private lemma xor_eq_iff (a b c : Bool) : Bool.xor a b = c ↔ a = Bool.xor c b := by
  cases a <;> cases b <;> cases c <;> decide

private lemma change_injective {k : Nat} (π : Equiv.Perm (Fin k)) (h : Fin k → Bool) :
    Function.Injective (Change π h) := by
  intro x y hxy
  funext r
  have hr := congrFun hxy (π.symm r)
  simp only [Change, Equiv.apply_symm_apply] at hr
  have := congrArg (fun v => Bool.xor v (h (π.symm r))) hr
  simpa only [xor_xor_cancel] using this

private lemma rawSet_comp_unique {t k : Nat} (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k)
    {f g : Fin k → Bool} (hf : RawSet t k f) (hg : RawSet t k g)
    (hcomp : ∀ r, g r = !(f r)) :
    (f = constF k false ∧ g = constF k true) ∨ (f = constF k true ∧ g = constF k false) := by
  rcases hf with rfl | rfl | ⟨i, rfl⟩
  · left
    refine ⟨rfl, funext fun r => ?_⟩
    rw [hcomp r]; rfl
  · right
    refine ⟨rfl, funext fun r => ?_⟩
    rw [hcomp r]; rfl
  · exfalso
    rcases hg with rfl | rfl | ⟨j, rfl⟩
    · have h1 := hcomp ⟨0, k_pos hk1⟩
      rw [col_zero (k_pos hk1) i] at h1
      simp [constF] at h1
    · have h1 := hcomp ⟨2 ^ i.val, two_pow_lt_k ht hk1 i⟩
      rw [col_unit ht hk1 i i] at h1
      simp [constF] at h1
    · have h1 := hcomp ⟨0, k_pos hk1⟩
      rw [col_zero (k_pos hk1) i, col_zero (k_pos hk1) j] at h1
      simp at h1

private lemma nat_eq_two_pow_sub_one {t m : Nat} (hm : m < 2 ^ t)
    (hbits : ∀ i < t, m.testBit i = true) : m = 2 ^ t - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < t
  · simp [hi, hbits i hi]
  · simp only [hi, decide_false]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma weight_of_full_cube {t : Nat} (i : Fin t) :
    2 * weight (2 ^ t) i = 2 ^ t := by
  let S1 := (Finset.univ : Finset (Fin (2 ^ t))).filter (fun r => col i r = true)
  let S0 := (Finset.univ : Finset (Fin (2 ^ t))).filter (fun r => col i r = false)
  have hpart : S1.card + S0.card = 2 ^ t := by
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]
      intro r hr1 hr0
      have h1 := (Finset.mem_filter.mp hr1).2
      have h0 := (Finset.mem_filter.mp hr0).2
      rw [h1] at h0; cases h0
    have hunion : S1 ∪ S0 = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S0]
      cases col i r <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hlt : ∀ r : Fin (2 ^ t), r.val ^^^ 2 ^ i.val < 2 ^ t := fun r =>
    Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by omega) i.isLt)
  have hbit : ∀ r : Fin (2 ^ t), col i ⟨r.val ^^^ 2 ^ i.val, hlt r⟩ = !(col i r) := fun r => by
    simp only [col, Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases r.val.testBit i.val <;> rfl
  have heq_card : S1.card = S0.card := by
    refine Finset.card_bij (fun r _ => ⟨r.val ^^^ 2 ^ i.val, hlt r⟩) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S0] at hr ⊢
      rw [hbit r, hr]; rfl
    · intro r1 _ r2 _ heq
      have hv : r1.val ^^^ 2 ^ i.val = r2.val ^^^ 2 ^ i.val := congrArg Fin.val heq
      apply Fin.ext
      have := congrArg (fun x => x ^^^ 2 ^ i.val) hv
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
    · intro r hr
      refine ⟨⟨r.val ^^^ 2 ^ i.val, hlt r⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S0] at hr ⊢
        rw [hbit r, hr]; rfl
      · apply Fin.ext
        simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  change 2 * S1.card = 2 ^ t
  omega

private lemma part1_forward {t k : Nat} (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (π : Equiv.Perm (Fin k)) (h : Fin k → Bool)
    (hPres : ∀ s x y, Joined t k s x y ↔ Joined t k s (Change π h x) (Change π h y)) :
    ∃ (b : Bool) (σ : Equiv.Perm (Fin t)), (b = true → k = 2 ^ t) ∧
      (∀ r, h r = b) ∧ (∀ i, weight k i = weight k (σ i)) ∧
      ∀ i r, col i (π r) = Bool.xor (col (σ i) r) b := by
  have hRaw : ∀ x, RawSet t k x → RawSet t k (Change π h x) := by
    intro x hx
    exact ((joined_zero_iff _ _).mp ((hPres 0 x x).mp ((joined_zero_iff x x).mpr ⟨hx, hx⟩))).1
  have hCF_raw : RawSet t k (Change π h (constF k false)) := hRaw _ (Or.inl rfl)
  have hCT_raw : RawSet t k (Change π h (constF k true)) := hRaw _ (Or.inr (Or.inl rfl))
  have hcomp : ∀ r, Change π h (constF k true) r = !(Change π h (constF k false) r) := fun r => by
    simp only [Change, constF, Bool.true_xor, Bool.false_xor]
  have hconst_cases := rawSet_comp_unique ht hk1 hCF_raw hCT_raw hcomp
  have hb_ex : ∃ b : Bool, ∀ r, h r = b := by
    rcases hconst_cases with ⟨h0, _⟩ | ⟨h0, _⟩
    · refine ⟨false, fun r => ?_⟩
      have := congrFun h0 r
      simpa [Change, constF] using this
    · refine ⟨true, fun r => ?_⟩
      have := congrFun h0 r
      simpa [Change, constF] using this
  rcases hb_ex with ⟨b, hb⟩
  have hch_eq : ∀ x r, Change π h x r = Bool.xor (x (π r)) b := fun x r => by
    simp [Change, hb r]
  have hcol_map : ∀ i : Fin t, ∃ j : Fin t, Change π h (col i) = col j := by
    intro i
    have hri := hRaw (col i) (Or.inr (Or.inr ⟨i, rfl⟩))
    rcases hri with h0 | h1 | ⟨j, hj⟩
    · exfalso
      rcases hconst_cases with ⟨hCF, _⟩ | ⟨_, hCT⟩
      · exact col_ne_const ht hk1 i false (change_injective π h (h0.trans hCF.symm))
      · exact col_ne_const ht hk1 i true (change_injective π h (h0.trans hCT.symm))
    · exfalso
      rcases hconst_cases with ⟨_, hCT⟩ | ⟨hCF, _⟩
      · exact col_ne_const ht hk1 i true (change_injective π h (h1.trans hCT.symm))
      · exact col_ne_const ht hk1 i false (change_injective π h (h1.trans hCF.symm))
    · exact ⟨j, hj⟩
  let σfn : Fin t → Fin t := fun i => Classical.choose (hcol_map i)
  have hσ_spec : ∀ i : Fin t, Change π h (col i) = col (σfn i) :=
    fun i => Classical.choose_spec (hcol_map i)
  have hσ_inj : Function.Injective σfn := by
    intro i j hij
    have h1 : Change π h (col i) = Change π h (col j) := by
      rw [hσ_spec i, hσ_spec j, hij]
    exact col_injective ht hk1 (change_injective π h h1)
  let σ : Equiv.Perm (Fin t) := Equiv.ofBijective σfn (Finite.injective_iff_bijective.mp hσ_inj)
  have hcol_rel : ∀ i r, col i (π r) = Bool.xor (col (σ i) r) b := by
    intro i r
    have h1 := congrFun (hσ_spec i) r
    rw [hch_eq] at h1
    exact (xor_eq_iff _ _ _).mp h1
  have hfull : b = true → k = 2 ^ t := by
    intro hbt
    let r0 : Fin k := ⟨0, k_pos hk1⟩
    have hbits : ∀ j < t, (π r0).val.testBit j = true := by
      intro j hj
      have := hcol_rel ⟨j, hj⟩ r0
      rw [hbt, col_zero (k_pos hk1)] at this
      simpa [col] using this
    have hlt2t : (π r0).val < 2 ^ t := lt_of_lt_of_le (π r0).isLt hk2
    have heq2t : (π r0).val = 2 ^ t - 1 := nat_eq_two_pow_sub_one hlt2t hbits
    have hlt_k : 2 ^ t - 1 < k := heq2t ▸ (π r0).isLt
    have hpos : 0 < 2 ^ t := Nat.pow_pos (by omega)
    omega
  have hwt : ∀ i, weight k i = weight k (σ i) := by
    intro i
    cases b with
    | false =>
      refine Finset.card_bij (fun r _ => π.symm r) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have := hcol_rel i (π.symm r)
        simpa [Equiv.apply_symm_apply, hr] using this.symm
      · intro r1 _ r2 _ heq
        exact π.symm.injective heq
      · intro r hr
        refine ⟨π r, ?_, π.symm_apply_apply r⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [hcol_rel i r, hr]
        rfl
    | true =>
      have hk_eq : k = 2 ^ t := hfull rfl
      subst hk_eq
      have h1 := weight_of_full_cube i
      have h2 := weight_of_full_cube (σ i)
      omega
  exact ⟨b, σ, hfull, hb, hwt, hcol_rel⟩

private def renWire (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (w : Nat) : Nat :=
  if hw : w < t then (σ ⟨w, hw⟩).val
  else if w = t then (if b then t + 1 else t)
  else if w = t + 1 then (if b then t else t + 1)
  else w

private lemma renWire_lt (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (m w : Nat)
    (hw : w < t + 2 + m) : renWire t b σ w < t + 2 + m := by
  unfold renWire
  by_cases h1 : w < t
  · simp only [h1, dite_true]; have := (σ ⟨w, h1⟩).isLt; omega
  · simp only [h1, dite_false]
    by_cases h2 : w = t
    · simp only [h2, ite_true]; cases b <;> simp <;> omega
    · simp only [h2, ite_false]
      by_cases h3 : w = t + 1
      · simp only [h3, ite_true]; cases b <;> simp <;> omega
      · simp only [h3, ite_false]; exact hw

private lemma renWire_ge (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (w : Nat)
    (hw : t + 2 ≤ w) : renWire t b σ w = w := by
  unfold renWire
  have h1 : ¬ w < t := by omega
  have h2 : w ≠ t := by omega
  have h3 : w ≠ t + 1 := by omega
  simp [h1, h2, h3]

private def trGate (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (g : Gate) : Gate :=
  if b then
    match g.op with
    | .and => ⟨.or, g.inputs.map (renWire t b σ)⟩
    | .or => ⟨.and, g.inputs.map (renWire t b σ)⟩
    | .not =>
      match g.inputs with
      | [] => ⟨.or, []⟩
      | _ => ⟨.not, g.inputs.map (renWire t b σ)⟩
    | op => ⟨op, g.inputs.map (renWire t b σ)⟩
  else
    ⟨g.op, g.inputs.map (renWire t b σ)⟩

private lemma trGate_fanInTwo (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (trGate t b σ g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (trGate t b σ g).inputs.length ≤ 2 := by
  cases b with
  | false =>
    simpa [trGate] using h
  | true =>
    rcases h with ⟨hop, hlen⟩
    rcases hop with hop | hop | hop
    · simp [trGate, hop, hlen]
    · simp [trGate, hop, hlen]
    · cases h_ins : g.inputs with
      | nil =>
        unfold trGate
        rw [if_pos rfl, hop, h_ins]
        exact ⟨by simp, by simp⟩
      | cons u rest =>
        unfold trGate
        rw [if_pos rfl, hop, h_ins]
        refine ⟨by simp, ?_⟩
        rw [h_ins] at hlen
        simpa using hlen

private lemma trGate_eval_dual (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (t : Nat) (σ : Equiv.Perm (Fin t)) (W W' : List Bool)
    (hmatch : ∀ i ∈ g.inputs, W'.getD (renWire t true σ i) false = !(W.getD i false)) :
    (trGate t true σ g).op.eval ((trGate t true σ g).inputs.map fun i => W'.getD i false) =
      !(g.op.eval (g.inputs.map fun i => W.getD i false)) := by
  have hmap : (g.inputs.map (renWire t true σ)).map (fun i => W'.getD i false) =
      (g.inputs.map fun i => W.getD i false).map (!·) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    exact hmatch i hi
  rcases hop with hop | hop | hop
  · rw [trGate, if_pos rfl, hop]
    simp only [GateOp.eval, hmap]
    induction (g.inputs.map fun i => W.getD i false) with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.any_cons, List.all_cons, id_eq, Bool.not_and, ih]
  · rw [trGate, if_pos rfl, hop]
    simp only [GateOp.eval, hmap]
    induction (g.inputs.map fun i => W.getD i false) with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.any_cons, List.all_cons, id_eq, Bool.not_or, ih]
  · rw [trGate, if_pos rfl, hop]
    cases h_ins : g.inputs with
    | nil => rfl
    | cons u rest =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      have hu : W'.getD (renWire t true σ u) false = !(W.getD u false) :=
        hmatch u (by rw [h_ins]; simp)
      rw [hu]

private lemma trGate_eval_gen (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (W W' : List Bool)
    (hmatch : ∀ i ∈ g.inputs, W'.getD (renWire t b σ i) false = Bool.xor (W.getD i false) b) :
    (trGate t b σ g).op.eval ((trGate t b σ g).inputs.map fun i => W'.getD i false) =
      Bool.xor (g.op.eval (g.inputs.map fun i => W.getD i false)) b := by
  cases b with
  | false =>
    simp only [trGate, Bool.false_eq_true, ite_false, Bool.xor_false, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simpa [Bool.xor_false] using hmatch i hi
  | true =>
    simp only [Bool.xor_true]
    exact trGate_eval_dual g hop t σ W W' (fun i hi => by simpa [Bool.xor_true] using hmatch i hi)

private lemma foldl_trGate (t : Nat) (b : Bool) (σ : Equiv.Perm (Fin t)) (gs : List Gate) :
    ∀ (m : Nat) (W W' : List Bool),
      W.length = t + 2 + m → W'.length = t + 2 + m →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) →
      (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.and, []⟩).inputs, i < t + 2 + m + j) →
      (∀ w < t + 2 + m, W'.getD (renWire t b σ w) false = Bool.xor (W.getD w false) b) →
      ∀ w < t + 2 + m + gs.length,
        ((gs.map (trGate t b σ)).foldl
          (fun s g => s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]) W').getD
            (renWire t b σ w) false =
        Bool.xor ((gs.foldl
          (fun s g => s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]) W).getD w false) b := by
  induction gs with
  | nil =>
    intro m W W' _ _ _ _ hmatch w hw
    simpa using hmatch w hw
  | cons g gs ih =>
    intro m W W' hW hW' hop hrb hmatch w hw
    simp only [List.map_cons, List.foldl_cons]
    have hg_op := hop g (List.mem_cons_self ..)
    have hg_rb : ∀ i ∈ g.inputs, i < t + 2 + m := by
      intro i hi
      have h0 := hrb 0 (by simp) i (by simpa using hi)
      omega
    have hv : (trGate t b σ g).op.eval ((trGate t b σ g).inputs.map fun i => W'.getD i false) =
        Bool.xor (g.op.eval (g.inputs.map fun i => W.getD i false)) b :=
      trGate_eval_gen g hg_op t b σ W W' (fun i hi => hmatch i (hg_rb i hi))
    let v := g.op.eval (g.inputs.map fun i => W.getD i false)
    let v' := (trGate t b σ g).op.eval ((trGate t b σ g).inputs.map fun i => W'.getD i false)
    have hmatch' : ∀ u < t + 2 + (m + 1),
        (W' ++ [v']).getD (renWire t b σ u) false = Bool.xor ((W ++ [v]).getD u false) b := by
      intro u hu
      by_cases hlt : u < t + 2 + m
      · have hren_lt : renWire t b σ u < t + 2 + m := renWire_lt t b σ m u hlt
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : renWire t b σ u < W'.length),
          List.getElem?_append_left (by omega : u < W.length)]
        simpa [List.getD_eq_getElem?_getD] using hmatch u hlt
      · have hueq : u = t + 2 + m := by omega
        subst hueq
        rw [renWire_ge t b σ (t + 2 + m) (by omega)]
        have hlenW : t + 2 + m = W.length := by omega
        have hlenW' : t + 2 + m = W'.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        have h1 : (W' ++ [v'])[t + 2 + m]? = some v' := by
          rw [hlenW', List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have h2 : (W ++ [v])[t + 2 + m]? = some v := by
          rw [hlenW, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        rw [h1, h2]
        simpa [v, v'] using hv
    have hrb' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.and, []⟩).inputs, i < t + 2 + (m + 1) + j := by
      intro j hj i hi
      have h1 := hrb (j + 1) (by simp; omega) i (by simpa using hi)
      omega
    have hw' : w < t + 2 + (m + 1) + gs.length := by simp at hw; omega
    exact ih (m + 1) (W ++ [v]) (W' ++ [v']) (by simp [hW]; omega) (by simp [hW']; omega)
      (fun g' hg' => hop g' (List.mem_cons_of_mem _ hg')) hrb' hmatch' w hw'

private lemma joined_preserve_one_dir {t k : Nat}
    (π : Equiv.Perm (Fin k)) (b : Bool) (σ : Equiv.Perm (Fin t))
    (hcol : ∀ i r, col i (π r) = Bool.xor (col (σ i) r) b)
    (s : Nat) (x y : Fin k → Bool) (hJ : Joined t k s x y) :
    Joined t k s (fun r => Bool.xor (x (π r)) b) (fun r => Bool.xor (y (π r)) b) := by
  rcases hJ with ⟨C, hF2, hRB, hsz, a, bw, hab⟩
  let C' : Circuit := ⟨C.gates.map (trGate t b σ), 0⟩
  have hsz' : C'.size = C.size := by simp [C', Circuit.size]
  have hF2' : FanInTwo C' := by
    intro g' hg'
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    exact trGate_fanInTwo t b σ g (hF2 g hg)
  have hRB' : ReadsBack (t + 2) C' := by
    intro j hj i hi
    have hjC : j < C.gates.length := by simpa [C'] using hj
    have hgate : gateAt C' j = trGate t b σ (gateAt C j) := by
      simp only [gateAt, C', List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem hjC]
      rfl
    rw [hgate] at hi
    have hsub : i ∈ (gateAt C j).inputs.map (renWire t b σ) := by
      unfold trGate at hi
      cases b
      · simpa using hi
      · simp only [ite_true] at hi
        cases hop : (gateAt C j).op <;> simp only [hop] at hi
        · exact hi
        · exact hi
        · cases hins : (gateAt C j).inputs with
          | nil => simp [hins] at hi
          | cons u rest =>
            simp only [hins] at hi ⊢
            exact hi
        · exact hi
        · exact hi
    rcases List.mem_map.mp hsub with ⟨u, hu, rfl⟩
    exact renWire_lt t b σ j u (hRB j hjC u hu)
  have ha' : renWire t b σ a.val < t + 2 + C'.size := by
    rw [hsz']; exact renWire_lt t b σ C.size a.val a.isLt
  have hb' : renWire t b σ bw.val < t + 2 + C'.size := by
    rw [hsz']; exact renWire_lt t b σ C.size bw.val bw.isLt
  refine ⟨C', hF2', hRB', by omega, ⟨renWire t b σ a.val, ha'⟩, ⟨renWire t b σ bw.val, hb'⟩, ?_⟩
  intro r
  have hinit : ∀ w < t + 2 + 0,
      (raw (t := t) r).getD (renWire t b σ w) false =
        Bool.xor ((raw (t := t) (π r)).getD w false) b := by
    intro w hw
    by_cases h1 : w < t
    · have hren : renWire t b σ w = (σ ⟨w, h1⟩).val := by simp [renWire, h1]
      rw [hren, raw_getD_lt r _ (σ ⟨w, h1⟩).isLt, raw_getD_lt (π r) w h1, hcol ⟨w, h1⟩ r,
        xor_xor_cancel]
    · by_cases h2 : w = t
      · subst w
        have hren : renWire t b σ t = if b then t + 1 else t := by simp [renWire]
        rw [hren, raw_getD_t]
        cases b
        · simp only [Bool.false_eq_true, ite_false]; rw [raw_getD_t]; rfl
        · simp only [ite_true]; rw [raw_getD_t1]; rfl
      · have h3 : w = t + 1 := by omega
        subst w
        have hren : renWire t b σ (t + 1) = if b then t else t + 1 := by
          have hn1 : ¬ t + 1 < t := by omega
          simp [renWire, hn1]
        rw [hren, raw_getD_t1]
        cases b
        · simp only [Bool.false_eq_true, ite_false]; rw [raw_getD_t1]; rfl
        · simp only [ite_true]; rw [raw_getD_t]; rfl
  have hrb_gs : ∀ j < C.gates.length, ∀ i ∈ (C.gates.getD j ⟨.and, []⟩).inputs, i < t + 2 + 0 + j := by
    intro j hj i hi
    have hgj : C.gates.getD j ⟨.and, []⟩ = gateAt C j := by
      simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgj] at hi
    simpa using hRB j hj i hi
  have hfold := foldl_trGate t b σ C.gates 0 (raw (t := t) (π r)) (raw (t := t) r)
    (by simp [raw]) (by simp [raw]) (fun g hg => (hF2 g hg).1) hrb_gs hinit
  constructor
  · have hfa := hfold a.val (by simpa [Circuit.size] using a.isLt)
    change ((C.gates.map (trGate t b σ)).foldl
      (fun s g => s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]) (raw (t := t) r)).getD
        (renWire t b σ a.val) false = Bool.xor (x (π r)) b
    rw [hfa]
    exact congrArg (fun v => Bool.xor v b) (hab (π r)).1
  · have hfb := hfold bw.val (by simpa [Circuit.size] using bw.isLt)
    change ((C.gates.map (trGate t b σ)).foldl
      (fun s g => s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]) (raw (t := t) r)).getD
        (renWire t b σ bw.val) false = Bool.xor (y (π r)) b
    rw [hfb]
    exact congrArg (fun v => Bool.xor v b) (hab (π r)).2

private lemma part1_backward {t k : Nat}
    (π : Equiv.Perm (Fin k)) (h : Fin k → Bool) (b : Bool) (σ : Equiv.Perm (Fin t))
    (hh : ∀ r, h r = b) (hcol : ∀ i r, col i (π r) = Bool.xor (col (σ i) r) b) :
    ∀ s x y, Joined t k s x y ↔ Joined t k s (Change π h x) (Change π h y) := by
  have hch : ∀ x, Change π h x = fun r => Bool.xor (x (π r)) b := fun x =>
    funext fun r => by simp [Change, hh r]
  have hcol_inv : ∀ i r, col i (π.symm r) = Bool.xor (col (σ.symm i) r) b := by
    intro i r
    have h1 := hcol (σ.symm i) (π.symm r)
    simp only [Equiv.apply_symm_apply] at h1
    exact ((xor_eq_iff _ _ _).mp h1.symm)
  intro s x y
  constructor
  · intro hJ
    rw [hch x, hch y]
    exact joined_preserve_one_dir π b σ hcol s x y hJ
  · intro hJ
    rw [hch x, hch y] at hJ
    have hback := joined_preserve_one_dir π.symm b σ.symm hcol_inv s _ _ hJ
    have hx : (fun r => Bool.xor (Bool.xor (x (π (π.symm r))) b) b) = x :=
      funext fun r => by simp [Equiv.apply_symm_apply, xor_xor_cancel]
    have hy : (fun r => Bool.xor (Bool.xor (y (π (π.symm r))) b) b) = y :=
      funext fun r => by simp [Equiv.apply_symm_apply, xor_xor_cancel]
    rwa [hx, hy] at hback

private def swapBits (i j m : Nat) : Nat :=
  if m.testBit i = m.testBit j then m else (m ^^^ (2 ^ i)) ^^^ (2 ^ j)

private lemma swapBits_testBit (i j m l : Nat) :
    (swapBits i j m).testBit l = m.testBit (if l = i then j else if l = j then i else l) := by
  unfold swapBits
  by_cases h : m.testBit i = m.testBit j
  · simp only [h, ite_true]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, ← h]
    · rfl
  · simp only [h, ite_false, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hli : l = i
    · subst l
      have hij : i ≠ j := fun e => h (by rw [e])
      have hji : j ≠ i := Ne.symm hij
      simp only [ite_true, hij, hji, decide_false, decide_true, Bool.xor_false, Bool.xor_true]
      cases hi : m.testBit i <;> cases hj : m.testBit j <;> simp_all
    · by_cases hlj : l = j
      · subst l
        have hji : j ≠ i := hli
        have hij : i ≠ j := Ne.symm hji
        simp only [hji, ite_false, ite_true, hij, decide_false, decide_true, Bool.xor_false,
          Bool.xor_true]
        cases hi : m.testBit i <;> cases hj : m.testBit j <;> simp_all
      · have h1 : i ≠ l := Ne.symm hli
        have h2 : j ≠ l := Ne.symm hlj
        simp [hli, hlj, h1, h2]

private lemma swapBits_invol (i j m : Nat) : swapBits i j (swapBits i j m) = m := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [swapBits_testBit, swapBits_testBit]
  split_ifs <;> simp_all

private lemma nat_lt_of_hi_bit : ∀ (j a b : Nat),
    (∀ l, j < l → a.testBit l = b.testBit l) →
    a.testBit j = false → b.testBit j = true → a < b := by
  intro j
  induction j with
  | zero =>
    intro a b hhi ha hb
    have hdiv : a / 2 = b / 2 := by
      apply Nat.eq_of_testBit_eq
      intro l
      have := hhi (l + 1) (by omega)
      simpa [Nat.testBit_succ] using this
    have ham : a % 2 = 0 := by
      have : a.testBit 0 = decide (a % 2 = 1) := by simp [Nat.testBit_zero]
      rw [ha] at this
      have : a % 2 ≠ 1 := of_decide_eq_false this.symm
      omega
    have hbm : b % 2 = 1 := by
      have : b.testBit 0 = decide (b % 2 = 1) := by simp [Nat.testBit_zero]
      rw [hb] at this
      exact of_decide_eq_true this.symm
    omega
  | succ j ih =>
    intro a b hhi ha hb
    have hdiv : a / 2 < b / 2 := by
      apply ih (a / 2) (b / 2)
      · intro l hl
        have := hhi (l + 1) (by omega)
        simpa [Nat.testBit_succ] using this
      · simpa [Nat.testBit_succ] using ha
      · simpa [Nat.testBit_succ] using hb
    omega

private lemma swapBits_lt {i j m : Nat} (hij : i < j)
    (hi : m.testBit i = false) (hj : m.testBit j = true) :
    swapBits i j m < m := by
  apply nat_lt_of_hi_bit j (swapBits i j m) m
  · intro l hl
    rw [swapBits_testBit]
    have h1 : l ≠ i := by omega
    have h2 : l ≠ j := by omega
    simp [h1, h2]
  · rw [swapBits_testBit]
    have hji : j ≠ i := by omega
    simp [hji, hi]
  · exact hj

private lemma lift_swap {t k : Nat} (a b : Fin t) (hab : a.val < b.val)
    (hwt : weight k a = weight k b) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i r, col i (τ r) = col (Equiv.swap a b i) r := by
  let S11 := (Finset.univ : Finset (Fin k)).filter (fun r => col a r = true ∧ col b r = true)
  let S10 := (Finset.univ : Finset (Fin k)).filter (fun r => col a r = true ∧ col b r = false)
  let S01 := (Finset.univ : Finset (Fin k)).filter (fun r => col a r = false ∧ col b r = true)
  have hwa : weight k a = S11.card + S10.card := by
    have hd : Disjoint S11 S10 := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2.2
      have hb2 := (Finset.mem_filter.mp h2).2.2
      rw [hb1] at hb2; cases hb2
    rw [← Finset.card_union_of_disjoint hd]
    unfold weight
    congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S11, S10]
    cases col b r <;> simp
  have hwb : weight k b = S11.card + S01.card := by
    have hd : Disjoint S11 S01 := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2.1
      have ha2 := (Finset.mem_filter.mp h2).2.1
      rw [ha1] at ha2; cases ha2
    rw [← Finset.card_union_of_disjoint hd]
    unfold weight
    congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S11, S01]
    cases col a r <;> simp
  have hcard : S01.card = S10.card := by omega
  have h01_lt : ∀ r : Fin k, r ∈ S01 → swapBits a.val b.val r.val < k := by
    intro r hr
    have hmem := (Finset.mem_filter.mp hr).2
    exact lt_trans (swapBits_lt hab hmem.1 hmem.2) r.isLt
  let img01 : Finset (Fin k) := S01.attach.image (fun r => ⟨swapBits a.val b.val r.1.val, h01_lt r.1 r.2⟩)
  have himg_sub : img01 ⊆ S10 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨r, hr⟩, _, rfl⟩
    have hmem := (Finset.mem_filter.mp hr).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · change (swapBits a.val b.val r.val).testBit a.val = true
      rw [swapBits_testBit]; simp only [ite_true]; exact hmem.2
    · change (swapBits a.val b.val r.val).testBit b.val = false
      rw [swapBits_testBit]
      have hne : b.val ≠ a.val := by omega
      simp only [hne, ite_false, ite_true]; exact hmem.1
  have himg_card : img01.card = S01.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      apply Subtype.ext
      apply Fin.ext
      have hv : swapBits a.val b.val x.1.val = swapBits a.val b.val y.1.val := congrArg Fin.val hxy
      have := congrArg (swapBits a.val b.val) hv
      simpa only [swapBits_invol] using this
  have himg_eq : img01 = S10 := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hall_lt : ∀ r : Fin k, swapBits a.val b.val r.val < k := by
    intro r
    cases ha : col a r <;> cases hb : col b r
    · simp only [swapBits, col] at ha hb ⊢
      rw [ha, hb]; simp [r.isLt]
    · exact h01_lt r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ha, hb⟩)
    · have hr10 : r ∈ img01 := himg_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, ha, hb⟩
      rcases Finset.mem_image.mp hr10 with ⟨⟨r', _⟩, _, hreq⟩
      have hv : swapBits a.val b.val r'.val = r.val := congrArg Fin.val hreq
      rw [← hv, swapBits_invol]
      exact r'.isLt
    · simp only [swapBits, col] at ha hb ⊢
      rw [ha, hb]; simp [r.isLt]
  let f : Fin k → Fin k := fun r => ⟨swapBits a.val b.val r.val, hall_lt r⟩
  have hfinv : Function.LeftInverse f f := fun r => Fin.ext (swapBits_invol a.val b.val r.val)
  let τ : Equiv.Perm (Fin k) := ⟨f, f, hfinv, hfinv⟩
  refine ⟨τ, fun i r => ?_⟩
  change (swapBits a.val b.val r.val).testBit i.val = r.val.testBit (Equiv.swap a b i).val
  rw [swapBits_testBit]
  by_cases hia : i = a
  · subst i; simp [Equiv.swap_apply_left]
  · by_cases hib : i = b
    · subst i
      have hne : b.val ≠ a.val := by omega
      simp [hne, Equiv.swap_apply_right]
    · have h1 : i.val ≠ a.val := fun e => hia (Fin.ext e)
      have h2 : i.val ≠ b.val := fun e => hib (Fin.ext e)
      simp [h1, h2, Equiv.swap_apply_of_ne_of_ne hia hib]

private lemma lift_swap_any {t k : Nat} (a b : Fin t) (hwt : weight k a = weight k b) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i r, col i (τ r) = col (Equiv.swap a b i) r := by
  by_cases h : a.val < b.val
  · exact lift_swap a b h hwt
  · by_cases heq : a = b
    · subst heq
      exact ⟨Equiv.refl (Fin k), fun i r => by simp⟩
    · have hlt : b.val < a.val := by
        have hne : a.val ≠ b.val := fun e => heq (Fin.ext e)
        omega
      rcases lift_swap b a hlt hwt.symm with ⟨τ, hτ⟩
      refine ⟨τ, fun i r => ?_⟩
      rw [hτ i r, Equiv.swap_comm]

private lemma part2_lift {t k : Nat} (σ : Equiv.Perm (Fin t))
    (hwt : ∀ i, weight k i = weight k (σ i)) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i r, col i (τ r) = col (σ i) r := by
  suffices h : ∀ (m : Nat) (σ : Equiv.Perm (Fin t)),
      ((Finset.univ : Finset (Fin t)).filter (fun i => σ i ≠ i)).card ≤ m →
      (∀ i, weight k i = weight k (σ i)) →
      ∃ τ : Equiv.Perm (Fin k), ∀ i r, col i (τ r) = col (σ i) r from
    h _ σ le_rfl hwt
  intro m
  induction m with
  | zero =>
    intro σ hm _
    have hemp : (Finset.univ : Finset (Fin t)).filter (fun i => σ i ≠ i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    refine ⟨Equiv.refl (Fin k), fun i r => ?_⟩
    have hfix : σ i = i := by
      by_contra hne
      have : i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => σ i ≠ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    simp [hfix]
  | succ m ih =>
    intro σ hm hwt
    let S := (Finset.univ : Finset (Fin t)).filter (fun i => σ i ≠ i)
    by_cases hemp : S = ∅
    · exact ih σ (by simp [S, hemp]) hwt
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨a, ha⟩
      have ha_ne : σ a ≠ a := (Finset.mem_filter.mp ha).2
      let b := σ a
      let sw : Equiv.Perm (Fin t) := Equiv.swap a b
      have hwt_ab : weight k a = weight k b := hwt a
      rcases lift_swap_any a b hwt_ab with ⟨τ₁, hτ₁⟩
      let σ' : Equiv.Perm (Fin t) := σ.trans sw
      have hwt' : ∀ i, weight k i = weight k (σ' i) := by
        intro i
        have hsw_wt : ∀ x, weight k (sw x) = weight k x := by
          intro x
          by_cases hxa : x = a
          · subst hxa; simp [sw, hwt_ab]
          · by_cases hxb : x = b
            · subst hxb; simp [sw, hwt_ab]
            · simp [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        change weight k i = weight k (sw (σ i))
        rw [hsw_wt, hwt i]
      let S' := (Finset.univ : Finset (Fin t)).filter (fun i => σ' i ≠ i)
      have hS'_sub : S' ⊆ S.erase a := by
        intro i hi
        have hi' : sw (σ i) ≠ i := (Finset.mem_filter.mp hi).2
        have hia : i ≠ a := by
          intro hia; subst hia
          exact hi' (by simp [sw, b])
        have hσi_ne : σ i ≠ i := by
          intro hfix
          have hib : i ≠ b := by
            intro hib
            have : σ i = σ a := hfix.trans hib
            exact hia (σ.injective this)
          exact hi' (by rw [hfix, Equiv.swap_apply_of_ne_of_ne hia hib])
        exact Finset.mem_erase.mpr ⟨hia, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσi_ne⟩⟩
      have hcard' : S'.card ≤ m := by
        have hS_le : S.card ≤ m + 1 := hm
        have h1 : S'.card ≤ (S.erase a).card := Finset.card_le_card hS'_sub
        have h2 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        have h3 : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      rcases ih σ' hcard' hwt' with ⟨τ₂, hτ₂⟩
      refine ⟨τ₁.trans τ₂, fun i r => ?_⟩
      change col i (τ₂ (τ₁ r)) = col (σ i) r
      rw [hτ₂ i (τ₁ r), hτ₁ (σ' i) r]
      change col (sw (sw (σ i))) r = col (σ i) r
      simp [sw]

private theorem main_thm (t k : Nat) (ht : 0 < t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (π : Equiv.Perm (Fin k)) (h : Fin k → Bool) :
    ((∀ s x y, Joined t k s x y ↔ Joined t k s (Change π h x) (Change π h y)) ↔
      ∃ (b : Bool) (σ : Equiv.Perm (Fin t)), (b = true → k = 2 ^ t) ∧
        (∀ r, h r = b) ∧ (∀ i, weight k i = weight k (σ i)) ∧
        ∀ i r, col i (π r) = Bool.xor (col (σ i) r) b) ∧
    (∀ σ : Equiv.Perm (Fin t), (∀ i, weight k i = weight k (σ i)) →
      ∃ τ : Equiv.Perm (Fin k), ∀ i r, col i (τ r) = col (σ i) r) := by
  constructor
  · constructor
    · exact part1_forward ht hk1 hk2 π h
    · rintro ⟨b, σ, _, hh, _, hcol⟩
      exact part1_backward π h b σ hh hcol
  · intro σ hwt
    exact part2_lift σ hwt

end PEqualNP.Outside.L_lib_1768

theorem PEqualNP.Outside.L_lib_1768 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t k : Nat), 0 < t → 2^(t-1) < k → k ≤ 2^t →
  let col := fun (i : Fin t) (r : Fin k) => r.val.testBit i.val
  let weight := fun i => ((Finset.univ : Finset (Fin k)).filter (fun r => col i r = true)).card
  let cube := (Fin k → Bool)
  let raw := fun r => List.ofFn (fun i : Fin t => col i r) ++ [false,true]
  let joined := fun (s : Nat) (x y : cube) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
      C.size ≤ s ∧ ∃ a b : Fin (t+2+C.size), ∀ r,
        (C.wires (raw r)).getD a.val false = x r ∧ (C.wires (raw r)).getD b.val false = y r
  ∀ (π : Equiv.Perm (Fin k)) (h : cube),
    let change := fun (x : cube) (r : Fin k) => Bool.xor (x (π r)) (h r)
    ((∀ s x y, joined s x y ↔ joined s (change x) (change y)) ↔
      ∃ (b : Bool) (σ : Equiv.Perm (Fin t)), (b = true → k = 2^t) ∧
        (∀ r, h r = b) ∧ (∀ i, weight i = weight (σ i)) ∧
        ∀ i r, col i (π r) = Bool.xor (col (σ i) r) b) ∧
    (∀ σ : Equiv.Perm (Fin t), (∀ i, weight i = weight (σ i)) →
      ∃ τ : Equiv.Perm (Fin k), ∀ i r, col i (τ r) = col (σ i) r)) := by
  intro t k ht hk1 hk2 col weight cube raw joined π h change
  have hW : ∀ i : Fin t, weight i = PEqualNP.Outside.L_lib_1768.weight k i := fun i => by
    dsimp only [weight, PEqualNP.Outside.L_lib_1768.weight]
    congr 1
    ext r
    rw [@Finset.mem_filter _ _ (fun a => Classical.propDecidable (col i a = true)), Finset.mem_filter]
    rfl
  have hM := PEqualNP.Outside.L_lib_1768.main_thm t k ht hk1 hk2 π h
  constructor
  · constructor
    · intro hPres
      rcases hM.1.mp hPres with ⟨b, σ, h1, h2, h3, h4⟩
      exact ⟨b, σ, h1, h2, fun i => by rw [hW i, hW (σ i)]; exact h3 i, h4⟩
    · rintro ⟨b, σ, h1, h2, h3, h4⟩
      exact hM.1.mpr ⟨b, σ, h1, h2, fun i => by rw [← hW i, ← hW (σ i)]; exact h3 i, h4⟩
  · intro σ hwt
    exact hM.2 σ (fun i => by rw [← hW i, ← hW (σ i)]; exact hwt i)
