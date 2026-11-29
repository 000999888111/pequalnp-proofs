import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75396__k8.Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f (x : Fin 6 → Bool) : Bool := (18374403814971080362 : ℕ).testBit (tableIndex x)
def g (x : Fin 5 → Bool) : Bool := (4008241888 : ℕ).testBit (tableIndex x)

def shiftZero (j k : ℕ) := if k = 0 then 5+j else k-1

def co (M : Model) : Model where
  op := M.op
  s1 j := shiftZero j (M.s1 j)
  s2 j := shiftZero j (M.s2 j)
  so := shiftZero 7 M.so
  w j r := M.w j (2*r)

lemma shiftZero_le {j k : ℕ} (h : k ≤ 6+j) : shiftZero j k ≤ 5+j := by
  unfold shiftZero
  split <;> omega

lemma bit_shift_zero (r : Fin 32) (k : Fin 6) :
    (2*r.val).testBit k.val = (if k.val = 0 then false else r.val.testBit (k.val-1)) := by
  revert k r
  decide +kernel

lemma co_sv {M : Model} {j k r : ℕ} (h : k ≤ 6+j) (hr : r < 32) :
    (co M).sv 5 j (shiftZero j k) r = M.sv 6 j k (2*r) := by
  by_cases h0 : k = 0
  · subst k
    simp [Model.sv, shiftZero]
  by_cases hk : k < 6
  · have h5 : k-1 < 5 := by omega
    simp only [Model.sv, shiftZero, if_neg h0, if_pos h5, if_pos hk]
    simpa only [if_neg h0] using (bit_shift_zero ⟨r,hr⟩ ⟨k,hk⟩).symm
  · have hn : ¬ k-1 < 5 := by omega
    have e : k - 1 - 5 = k - 6 := by omega
    simp only [Model.sv, shiftZero, if_neg h0, if_neg hk, if_neg hn, co, e]
    by_cases hj : k < 6+j <;> simp [hj, show k-1 < 5+j ↔ k < 6+j by omega]

lemma co_row : ∀ r : Fin 32, rowFun 6 f (2*r.val) = rowFun 5 g r.val := by decide +kernel

lemma co_valid {M : Model} (h : Valid 6 7 (rowFun 6 f) (· < 64) M) :
    Valid 5 7 (rowFun 5 g) (· < 32) (co M) where
  op_lt := h.op_lt
  not_eq j hj he := by simp only [co]; rw [h.not_eq j hj he]
  s1_le j hj := shiftZero_le (h.s1_le j hj)
  s2_le j hj := shiftZero_le (h.s2_le j hj)
  so_le := shiftZero_le h.so_le
  w_eq j hj r hr := by
    rw [show (co M).s1 j = shiftZero j (M.s1 j) by rfl,
        show (co M).s2 j = shiftZero j (M.s2 j) by rfl,
        co_sv (h.s1_le j hj) hr, co_sv (h.s2_le j hj) hr]
    exact h.w_eq j hj _ (by omega)
  out_eq r hr := by
    rw [show (co M).so = shiftZero 7 M.so by rfl, co_sv h.so_le hr,
        h.out_eq _ (by omega)]
    exact co_row ⟨r,hr⟩

lemma must_read {M : Model} (h : Valid 6 7 (rowFun 6 f) (· < 64) M) :
    ∃ j < 7, M.s1 j = 0 ∨ M.s2 j = 0 := by
  by_contra hn
  push_neg at hn
  have hov : M.so ≠ 0 := by
    intro he
    have r := h.out_eq 10 (by decide)
    rw [he] at r
    exact (by decide : ¬ (false = rowFun 6 f 10)) (by simpa [Model.sv] using r)
  have sv_eq (j k : ℕ) (hk : k ≠ 0)
      (ih : ∀ i < j, M.w i 0 = M.w i 1) : M.sv 6 j k 0 = M.sv 6 j k 1 := by
    unfold Model.sv
    split
    · rw [Nat.zero_testBit]
      have hh : ∀ a : Fin 6, a.val ≠ 0 → (1 : ℕ).testBit a.val = false := by decide
      exact (hh ⟨k, by assumption⟩ hk).symm
    · split
      · exact ih (k-6) (by omega)
      · rfl
  have gvals : ∀ j < 7, M.w j 0 = M.w j 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      rw [h.w_eq j hj 0 (by decide), h.w_eq j hj 1 (by decide),
          sv_eq j _ (hn j hj).1 (fun i hi => ih i hi (by omega)),
          sv_eq j _ (hn j hj).2 (fun i hi => ih i hi (by omega))]
  have hh := sv_eq 7 M.so hov gvals
  rw [h.out_eq 0 (by decide), h.out_eq 1 (by decide)] at hh
  exact (by decide : ¬ (rowFun 6 f 0 = rowFun 6 f 1)) hh

lemma existsPad {M : Model} (h : Valid 6 7 (rowFun 6 f) (· < 64) M) :
    ∃ N, Valid 5 7 (rowFun 5 g) (· < 32) N ∧ N.pad 5 0 := by
  obtain ⟨j,hj,hreads⟩ := must_read h
  have hfalse : (∀ r < 32, (co M).sv 5 j ((co M).s1 j) r = false) ∨
      (∀ r < 32, (co M).sv 5 j ((co M).s2 j) r = false) := by
    rcases hreads with h0|h0
    · exact .inl fun r _ => by simp [co, shiftZero, h0, Model.sv]
    · exact .inr fun r _ => by simp [co, shiftZero, h0, Model.sv]
  obtain ⟨t,ht,he⟩ := false_src (co_valid h) hj hfalse
  exact ⟨_, valid_mv (co_valid h) hj ht (fun _ => he), pad_mv0⟩

lemma less_with_pad {M N : Model} (hN : Valid 5 7 (rowFun 5 g) (· < 32) N)
    (hpad : N.pad 5 0) (hnone : ∀ j < 7, ¬ M.pad 5 j) :
    meas2 5 7 N < meas2 5 7 M := by
  have hu : muf 7 (ind 5 N) < muf 7 (ind 5 M) := by
    unfold muf
    apply Finset.sum_lt_sum
    · intro j hj
      have hlt := Finset.mem_range.mp hj
      rw [show ind 5 M j = 1 by simp [ind, hnone j hlt]]
      by_cases h : N.pad 5 j <;> simp [ind, h]
    · exact ⟨0, by decide, by simp [ind, hpad, hnone 0 (by decide)]⟩
  have hm : muf 7 (ind 5 N) + 1 ≤ muf 7 (ind 5 M) := by omega
  have hb := lexWord_lt_pow hN
  unfold meas2
  calc
    _ < lexB 5 7 ^ 7 * muf 7 (ind 5 N) + lexB 5 7 ^ 7 := Nat.add_lt_add_left hb _
    _ = lexB 5 7 ^ 7 * (muf 7 (ind 5 N) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ lexB 5 7 ^ 7 * muf 7 (ind 5 M) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := Nat.le_add_right _ _

lemma exists_nf_with_pad (N : Model) (hN : Valid 5 7 (rowFun 5 g) (· < 32) N)
    (hpad : N.pad 5 0) : ∃ M, Valid 5 7 (rowFun 5 g) (· < 32) M ∧ NF 5 7 M ∧ M.pad 5 0 := by
  classical
  have hex : ∃ m, ∃ M, Valid 5 7 (rowFun 5 g) (· < 32) M ∧ meas2 5 7 M = m :=
    ⟨_, N, hN, rfl⟩
  obtain ⟨M, hM, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid 5 7 (rowFun 5 g) (· < 32) M' → meas2 5 7 M' < meas2 5 7 M → False := by
    intro M' hv hlt
    exact Nat.find_min hex (hm ▸ hlt) ⟨M', hv, rfl⟩
  have hn := nf_of_min2 hM hmin
  have hdown : ∀ j < 7, M.pad 5 j → M.pad 5 0 := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih => exact fun hj hp => ih (by omega) (hn.pre j hj hp)
  refine ⟨M,hM,hn,?_⟩
  by_contra h0
  exact hmin _ hN (less_with_pad hN hpad (fun j hj hp => h0 (hdown j hj hp)))

def trimIdx (k : ℕ) := if k < 5 then k else k-1

def trim (M : Model) : Model where
  op j := M.op (j+1)
  s1 j := trimIdx (M.s1 (j+1))
  s2 j := trimIdx (M.s2 (j+1))
  so := trimIdx M.so
  w j := M.w (j+1)

lemma trimIdx_le {k j : ℕ} (h : k ≤ 5+(j+1)) : trimIdx k ≤ 5+j := by
  unfold trimIdx
  split <;> omega

lemma sv_trim {M : Model} {j k r : ℕ} (h : k ≠ 5) :
    (trim M).sv 5 j (trimIdx k) r = M.sv 5 (j+1) k r := by
  by_cases h0 : k < 5
  · simp [Model.sv, trimIdx, h0]
  · have h1 : ¬ k-1 < 5 := by omega
    have h2 : k-1 < 5+j ↔ k < 5+(j+1) := by omega
    simp only [Model.sv, trimIdx, if_neg h0, if_neg h1, h2]
    split
    · simp only [trim]
      congr 2
      omega
    · rfl

lemma valid_trim {M : Model} (h : Valid 5 7 (rowFun 5 g) (· < 32) M) (hn : NF 5 7 M)
    (hpad : M.pad 5 0) : Valid 5 6 (rowFun 5 g) (· < 32) (trim M) where
  op_lt j hj := h.op_lt (j+1) (by omega)
  not_eq j hj he := by simp only [trim]; rw [h.not_eq (j+1) (by omega) he]
  s1_le j hj := trimIdx_le (h.s1_le (j+1) (by omega))
  s2_le j hj := trimIdx_le (h.s2_le (j+1) (by omega))
  so_le := trimIdx_le (j := 6) h.so_le
  w_eq j hj r hr := by
    have hread := hn.noPadRd (j+1) (by omega) 0 (by omega) hpad
    change M.w (j+1) r = gfun (M.op (j+1))
      ((trim M).sv 5 j (trimIdx (M.s1 (j+1))) r) ((trim M).sv 5 j (trimIdx (M.s2 (j+1))) r)
    rw [sv_trim (by simpa using hread.1), sv_trim (by simpa using hread.2)]
    exact h.w_eq (j+1) (by omega) r hr
  out_eq r hr := by
    have hnout : M.so ≠ 5 := by
      intro e
      have hp := h.out_eq 0 (by decide)
      rw [e] at hp
      have htrue : M.w 0 0 = true := pad_w h (by decide) hpad (by decide)
      have hfalse : M.w 0 0 = false := by simpa [Model.sv, rowFun, g, tableIndex] using hp
      rw [htrue] at hfalse
      contradiction
    change (trim M).sv 5 6 (trimIdx M.so) r = rowFun 5 g r
    rw [sv_trim hnout]
    exact h.out_eq r hr

lemma cofactor_sat (C : Circuit) (hc : FanInTwo C) (hs : C.size ≤ 7)
    (he : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x)
    (rows : List ℕ) (hr : ∀ r ∈ rows, r < 32) : FormulaSat (enc2 5 6 (rowFun 5 g) rows) := by
  have h := valid_ofCirc 6 7 (rowFun 6 f) (· < 64) C hc hs (fun r _ => he _)
  obtain ⟨N,hN,hpad⟩ := existsPad h
  obtain ⟨M,hM,hn,hpadM⟩ := exists_nf_with_pad N hN hpad
  have htrim : Valid 5 6 (rowFun 5 g) (· ∈ rows) (trim M) := by
    have ht := valid_trim hM hn hpadM
    exact ⟨ht.op_lt,ht.not_eq,ht.s1_le,ht.s2_le,ht.so_le,
      fun j hj r hm => ht.w_eq j hj r (hr r hm), fun r hm => ht.out_eq r (hr r hm)⟩
  obtain ⟨W,hW,hnW,hlW⟩ := exists_nf2 ⟨_,htrim⟩
  exact ⟨val 5 6 W, enc2_sat hr hW hnW hlW⟩

lemma from_cofactor (rows : List ℕ) (hr : ∀ r ∈ rows, r < 32)
    (h : ¬ FormulaSat (enc2 5 6 (rowFun 5 g) rows)) :
    ∀ t, HasCircuitSize 6 f t → 8 ≤ t := by
  rintro t ⟨C,hc,hs,he⟩
  by_contra! hh
  exact h (cofactor_sat C hc (by omega) he rows hr)

def pin (b : Bool) : ℕ := if b then 4 else 3
def prow (b : Bool) (r : ℕ) : ℕ := if b then r + 16 else r % 8 + 16*(r/8)
def pf (b : Bool) (x : Fin 4 → Bool) : Bool :=
  (if b then 61160 else 59616 : ℕ).testBit (tableIndex x)
def ps (b : Bool) (j k : ℕ) : ℕ := if k = pin b then 4 + j else if k < pin b then k else k-1
def pinMod (b : Bool) (M : Model) : Model where
  op := M.op
  s1 j := ps b j (M.s1 j)
  s2 j := ps b j (M.s2 j)
  so := ps b 6 M.so
  w j r := M.w j (prow b r)
lemma pin_lt (b : Bool) : pin b < 5 := by cases b <;> decide
lemma prow_lt (b : Bool) (r : Fin 16) : prow b r.val < 32 := by revert b r; decide +kernel
lemma pin_pbit (b : Bool) (r : Fin 16) : (prow b r.val).testBit (pin b) = b := by revert b r; decide +kernel
lemma pin_bit (b : Bool) (r : Fin 16) (k : Fin 5) (hn : k.val ≠ pin b) :
    (prow b r.val).testBit k.val = r.val.testBit (if k.val < pin b then k.val else k.val-1) := by
  have h : ∀ (b : Bool) (r : Fin 16) (k : Fin 5), k.val ≠ pin b →
      (prow b r.val).testBit k.val = r.val.testBit (if k.val < pin b then k.val else k.val-1) := by decide +kernel
  exact h b r k hn

lemma pin_bnd (b : Bool) {j k : ℕ} (h : k ≤ 5+j) : ps b j k ≤ 4+j := by
  have := pin_lt b
  unfold ps
  split_ifs <;> omega

lemma pin_sv (b : Bool) {M : Model} {j k r : ℕ} (hr : r < 16) :
    (pinMod b M).sv 4 j (ps b j k) r =
      (if k = pin b then false else M.sv 5 j k (prow b r)) := by
  have hp := pin_lt b
  by_cases he : k = pin b
  · simp [ps, Model.sv, he]
  by_cases hl : k < 5
  · have hh : (if k < pin b then k else k-1) < 4 := by split_ifs <;> omega
    simp only [Model.sv, ps, if_neg he, if_pos hl, if_pos hh]
    exact (pin_bit b ⟨r,hr⟩ ⟨k,hl⟩ he).symm
  · have hg : ¬ k < pin b := by omega
    have h1 : ¬ k-1 < 4 := by omega
    have h2 : k-1-4 = k-5 := by omega
    have h3 : k-1 < 4+j ↔ k < 5+j := by omega
    simp [Model.sv, ps, if_neg he, if_neg hl, if_neg hg, if_neg h1, h2,h3,pinMod]

def pinned (b : Bool) (M : Model) : Model where
  op := M.op
  s1 := M.s1
  s2 := M.s2
  so := M.so
  w j r := M.w j (prow b r)

def away (b : Bool) (r k : ℕ) : Bool := (prow b r).testBit k

lemma pin_no_reads_valid (b : Bool) {M : Model}
    (hm : Valid 5 6 (fun r => rowFun 5 g r) (fun r => ∃ t < 16, prow b t = r) M)
    (hrd : ∀ j < 6, M.s1 j ≠ pin b ∧ M.s2 j ≠ pin b) (hout : M.so ≠ pin b) :
    Valid 4 6 (rowFun 4 (pf b)) (· < 16) (pinMod b M) where
  op_lt := hm.op_lt
  not_eq j hj he := by simp only [pinMod]; rw [hm.not_eq j hj he]
  s1_le j hj := pin_bnd b (hm.s1_le j hj)
  s2_le j hj := pin_bnd b (hm.s2_le j hj)
  so_le := pin_bnd b hm.so_le
  w_eq j hj r hr := by
    rw [show (pinMod b M).s1 j = ps b j (M.s1 j) by rfl,
        show (pinMod b M).s2 j = ps b j (M.s2 j) by rfl, pin_sv b hr, pin_sv b hr]
    simp only [if_neg (hrd j hj).1, if_neg (hrd j hj).2]
    exact hm.w_eq j hj _ ⟨r,hr,rfl⟩
  out_eq r hr := by
    rw [show (pinMod b M).so = ps b 6 M.so by rfl, pin_sv b hr, if_neg hout]
    have he : ∀ (c : Bool) (r : Fin 16), rowFun 5 g (prow c r.val) = rowFun 4 (pf c) r.val := by decide +kernel
    exact (hm.out_eq _ ⟨r,hr,rfl⟩).trans (he b ⟨r,hr⟩)

def PR (b : Bool) (r : ℕ) : Prop := ∃ t < 16, prow b t = r
abbrev PV (b : Bool) (M : Model) := Valid 5 6 (rowFun 5 g) (PR b) M

def readsPin (b : Bool) (M : Model) (j : ℕ) : Prop := M.s1 j = pin b ∨ M.s2 j = pin b

lemma pr_bit {b : Bool} {r : ℕ} (hr : PR b r) : r.testBit (pin b) = b := by
  obtain ⟨t, ht, rfl⟩ := hr
  exact pin_pbit b ⟨t,ht⟩

lemma pin_triv {b : Bool} {M : Model} (hv : PV b M) {j : ℕ} (hj : j < 6)
    (hh : readsPin b M j) : ∃ t, TgtOk 5 j t ∧ ∀ r, PR b r → M.w j r = tval 5 M j t r := by
  have hs : (∀ r, PR b r → M.sv 5 j (M.s1 j) r = b) ∨
      (∀ r, PR b r → M.sv 5 j (M.s2 j) r = b) := by
    rcases hh with h|h
    · exact .inl fun r hr => by rw [h]; simpa [Model.sv, pin_lt] using pr_bit hr
    · exact .inr fun r hr => by rw [h]; simpa [Model.sv, pin_lt] using pr_bit hr
  cases b
  · exact false_src hv hj hs
  · exact true_src hv hj hs

lemma two_pads_norm {b : Bool} {N : Model} (hN : PV b N) (h0 : N.pad 5 0) (h1 : N.pad 5 1) :
    ∃ M, PV b M ∧ NF 5 6 M ∧ M.pad 5 0 ∧ M.pad 5 1 ∧
      (∀ j < 6, ¬readsPin b M j) := by
  classical
  have hex : ∃ m, ∃ M, PV b M ∧ meas2 5 6 M = m := ⟨_, N, hN, rfl⟩
  obtain ⟨M, hM, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', PV b M' → meas2 5 6 M' < meas2 5 6 M → False := by
    intro M' hv hlt
    exact Nat.find_min hex (hm ▸ hlt) ⟨M', hv, rfl⟩
  have hn := nf_of_min2 hM hmin
  have hp1 : M.pad 5 1 := by
    by_contra hh
    have hpn : ∀ j, 1 ≤ j → j < 6 → ¬ M.pad 5 j := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj h6 hp
        rcases Nat.eq_zero_or_pos j with e|e
        · subst j; exact hh hp
        · exact ih e (by omega) (hn.pre j h6 hp)
    have hlt : muf 6 (ind 5 N) < muf 6 (ind 5 M) := by
      unfold muf
      apply Finset.sum_lt_sum
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        by_cases hz : j = 0
        · subst j; simp [ind, h0]
        · rw [show ind 5 M j = 1 by simp [ind, hpn j (by omega) hj']]
          by_cases h : N.pad 5 j <;> simp [ind, h]
      · exact ⟨1, by decide, by simp [ind, h1, hh]⟩
    have hle : lexB 5 6 ^ 6 * muf 6 (ind 5 N) + lexB 5 6 ^ 6 ≤ lexB 5 6 ^ 6 * muf 6 (ind 5 M) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
    have hlex := lexWord_lt_pow hN
    apply hmin N hN
    unfold meas2
    omega
  refine ⟨M,hM,hn,hn.pre 0 (by decide) hp1,hp1,?_⟩
  intro j hj hread
  have hnop : ¬ M.pad 5 j := by
    intro hp
    have hpin := pin_lt b
    rcases hread with h|h
    · have he := hp.2.1.symm.trans h; omega
    · have he := hp.2.2.symm.trans h; omega
  obtain ⟨t, ht, hv⟩ := pin_triv hM hj hread
  have hn := valid_mv hM hj ht (fun _ => hv)
  exact hmin _ hn (meas2_mv hM hn hj (.inl hnop))

def trim2Idx (k : ℕ) := if k < 4 then k else k-2

def trim2 (M : Model) : Model where
  op j := M.op (j+2)
  s1 j := trim2Idx (M.s1 (j+2))
  s2 j := trim2Idx (M.s2 (j+2))
  so := trim2Idx M.so
  w j := M.w (j+2)

lemma trim2_bnd {k j : ℕ} (h : k ≤ 4+(j+2)) : trim2Idx k ≤ 4+j := by
  unfold trim2Idx; split <;> omega
lemma trim2_sv {M : Model} {j k r : ℕ} (h4 : k ≠ 4) (h5 : k ≠ 5) :
    (trim2 M).sv 4 j (trim2Idx k) r = M.sv 4 (j+2) k r := by
  by_cases hk : k < 4
  · simp [Model.sv,trim2Idx,hk]
  · have h0 : ¬ k-2 < 4 := by omega
    have h1 : k-2 < 4+j ↔ k < 4+(j+2) := by omega
    simp only [Model.sv,trim2Idx,if_neg hk,if_neg h0,h1]
    split
    · simp only [trim2]; congr 2; omega
    · rfl

lemma f0so {b : Bool} {M : Model} (h : PV b M) : M.so ≠ pin b := by
  intro he
  have hr : ∀ b : Bool, ∃ t : Fin 16, rowFun 5 g (prow b t.val) ≠ b := by decide +kernel
  obtain ⟨t, ht⟩ := hr b
  have hv := h.out_eq (prow b t.val) ⟨t.val,t.isLt,rfl⟩
  simp only [he,Model.sv,if_pos (pin_lt b),pin_pbit b t] at hv
  exact ht hv.symm

lemma two_pads_contra {b : Bool} {N : Model} (hN : PV b N) (h0 : N.pad 5 0) (h1 : N.pad 5 1)
    (hU : ¬ FormulaSat (enc2 4 4 (rowFun 4 (pf b)) (List.range 16))) : False := by
  obtain ⟨M,hM,hn,hp0,hp1,hrd⟩ := two_pads_norm hN h0 h1
  have hV := pin_no_reads_valid b hM (fun j hj => not_or.mp (hrd j hj)) (f0so hM)
  let W := pinMod b M
  have padj (i : ℕ) (hi : i < 2) : W.pad 4 i := by
    have h : M.pad 5 i := by interval_cases i <;> assumption
    have he := pin_lt b
    have eq : ps b i (5+i) = 4+i := by unfold ps; split_ifs <;> omega
    refine ⟨h.1, ?_, ?_⟩
    · change ps b i (M.s1 i) = 4+i; rw [h.2.1,eq]
    · change ps b i (M.s2 i) = 4+i; rw [h.2.2,eq]
  have hread (i j : ℕ) (hi : i < 2) (hj : j < 4) :
      W.s1 (j+2) ≠ 4+i ∧ W.s2 (j+2) ≠ 4+i := by
    have h := hn.noPadRd (j+2) (by omega) i (by omega) (by interval_cases i <;> assumption)
    have p := pin_lt b
    have aux (k : ℕ) (hne : k ≠ 5+i) (hpin : k ≠ pin b) : ps b (j+2) k ≠ 4+i := by
      unfold ps; split_ifs <;> omega
    have hr := not_or.mp (hrd (j+2) (by omega))
    exact ⟨aux _ h.1 hr.1, aux _ h.2 hr.2⟩
  have hout (i : ℕ) (hi : i < 2) : W.so ≠ 4+i := by
    rcases (by decide +kernel : ∀ b : Bool, ∃ r : Fin 16, rowFun 4 (pf b) r.val = false) b with ⟨r,hr⟩
    intro he
    have hv := hV.out_eq r.val r.isLt
    rw [he, hr] at hv
    simp only [Model.sv, if_neg (by omega : ¬4+i < 4), if_pos (by omega : 4+i < 4+6), Nat.add_sub_cancel_left] at hv
    rw [pad_w hV (by omega : i < 6) (padj i hi) r.isLt] at hv
    contradiction
  have ht : Valid 4 4 (rowFun 4 (pf b)) (· ∈ List.range 16) (trim2 W) := {
    op_lt j hj := hV.op_lt (j+2) (by omega)
    not_eq j hj ho := by simp only [trim2]; rw [hV.not_eq (j+2) (by omega) ho]
    s1_le j hj := trim2_bnd (hV.s1_le (j+2) (by omega))
    s2_le j hj := trim2_bnd (hV.s2_le (j+2) (by omega))
    so_le := trim2_bnd (j := 4) hV.so_le
    w_eq j hj r hr := by
      change W.w (j+2) r = gfun (W.op (j+2))
        ((trim2 W).sv 4 j (trim2Idx (W.s1 (j+2))) r) ((trim2 W).sv 4 j (trim2Idx (W.s2 (j+2))) r)
      rw [trim2_sv (hread 0 j (by decide) hj).1 (hread 1 j (by decide) hj).1,
        trim2_sv (hread 0 j (by decide) hj).2 (hread 1 j (by decide) hj).2]
      exact hV.w_eq (j+2) (by omega) r (List.mem_range.mp hr)
    out_eq r hr := by
      change (trim2 W).sv 4 4 (trim2Idx W.so) r = rowFun 4 (pf b) r
      rw [trim2_sv (hout 0 (by decide)) (hout 1 (by decide))]
      exact hV.out_eq r (List.mem_range.mp hr) }
  obtain ⟨M',hM',hn',hl'⟩ := exists_nf2 ⟨_,ht⟩
  exact hU ⟨val 4 4 M',enc2_sat (fun _ hr => List.mem_range.mp hr) hM' hn' hl'⟩

lemma pin_reader_exists (b : Bool) {M : Model} (h : Valid 5 6 (rowFun 5 g) (· < 32) M) :
    ∃ d < 6, readsPin b M d := by
  by_contra hnone
  have hr : ∀ d < 6, ¬ readsPin b M d := fun d hd hd' => hnone ⟨d,hd,hd'⟩
  have hso : M.so ≠ pin b := by
    apply f0so (b := b)
    exact ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
      fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
      fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩
  let p : ℕ := if b then 3 else 1
  let q : ℕ := if b then 19 else 9
  have hbits : ∀ k : Fin 5, k.val ≠ pin b → p.testBit k.val = q.testBit k.val := by
    change ∀ k : Fin 5, k.val ≠ pin b → (if b then 3 else 1 : ℕ).testBit k.val =
      (if b then 19 else 9 : ℕ).testBit k.val
    cases b <;> decide +kernel
  have hdiff : rowFun 5 g p ≠ rowFun 5 g q := by cases b <;> decide +kernel
  have sv_eq (j k : ℕ) (hk : k ≠ pin b)
      (ih : ∀ i < j, M.w i p = M.w i q) : M.sv 5 j k p = M.sv 5 j k q := by
    unfold Model.sv
    split
    · exact hbits ⟨k,by assumption⟩ hk
    · split
      · exact ih (k-5) (by omega)
      · rfl
  have hp : p < 32 := by unfold p; split <;> decide
  have hq : q < 32 := by unfold q; split <;> decide
  have hw : ∀ j < 6, M.w j p = M.w j q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hne := not_or.mp (hr j hj)
      rw [h.w_eq j hj p hp, h.w_eq j hj q hq,
        sv_eq j _ hne.1 (fun i hi => ih i hi (by omega)), sv_eq j _ hne.2 (fun i hi => ih i hi (by omega))]
  exact hdiff ((h.out_eq p hp).symm.trans ((sv_eq 6 _ hso hw).trans (h.out_eq q hq)))

lemma pv_of {b : Bool} {M : Model} (h : Valid 5 6 (rowFun 5 g) (· < 32) M) : PV b M :=
  ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
    fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
    fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩

lemma move_pin {b : Bool} {M : Model} (h : PV b M) {j : ℕ} (hj : j < 6)
    (hr : readsPin b M j) : ∃ t, PV b (mv 5 6 M j t) := by
  obtain ⟨t, ht, he⟩ := pin_triv h hj hr
  exact ⟨t,valid_mv h hj ht (fun _ => he)⟩

lemma two_readers_bad {b : Bool} {M : Model} (h : PV b M) {i j : ℕ} (hij : i < j) (hj : j < 6)
    (hi : readsPin b M i) (hr : readsPin b M j)
    (hu : ¬ FormulaSat (enc2 4 4 (rowFun 4 (pf b)) (List.range 16))) : False := by
  obtain ⟨t, ht⟩ := move_pin h (by omega) hi
  have hz : rd 5 i t j (pin b) = pin b := by
    have hp := pin_lt b
    simp [rd, phi, hp, show pin b ≠ 5+i by omega]
  have hr' : readsPin b (mv 5 6 M i t) j := by
    rcases hr with hr|hr
    · left; simp [mv, show j ≠ 0 by omega, show ¬j ≤ i by omega, hr,hz]
    · right; simp [mv, show j ≠ 0 by omega, show ¬j ≤ i by omega, hr,hz]
  obtain ⟨u, hu'⟩ := move_pin ht hj hr'
  exact two_pads_contra hu' pad_mv0
    ((pad_mv_shift ht (i := 0) (by omega) hj).mpr pad_mv0) hu

lemma pad_bad {b : Bool} {M : Model} (h : Valid 5 6 (rowFun 5 g) (· < 32) M) (hn : NF 5 6 M)
    (hu : ¬ FormulaSat (enc2 4 4 (rowFun 4 (pf b)) (List.range 16))) : ∀ j < 6, ¬ M.pad 5 j := by
  have down : ∀ j < 6, M.pad 5 j → M.pad 5 0 := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih => exact fun hj hp => ih (by omega) (hn.pre j hj hp)
  intro j hj hpad
  have hp0 := down j hj hpad
  obtain ⟨d,hd,hr⟩ := pin_reader_exists b h
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hh := pin_lt b
    rcases hr with he|he
    · have eq := hp0.2.1.symm.trans he; omega
    · have eq := hp0.2.2.symm.trans he; omega
  obtain ⟨t,ht⟩ := move_pin (pv_of h) hd hr
  exact two_pads_contra ht pad_mv0 ((pad_mv_shift (pv_of (b := b) h) (i := 0) (by omega) hd).mpr hp0) hu

lemma consuming_const {b : Bool} {M : Model} (H : PV b M) {i j : ℕ} (hi : i < j) (hj : j < 6)
    {v : Bool} (hv : ∀ r, PR b r → M.w i r = v) (hr : M.s1 j = 5+i ∨ M.s2 j = 5+i)
    (hu : ¬ FormulaSat (enc2 4 4 (rowFun 4 (pf b)) (List.range 16))) : False := by
  let t : ℕ := if v then 1 else 0
  have ht : TgtOk 5 i t := by cases v <;> simp [t,TgtOk]
  have heq : ∀ r, PR b r → M.w i r = tval 5 M i t r := by
    intro r h
    cases v <;> simpa [t,tval] using hv r h
  have hN := valid_mv H (by omega : i < 6) ht (fun _ => heq)
  have hx : (∀ r, PR b r → (mv 5 6 M i t).sv 5 j ((mv 5 6 M i t).s1 j) r = v) ∨
      (∀ r, PR b r → (mv 5 6 M i t).sv 5 j ((mv 5 6 M i t).s2 j) r = v) := by
    have key (k : ℕ) (hk : k = 5+i) (r : ℕ) (h : PR b r) :
        (mv 5 6 M i t).sv 5 j (rd 5 i t j k) r = v := by
      rw [sv_rd ht hi (fun _ => heq r h), hk]
      simpa [Model.sv, show ¬ 5+i < 5 by omega, show 5+i < 5+j by omega] using hv r h
    rcases hr with hr|hr
    · exact .inl fun r h => by simpa only [mv,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬j ≤ i)] using key _ hr r h
    · exact .inr fun r h => by simpa only [mv,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬j ≤ i)] using key _ hr r h
  have hex : ∃ u, TgtOk 5 j u ∧ ∀ r, PR b r → (mv 5 6 M i t).w j r = tval 5 (mv 5 6 M i t) j u r := by
    cases v
    · exact false_src hN hj hx
    · exact true_src hN hj hx
  obtain ⟨u, hu',hue⟩ := hex
  have hN' := valid_mv hN hj hu' (fun _ => hue)
  exact two_pads_contra hN' pad_mv0 ((pad_mv_shift hN (i := 0) (by omega) hj).mpr pad_mv0) hu

lemma pin_wrong_const {b : Bool} {M : Model} (h : PV b M) {d : ℕ} (hd : d < 6)
    (hr : readsPin b M d) (hbad : M.op d ≠ (if b then 0 else 1)) :
    ∃ v : Bool, ∀ r, PR b r → M.w d r = v := by
  have hi := h.op_lt d hd
  have hs (r : ℕ) (hr : PR b r) : M.sv 5 d (pin b) r = b := by
    simpa [Model.sv,pin_lt] using pr_bit hr
  cases b
  · by_cases hop : M.op d = 0
    · refine ⟨false, ?_⟩
      intro r hR
      rcases hr with ha|ha <;> simp [h.w_eq d hd r hR,hop,gfun,ha,hs r hR]
    · refine ⟨true, ?_⟩
      intro r hR
      by_cases h3 : M.op d = 3
      · have ho := h.not_eq d hd h3
        have ha : M.s1 d = pin false := hr.elim id (fun h => ho.trans h)
        simp [h.w_eq d hd r hR,h3,gfun,ha,hs r hR]
      · have h2 : M.op d = 2 := by simp at hbad; omega
        simp [h.w_eq d hd r hR,h2,gfun]
  · by_cases hop : M.op d = 1
    · refine ⟨true, ?_⟩
      intro r hR
      rcases hr with ha|ha <;> simp [h.w_eq d hd r hR,hop,gfun,ha,hs r hR]
    · by_cases h3 : M.op d = 3
      · refine ⟨false, ?_⟩
        intro r hR
        have ho := h.not_eq d hd h3
        have ha : M.s1 d = pin true := hr.elim id (fun h => ho.trans h)
        simp [h.w_eq d hd r hR,h3,gfun,ha,hs r hR]
      · have h2 : M.op d = 2 := by simp at hbad; omega
        exact ⟨true, fun r hR => by simp [h.w_eq d hd r hR,h2,gfun]⟩

lemma force_reader {b : Bool} {M : Model} (h : Valid 5 6 (rowFun 5 g) (· < 32) M)
    (hn : NF 5 6 M) (hu : ¬ FormulaSat (enc2 4 4 (rowFun 4 (pf b)) (List.range 16))) :
    ∃ d < 6, M.op d = (if b then 0 else 1) ∧
      ∀ j < 6, readsPin b M j ↔ j = d := by
  have hnp : ∀ j < 6, ¬ M.pad 5 j := pad_bad h hn hu
  obtain ⟨d,hd,hr⟩ := pin_reader_exists b h
  have hP : PV b M := pv_of h
  have hop : M.op d = (if b then 0 else 1) := by
    by_contra hh
    obtain ⟨v,hv⟩ := pin_wrong_const hP hd hr hh
    by_cases hd' : d+1 < 6
    · obtain ⟨j,hij,hj,hrj⟩ := hn.used d hd' (hnp d hd)
      exact consuming_const hP hij hj hv hrj hu
    · have eq : d = 5 := by omega
      subst d
      have hout : M.so = 10 := (hn.out (by decide)).resolve_right (hnp 5 (by decide))
      have he : ∀ (b v : Bool), ∃ r : Fin 16, rowFun 5 g (prow b r.val) ≠ v := by decide +kernel
      obtain ⟨x,hx⟩ := he b v
      have R : PR b (prow b x.val) := ⟨x.val,x.isLt,rfl⟩
      have hval := hP.out_eq _ R
      rw [hout] at hval
      change M.w 5 (prow b x.val) = rowFun 5 g (prow b x.val) at hval
      exact hx (hval.symm.trans (hv _ R))
  refine ⟨d,hd,hop,?_⟩
  intro j hj
  constructor
  · intro hread
    rcases lt_trichotomy j d with hlt|he|hgt
    · exact False.elim (two_readers_bad hP hlt hd hread hr hu)
    · exact he
    · exact False.elim (two_readers_bad hP hgt hj hr hread hu)
  · rintro rfl; exact hr

end PEqualNP.Outside.V_meta_75396__k8.Core

namespace PEqualNP.Outside.V_meta_75396__k8.Auto
open PEqualNP.Library.LRAT

def lead : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | m + 1, p, v =>
    let h := Nat.shiftLeft 1 m
    let q := Nat.shiftRight p h
    Bool.rec (lead m q (v + h)) (lead m p v) (Nat.beq q 0)

noncomputable def afterHint (k : Cont) : Cont := fun db id mode C F P =>
  Bool.rec (tokenStep k (lead 14 P 0) db id mode C F P) (k db id mode C F P) (Nat.beq P 0)

theorem afterHint_good (a : Nat → Bool) {Q : Prop} {k : Cont} (hk : Good a Q k) : Good a Q (afterHint k) := by
  intro db id mode C F P hdb hinv h
  unfold afterHint at h
  cases he : Nat.beq P 0
  · rw [he] at h
    exact tokenStep_good a hk (lead 14 P 0) db id mode C F P hdb hinv h
  · rw [he] at h
    exact hk db id mode C F P hdb hinv h

noncomputable def tokenA (k : Cont) (x : Nat) : Cont := tokenStep (afterHint k) x

theorem tokenA_good (a : Nat → Bool) {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenA k x) :=
  tokenStep_good a (afterHint_good a hk) x

noncomputable def wordA (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w => Bool.rec (tokenA (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w 1)) fuel w

theorem wordA_good (a : Nat → Bool) {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (wordA W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenA (wordA W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenA_good a (wordA_good a W M hk fuel _) _
    · exact hk

noncomputable def runA (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => wordA W (Nat.sub (Nat.shiftLeft 1 W) 1) fuelW w k) words

theorem runA_good (a : Nat → Bool) {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runA e W words)
  | [] => he
  | w :: ws => wordA_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runA_good a he W ws) fuelW w

noncomputable def checkA (F : List (List Nat)) (K : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runA stop W words (loadF F K .nil) 0 false 0 0 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checkA_sound (F : List (List Nat)) (K : List Nat) (W : Nat) (words : List Nat)
    (h : checkA F K W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runA_good a (stop_good a False) W words _ _ _ _ _ _
    (loadF_all a F K (by trivial) ha) (by simp) h

noncomputable def autoCheckFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runA (verify B) W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def autoCheckSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runA (verify B') W words (loadB B .nil) 0 false 0 0 0

noncomputable def autoCheckLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runA stop W words (loadB B .nil) 0 false 0 0 0

theorem autoCheckFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : autoCheckFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runA_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem autoCheckSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : autoCheckSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runA_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem autoCheckLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : autoCheckLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runA_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

end PEqualNP.Outside.V_meta_75396__k8.Auto

namespace PEqualNP.Outside.V_meta_75396__k8.Face30
open PEqualNP.Outside.V_meta_75396__k8.Auto
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (59616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x8320000001883005e000000000000b8000000000b4000000000b0000000000ac150290500000000004e000000260000001280004800000023000000000000440000002104007c0001e03a0700d800000068000190000000001802e0000000002c0540001400004c0901102003c0700d01802c0500901001c0300500800c01001,
0x800000000000000001742e0000000002d8000b41642c0570000000005600015400000000150298520a21400000000013c0004e00000000000000000000000001340004c00012c250000921202384608a11000000086000210410000000004007e0f81e83c0000001d8000000e8000000000e4000000700dc0000006c0d41a033,
0x8000000000000000023400000000000000000000004608b114224440870002180008510820c410811000000007f0fc1f43e07b0f41e4000000001e0000000001dc3b0000000003a87400000039800000000000720e2000000700de0003706d0d81ac350690d019c00066000194320630c4000000610c017c0005e00000000000,
0x8b9000000000b816e2d85a8b4000000000b3000000590b11602bc570ad1582ac550001520005400014e298528a40000000000014628800000142000000000000005009f000000000000002780009d138000000000000004d89a1322604b89600000000000000254000940000000000012600049000000244000000002404788e,
0x8001be00000000000000000001bc374000dc1b63686c8d81ae000000d61aa0006a0001a6000000000003480000000000000000000000000001a2000000d019e33800000000334000cc00032c65000192320000c7000000000c618a310618c200030400000000000000c00002fc00000000000000000002f85e8bc1762e800000,
0x90820e0000000020c4148210300040880900000000000ff1fc3f4000fc0003ec000001f43e4000f81ee3d87a8f41e6000790001e23c0778ee00000000000000000000001da00076000000000000000000007580000000000000000000000000003a8000e900000000000000000740001ce398000e51c838c710e1000000000e0,
0x935268000001330004c89893025e4b8968002584ac0012a000000001292500000012724c0009292400000091800000488908000000009000023e4788e91c2360000011a2324608b80000045800000000454000000000008a113000000001122224400000021e0008700000043400000000000860002160000000021442400000,
0x8000005600015700000000156000000aa80000055000153000548001512a053c0014e29a530a5800294000a494828e5180000028a000a2000000000000000000000000000050ca11412800000000027e4f80013d000000000000004f0000000000009d93a272000000000000009c13726c000000000000000000000000000000,
0x800000000000002f4000bc800000000000000005e0bb9762ea000ba000000000b9800000000b9000000000001712e05bc0016e000000000002da5b0000002d6000000000000000000000000000000000000b51692d059cb3000000594000002c8000b1962000584000002c057caf15d0005700000000056c0015a00000000159,
0x800000000d280034868cd11a1000000d000033e0000019e33a6700000000066ccd199330000cb80032c0000000000000000000000654ca19300000000192322640c780031c634c6000000000c598a3126200018730c614c218300000000000000000c1181000000c017f2fc5f4000002f8000bd8000000000000000000000000,
0x9bc00000000000000000001bb0006e800000372000000000006e00000036e0000000000000000000000000001b636a000da000000000d9800000000d900000000000000000000000000006c4001b0000000000000000000000035e000d7000000000d69ac3566a8000000000000000000000000000000000d49a800069c001a6,
0x8000007a8f480000000000000000000000000007a0000003ce79800000000794f21e33c4784f00003be778ee9dc3b6768ec8003b075ceb1d5000750e9800000748001d13a073ce700039a7300000039672800000000724e4000000000e380038c000001c538870c00000000708e08003806fc001be00000000000000000001bd,
0x8000000010600000082d052090000000020800000103a0640a0000000040880d0120100000000200000000000003fe000ff000000000000000007f4000000007f000000000000fd800000000fd000000000001f93f07dc000003ec7d4000003e8000f99f23e2000000000007c0001ef00000000000000000f71ed3d8000001eb,
0x800000000000000000000000046c8d51a0000008cc0000046400118a3045e8b80000000000116a2c4560000022a4528a00022744c89400224000000002234448840000000000000000000000000000000011000000087c000000008790ea1c0000010d8004348650c2170008580021542884d090004220010800000083d0720d,
0x8000000000026a00000000269000001342674cc995322634c49840026000097c0025e4ba9712d8004b49652c2574ac954000000000012a2534a4000002514a00000024f49c9340024c4969280024949091d2300048a91121a420009052000047e8f91e8000000011e23b474000002390000011c0000000000023700000000000,
0x80000000148800000a4147a8e0000000028d51800145a8a512000002880000000028750ca154200000000000283000a0800281500000000000000013f800000000000000000000027e4fa0000027c0000013da7a4f29e13ba76000000000004ea9d139800000000000000009c938a704de000000000000013726d4d800135800,
0xab756cad400000568000002b3000000002b256200000000000ac157aae000000002ad000001562ab55400000000552000002a854ea980000054a0000000000000000000000a900000054600000000544a8550000000a7c00000000a794e8005380000029b534a640000000000000000530a5d4b0000000014a800000a5149a92,
0x800000000000005a200000000000001680000000000000059e00000000000001670000000000000059ab3000000000b2c002ca000000002c95900000000000000163800000001632c5000000002c4586b0960ac057eaf8000000000000000057aaf000000000aec00000000ae95cab8000000000000000000000000000000000,
0xb0b614c258430760cc158200000000000000606c0980b005febf97eafc5f6be97caf85eebd97aaf45e6001792f15e0bbd772ed5d8bad752e9000001742e75ccb94000005c8b8d712e1000b816fade5bab716dada5b2b60002d7000000000005ac000000000000016a800000000002d40000000000000000169800000000002d2,
0x8000000000034067ecf99e800000cf19db3a672ce19b800000000000000000000033666acd199b32662cc197b2e000000000000000000000000000196b2c65600195329000ca0000000000000000000000193b2664ac9191b22642c818fb1e63ac718db1a632c618bb1662ac518980000000000000000c4988b1061ec3986b0c,
0x80000000000000000000000006b2d600000000000000000000000000000000000000000000000000000001abb560000000000000000000000000000000006aad5000000000000000006a60000000000000000000000001a9351000001a834f69c001a6800000d31a5b4a692d21a3800000d19a2b44686d09a080000000000000,
0xb5e6ba00000000000000000000000000035c000000000000000000000000000000000000000000006b600000000000000000000000000035a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8c00000000000000000000000000000000000000000000000000000000000000000000000000001b13616c00000000000000000000000000000000000000035f000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def bankw_0 : List Nat := [
0xc1521204c0041420e0480041321e0440027e4f89e93c2764e89c805800490919222424808f8050004248410720c414024001b035c6b0d51a834c690d10080005e8bc1762e85c8b816e00e000a21422804f89e13a00c0008710c21442083005000290510a013c010000700dc1b0350030000f01d03806c0080000800c01001001,
0x8008904ec1b80088e5041a80088e4fc1a00088e4f41980088e4ec1900085e41c1700085442c160008504341580085242c150008504241480084841c1280084641c1180083e41c0f80083842c0e80083a4240e00083841c0d80083442c0d00083641c0c8008304240c00083041c0b80082c4240b00082e41c0a80082a4340a000,
0x93d0aa0022c1410a60022c93f0a40022c93d0a20022c13b0a00022b14109e0022b93d09c002299410980022913d0960022993b0940022894108e0022813f08c0022893d08a0022813b0880018b44f28610c0044e27e1080044f27a1040044c27a0f40044c2760f00031289650c1d8008944f41d000621124a18390011249e838,
0x9770ea0018947f2ee1d00047e2e21cc003118f85dc390006211f4bb8710011f4b88700011f0b786f000c3e3d1770d80018747b2ee1ac0047b2ea1a80047b2e61a40047b2e21a00047b2de19c004622821800046227e17c004632761780045e2821740045e27e1700045c2821680045d27e1640045c27a1600045c27615c0045a,
0x893001230ba892001230b7891001228ba88e000c6a439771160024397511400243173112002431711100024396f10e0018cc842ee214004852ea20c004842e6208004852e2204004842de200003179045dc3f00062d20cbb87d00120cba87c001208b987b00120cb887a000c56401770f0002401710ee0024016f0ec00189c7e,
0x80095e6945580095e68c5500065b260bb8a8001260ba8a7001260b98a6001260b88a5001260b78a4000caa4b9771460024b96f1420024a17313e00193c922ee278004922ea274004922e6270003259205dc4d800649244bb89a001240ba899001244b9898001240b8897001240b7896001238ba895001238b8894000c8646177,
0x80069b2e0d68cb000d325c9ad1940018c4b93563240037e96e6bc630006972d8d68c5000c5e5b1ab186001a4cb435a300003159686ac5f8006f52ccd78be000d1e591ad17a00189cb23562ec003789626bc5c00068b2c0d68b7000c46581ab16a001a1cae35a2c40034295e6b45800061d2bcd58ae0012bcd48ad0012bcd38ac,
0x8e7000d62629ad1cc001924c5356394004c4352390004c434a388004c4346384003579846b470000647308d58df000e22609af1bc001aacc035a374003219806ac6e00070d2fcd78d6000d4e5f1ad1aa0018fcbe356350003859786bc690007072e8d78d1000d3a5d9ad1a00018dcba35633c0031a9766ac670007032e0d78cc,
0x800a4c84486000a4e83485800a4684484000a4284483000a4283482000a3e84481000a3c83c80800a3e83480000a388347f000a348347d800a2e84c7b80072b330d78f2000d86661ad1e2001b04cd35a3c00035e9966b47680065532cd58ec000d76641ad1d6001adcc635a3a80032798c6ac7480071b310d78e8000d66621ad,
0xa4125c0018bd5248e4b000316aa691c95800aa490c9500062b54123929000c52a8a47250002a824124e002a823f24c00189d4e48e4940054e48248c00311a9891c91000a988fc9000061f5292391f00152d2291d00152d2191c00152d2091b0014b9089140014b9079130014b5079110014a90890f0014a90690e0014a10890d,
0xd7f4fa5400030fafc9eca7800afe9e4a7000afe9dca6800afe9d4a600064f5892394300158921940000c96b024727e0019256148e4f8005614864f40055e48a4f000321ab891c9d800ab89149c800ab49149b800ab690c9b00063555d2393500155d2293400155d1f933000c66aa2472640018c55548e4c40055548a4c000555,
0xa7b2ce002c5a792cc001a65894fa59000318b129ecb1800b129e4b1000b129d4b08006976193e960000d2ac3a7d2be0018bd864f657800316b0e9ecae8006936113e95b000c56c227b2b4002c22752b2001a3d824fa56000313b049ecab800b049d4ab00068b6013e955000c42c0a7b2a8002c0a772a6001a1d7e4fa54400342,
0xb5bb2c9f4bd00064f6593d979000d66ca27d2f0001ac5954fa5dc00325b289ecbb0006496553d9750016553b974000d5ec927d2e6002c92792e4001aad904fa5c400354b229f4b80006436413d96f0016413c96e000d4ec727d2da001a958f4fa5b00058e4f25ac0034fb149f4b500069d62d3e969000c6ec527b2d00018d58b,
0xdbb54e6600037db70acccb8006936e158996000deedb2b332a002dbaad324002dbaab322002dbaa731e001bcdb456663800378b6aaccc680068b6d15898c0016d55698b0016d55598a0016d554989000dded92b330e001a1db256261400342b66ac4c20006c36713e982000d82cea7d302001af59b4fa5f00032ab369ecbd800,
0xab336a001ac5c95626d00038bb8caccd9000713711599b1000d56e22b1360001c3dc25666bc005c35566b0005c35526ac005c354e6a800383b7caccd48007056fd599a8000d3adfab134e0018d5bf55e69800380b7aaccd180069b6f1589a2000d32deab1342001bfdba5666780034bb74ac4ce000b76ab4cd800b76aa4cc800,
0xc19628014e8000a3b0658a00339e0020b3120127300051b624014e580082ec48029ca001051880093900020ab1000a71c0041261c024e280061c01ce2000a2d049878053860020930f00670400394ba2accdf8006c1745589be000e4ae7ab3378001c8dcc5666e80035cb9aac4dc80071f729599b7000e36e42b336c001c65c9,
0x800a56c88029f00014a5900053dc00212b2000a7b40052984ac80019ec00149a1131f00a7a80052763c014f4800a44c6c019e30010798d8033c40020eb190127840041c630024f0000a410718c8053be0029031900676c0031600e7600051e834c5c029d700147d8b0053ac0020db1600a7540041a62e00ce980062801ce9000,
0xa0b00112da3039414002a7c4b68c0dd04800890d101ea08001535a203940e00224b440728180054d892d101ba05001119a103d408001a103b406002a54466860e501000a96d081ca01001119a18374000021732b0067f00052f64c014fc800856c98029f80010a5928093ec002143240127d40052c64a00cf9000850c94019f1,
0xc5269e0dd0e8008a2d341ea1c0015522834d07286c004516980e50d000aab145a6037432002aa34d06e8600045069a0dd0b80089cd281ea1600154a2734b072854005536940e50a00089ed281ca1300154e27b4a06e8480044e6960dd08800aa2d201ca0f001135a403941c002a8c4d6900dd06800894d181ea0c00153da3039,
0xd606b20dd178008b8d641ba2e00157dab03945a0022db560728b00055f8b6d581ba2b001165aa83d4540022c35407a8a4003540768a00055d6a80e5138008b2d501ca260015762cb5406e894004586aa0dd12000ab5159a9839446002adb52072888004576a40e5108008a6d3c1ea2000155a2934f07287c0055669e0dd0f000,
0xd816f01b5240008fade036a470016063eb780d69180047c6f21ad22800afedd836a410011edbb06d480002bf3770d68fc0047a6ee1ad1f0008cad841ea3d001195b003947600231b5f07a8e4004626be0dd1b800ac6d681ca3600117dad03946a002b1c5f6b40dd1a0008bad641ea33001175ac039462002b0c5d6b00dd18000,
0x86d4c000242b800da97c005887021ad2f000908e0435a5d00161a4137f0da968005876fc1b52c800906df836a5800161e41b7e0d695c005866fe1ad2b000904dfc35a55001615be06d4a800240b7c0da94c00585902df035a5200160dbd06d49e0023fb7a0da938005838fede835a4d0011f9bd86b498002c047c6f21b524800,
0x800b28e3435a77001241c686b4ec002c9b8a0da9d40048f7141b53a000b2723dc506b4e6002c8b880da9c80048d7101b538800b23235c406b4e0002c83890d69bc0058f70c1b537000916e1836a6d00162a433830da9a00058b7041b53380090ee0836a6600162e43b820d69940058a7061ad3200090ce0c35a6300162242381,
0x8a152000258bac142a3c005b5962eb04fa8e0012b9d50a551a002d9baa142a2c004af75428545000b672bdd509f512002ce3950d6a100059a92ce4c36a83001669c986b5020024b3930d6a00004957201b53f800926e3836a7e00165e49b8e0d69f400594920e3436a7b001655c606d4f400248b8c0da9e400595922e3035a78,
0xaa20012e9db89f5420025cbb514aa80005bc970ed450a9f0016f1da89f53c0025c3b513ea74004b67642954e000b76ec850a9b0012ddd90a1534002ddcb776427d4c800b72ec050a980012d5d80a152e002dccb576027d4b000964eb852a950016ddd70a152800259bae142a4c005b7966eb84fa920012c1d60a5522002dabac,
0xcc57822955a000b91311e08a1566002e43c113eac8004c478227d58800b8eef850ab000130ddf0a155e002e3cc377c27d57000980ef052aad001715de0a155800260bbc142aac005c5982ef04faaa0012f9dd0a5552002e1bba142aa0005c397eee84faa60012f5dc8a554a0025dbb714aa90005be974edc50aa30016f9db89f,
0x80028bd4971000077d4970800289d4d70000075d4d6f800427c796f00021fc796e80000fc796e000425c7d6d80021dc7d6d00000dc7d6c80099af2452abe001741e489f57a002663c913eaf0005ce994f1c50abb001739e389f574002653c713eae4004c978a2955c000b96f0850ab700131de10a156c002e5cc778427d5a800,
0x97362e000387864ea5c58a800ea490ca0b0c001d491f9416140001e7524864fd84800ea49049fb08001d491f93f60e0001e7524824f583000ea48fc9eb050000f3a923f276c1000008e3c82c83afa0006b7a9af60006af8faf40009f7a9af30009ef8faf20005df8faf100091f8faf000050f8faef001c7ba9aec000927a92e3,
0x9a714ad0c002a834a295a100054c68c52b410009009e83d67c0011f13b07acf4007525609f0d6178670000527ba5666bd9b000f74ac4d7b35000293dd2b135acbc00070f0c9ecbbb21001e193c977640003c32772eec7c007864ea5dd8f0000e1e193c975638003c32772eac6c007864ea5d58d0000e1e193b973630003c3275,
0x93b216d5800246285c7802a4341e4f484b55000918a171e276425a980048c50b8f2414224ec83b52000918a171e47e8449d9076a200123142e3c9050793b20ed4000246285c781ba4141a4ec83b4e000918a171e47e8349d90769a000d683d14ad2c001430120f5a38005606b452b46000ab8d58a568a001561a914ad10002aa,
0xb6b000eb5b5000756da4001b16ce00051b66001eedb20004f85e3a9171286d8c0027c2f1d48b99416c40013e178ea45c4a0b610009f0bc7520729e52297327ed7c0027c2f1d48b893f6bc0013e178ea45bc9fb5d0009f0bc7522de4f5ad80048c50b8f13d21ad6400246285c789d90d6b000123142e3c4f485b57000918a171e,
0x80035fc7908c7b2eee24003770e0de5bdb7f70ee52ceb87001c7987b1300882906b850001c0b71702e45d1392744ec9e38fb81000ac9c00004fedfc0017b6fc00037b7d001e1dbe000790de0003c66ee001e2376000f0dba800780dd0003bf6e6001deb72000eedb8800770dc0003b66de001da36e000ecdb6800762db0003af,
0xf1e61c00c8310c632eac0010e628c818b005740001879ae358285cf8000e05d9c6b7e69520dce8008f5214d7b9a001c788310c416e640071e420c3d88b17418011cc0006ee1c1bcb7b6fee01c13842efc790810772e000383797045dc838097280038f21021ae4c0071e420c3885b920006bdbbf1e422e3c003770e0e08b8b8c,
0x800ea40f0a1bc80000e9a63430784fde1800630d30d709f7820018747a9321c052bc0000c62c4070970285df00061c4192313b77a0038f31861cc519000420eee00071e61c435db80061c430381ac354ec8001ac354291d88003586a8d74c0142ebc0075248f1495803968ad25aab0e0e000c04320356eb80071e010435d6800,
0x800ea4d341e03948c9089ebe6001d481e24248c8f8a0be500027cd6c7d4fa1ada2be400027cd6c834fad2df1000288d35a7b592840ddf0800288509a5344690d501cbe0000c38028037be000bcbdd0001c5ee00021c4308441c7ac000874137a6001095177a400187f1e010c4589b17008f3c00144285191e500061c0f1a1bc9,
0xbf30005d403412a2c6b04f06d7e4003a916e2ec6b1a4b1513efc4007522846b4bb09f0721b5bf3f0001d48a144c4f85c5f6800ea4508d689f0721b4b7bec00027dbe1766fce38b73eb00027cbb16e0d6fa80071e69ad3c1e03941e41c9f246484fa40071e28483c8393e48c4f11fbe8001d49a783c0724f9232422789011f3e7,
0xa7d6fce34d68a46970380030e07800c83037818001bf38d4ef02c0027380c0018700320cc501ec05000c3a23c04000c38a1c02000c39963fd000d0d8a89e148ff00071e61c8390810a20cfec0071e48e6ac01b197f4000871ab012fdc00212628c9802bf6001c798cb2b61c00dfa800ea45d4d635300d04a8b09e7e8001bb0a5,
0xb0e63c9f45213b47c0dd2155c84a001873596a80f6108000dac38d58052eb0800021235601450c1e000c38d580313f0700038a06ee0d3ec5b48b0640030e0784185083982e0018703c20c0e53eb7e1430580030e072284d6c15000c381e1064fadf85080335704c0030e0784181cb4d4844f923410000c61c689f0d703c00318,
0xc6e0001b03546d0006b44f46c000c599371e6400163500035a4f63380021cc65928098ca0038f31965600e3000035a9f01e1718b20001b83c63704801c5700027836c4f001d48529ad8960013e75235827e218004f827c35c4200027cd586d629104001ab61f100000a45622861f000148279aa0373590a8000a4b8b30613800,
0xcb3b6f210004b014b20c0009fb6b2c64100095c2964080013f2bed9c80000e52e8c7f000e4ae7c7e001729c7c7d000e32e4c7c001719c5c7b001711c4c7a000e0adfc78000e02dec770016e9bfc760016e1bec750016d9bdc740016d1bcc730016c9bbc72000690d41ae344698d51ac8e0000b916e2e05d0bb46f0002904f0a0,
0xcc3b8f270004c014b26c000a1b8b268000a1983264004be14b25c004bd14b254004bb14b250000a19756fa49800b7c27e4900097427e48800972296480001432e2de48f0016f04fc8e0012e04fc8d0012d852c8c000286ddc8b00027eddcb791400050db991200050cb59100004fcb5b7321c004b214b218000a1b6f2140009f,
0xa4768a00e580006eede5bdb7f2ee41d08382e3ce01c24af001675bcb7b6fedddc3b9495c0013b1704f05d13a16e2e5c7e56800ea49f0b9941958003a92b04f86b25580099a29653000ba027e5280099827e5200014332ae74a30017384fca200027e63dcb94200050dc8989280005c813f27c004c413f278000a1b8f2740009f,
0x80035a0178f10c41c42835cbf0006b402f1e218c59a54bd0000178f10c41c4298c906978000d694227c9f436cbb00027cbb06b970000d694227c9f13d4b60009f0bbcb50006b402808e3cc5e5a00035a5098bb4b966003a9320560d25aac52072c38d5808]

def bankw : List Nat := bankw_0

noncomputable def bank : List (List Nat) := decodeF (unpack 11 bankw)

def pick (b : Nat) (ys : List (List Nat)) : List (List Nat) :=
  match ys with
  | [] => []
  | y :: zs => Bool.rec (pick (Nat.shiftRight b 1) zs) (y :: pick (Nat.shiftRight b 1) zs) (Nat.beq (Nat.land b 1) 1)

noncomputable def c_B1 : List (List Nat) := pick 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff bank

noncomputable def c_B2 : List (List Nat) := pick 0x3ffffffffffffffffffffffca1de653e41b874c322800000003e9404000ffeffbf0000000000000b519b03af7d8ef80e4f5f4199daf8eec6ef3e00004000007855c1193b47c3ec177beb7af5261f3b7ff6782151aca3dde3f84f8d56b1971a9b33 bank

def c_S0_0 : List Nat := [
0xb64000ef5b8acf6c8001ddb7059cd90003b86deb35b200076cdb965b64000ed1b6ac96c8001d9b6c58ed90003b16d6b19b200075eda962364000eb5b4ac26c8001d5b685d4d8c002b56ceba5b1800362d997436300028db2ad76c60031436457eaf8e1ac05b080960aeb5bc905612ec5c6a2d76ae7586b15642ca598003ddb63,
0xb686cadcdb6363001e1d55b7a00e2a9a028c006a7549b2b652678c7af75eabcd75aec6f0d99b43656dada9b1800f0eaa5bca8c15200c03aa151eca99432734861d7baf55e6bad763686cad99b73696c6003c3aa76f0b59b2000790ddd6ab64000f19bb2d46c8001e23755a6d90003c36e8b49b2000780dcd68b64000efdb92d0,
0xb7d0001c0b71702e45d1392744ec9e38fb80016cd199b32662cc197b386ced8dbd800564dfd7337b0009fdbf2e56f6000bdb7d5c8dec0006f6f801c56342682d014600354ea74d619f016de9bcb785e8bcd7b2f55d6be17baec6ccda1b2b706dad9c007876f601c55b41680a3001ab1534cb0d91995eebd579aeb5d8de1bcb66,
0xb7b6fee1dca59d70c0100cb39674760001c16023d16dadc001c7987b170088290620f70a0100ab39398000e0b005fa3cd6dadc001c7987b1300882906b8439004400004382bfd7e2fa1e4b6d6e000e3cc3d88804416e0c0411923045c8b0004254d1c100a64cc94a514b298535bf37b0001c2bf979702c98050065e2bc1bdb7e,
0x9afe3c8463d9777100093525e11c210f51df04607402339674ceda58cb53e355543351ee3e47d0fb200405be3706fed8db680035e43908977012e1c02023672ce99d9ea0007047a80870ae11c19fe70429c4707c0e61c035006702b756e2db700534a614b2941a4340670cca11352544969111f23d004a19beb7c000ddc38379,
0xb7c6fadfdb1b696d4db1b83776dadb9b980035eddf8f21171c0093c23d1301a5be0006ee1c1c617571a0092f23d1021a1be0006ee1c1c017371800932a3d10e19dbe0006ee1c1c11717160092f23d0fe199be0006ee1c1c016f714029933256fcdec000704e49d13b2782f2e240200e01a030e1302000e1ce086a5b6b707a800,
0xafe0107117eafc01cb740071e420c3885b910007f4e202f01ab6cff3825ba0038f30e658425c80003fa7101700c5b67f9c12dd001c798732c20ee3c0203005e0b8fe8003e629c4d2854f00091eb02710e1c8880671a39d59b8c71634151b8a196a7dc497f2fc5f4be3861e2af46aaa818aa6c5ea9416ea41a5b355b6b71c12dd,
0x8210340316dadd6f8001bb8706f2dedbfb80704e10bbf1e42041dcb3843841cc3524b47a009ca1081e6b6dbe0006ee1c1bdb807085df8f41283b0840420a41ae54001e73b8230422694bc001c03842ee01a0ec2101149436b9400491132870116720f281103cdf0000706f2e08bb907012e4c04301600bfd6e800e3c84086b92,
0xb7d6f80003817671adf9a5483738609a20ad00ee68560ab1542a5463666d0000d75b214ae6cc234515ea31b4000b64294d6b9a0049791e8cb162d2d4fa8c66adf1b6b686c6dfc0047a90a6bdcc8045f8be96e000e3c4188620b730021c2b835ba0038f21061ec458ba0c008e5dc29c20f81a92a23d004e50848f4010e557cb93,
0xb0a60eb8575800e3c42507a46482e89a900561ac25833045c2bac0071e2129191fba1012524a414728c5140024865b5a1d00040320940b8163a87b0e780021cc519031600ae7c038d21802e0590ae54ca654928e512d99b836c6d4da5b400061e6b8d60a173ce2592323644c85bd8000e05e5ce8974ea0180107e4ae1ec3c878,
0x90961cc99883206316cada5bab856f507b24b92ac5d303500a80d9fb3e67acf00014461cd091f2404889081eba506801501b3e67a005a922142ec409b12f012e8dd13a15c0b85712eb001c7884a0f684d29a934d6b2919d203300a80d9e8016a48b909b0f6164f094ae05c2bac0071e212d09a535948c90121ba300ad49a9b0e,
0xb496aa1c0d58a4358e35c0b187520183606a0d21a0338666fa001a130e8f6ea0030971062443b06e4ea97137a5148a009239702b45519bb9d6fadf000752560d15a4b55358c61bc37c710e05c687074e0141b05808c11102a31434c4400ba527e8b89c12623e4c0a093d27249c903a4366680d699b316611702e15d60038f314,
0x9ab75ae4981000e3c02086bac21c020f72fb04c010149103e07c4722b2368ea46f1a255ca7801a9c190ea9cc2dc5baa3056b736fedc9b6b656d0003a971e560d15a4b5561c1c0018083566b08310c756e4402105036768ecadc001c798700320c4318cbaa74e6c0cb18d556a5d47803538321bfb716d6da5b2b6d001d4958345,
0xb656e2d8dbf8003586a8523b000e388632b053800dd70d91accd5b33736dad95bfb630006b0d50a4980ebc038c0170a65490d61b2d99b636a0006b0d51ae980285d70024c691cd398d544a3cb400343ca809a0cd3c2079d595466e371460da15ae75d62ef6f8dfdb73696cada00075248f1495803968ad25aab0e0e000c04320,
0x81f01a011c8adb5b8b75cc000e3cc380231a218419083b250a29c0139047a0103539600ce45c6b8b718e29c70f11ce344680cb18a2f45b8b100e2b0558aa152af559aa4546a7d4da94520a31d82dc5b070dceb7c6fad99bbb736dedb9b6b6c6d4da5b400061c430381ac354ec4038cc18ea814e0035543606bbaf66ad99b736d,
0x9db3d67397c8003880900d016018b6d6e800e3cc618731464001083bb7388eb007800e3cc3886bb60104108890f3b67c97c80038809c0d00c5b6b740071e630c380232420eed4001f66760ac023b320044c80bb25b6b700071e61cc8993004634430833b40007b99d02621c3e87d80000cc8802211212ecc830083c6bec001c4,
0xa3143489506a050005118c34d6b2d11a4354aa95801cbb900a1042903c06c84912a0d40ac4400ba526c4890b92e2584dc919307485d8b1a7a4be264418062e05b0af95a2a85403b07513826d38a6d4b094d23a404a49f5702e15d6df40071e61cc6084b766f0c49be37e63ce19c438e70283d9238d2f09f436bb8010410860fd,
0x89c13697d2927d004974d11b632ca795b29773adf5be37f6dadd1b5800631620384b8142ef4023556a4b71db3bb5d6b60e180061c4192313b7780258830f61cc3571000ea4918a1bbb07001503b3f67ccf59e0017724d89121725c4b09e9372464c1702e1001d498c310624c799234d6b2d11a435448eee80285808e1481e036,
0x9ff08a0cc0003a698d0c1e13f78458d9bbbd73a6814f36d001d49a61ac6312e05087078201c710cc192320638c6560a814e3666e6db9b6800630d30d709f78000942a3d37e614deb9a68a3c1d88ad57aa31db2d8386df1bfb776d00018747a9321c052bbf060010feb905b8ed9c12dd5b070c0030e20c00d963be00c20c3b075,
0x800ea40f0a1bc7402474008093fec3185b0a6120d1702e25d6b60e180061c0f1a194178c0248e91c402004ffb0860ec1819ae05c4bad6c1c3000c381e34327ef140491d23846d008013fec15820325c0b8975ad83860018703c6864f5e2009618c2c02ba2742ef1ddae15c4bad6c1c3000c388310941e0f09e13e48cf0c00a19,
0xae25c2b8143a7b4d0985759be1da6d0d39a2190bcd5e2bb562a854ea9c76000dbeb7f6eedcdb736d6ca000389ac140291e5bc80d8e792133530ca3145289690d8dbfb680001c4bc9ac142f28028640c61883080028850a323c90124748e11b234804009ff6060c402bc678af11702e15c4f1d75ad83860018703c686f21ddb11,
0xc1379e404e9b97000e11c1adb000c3f8f008622c4d8b80479c018350690d019c3324230cf294539e796cd5e63636d0dfdbe8000e26b1e68f572e705c23830007f9c12dd5b63b8608b91662b5a4af300e2b0558aa152d2d5ea9b528a41463666eedb1b53696d0000389ac14af311c8017928ede38a8690019d009810e2104087f,
0x8871021fd3da684c26d0d39a2562a854eb7d6fedcdb736d0001c4bb17813ef4de780f00043a09bd20103d47a0f31e4001095177a20207a8f41e63c8e13cf79ceb16eadc0f81cc383475e0019d406c0d21a0338664b493d24a4233a650c6986160a6949a8f514a25e6b7d6fedb1b53696d0000388a17a00100700d0180008710c,
0xbd15babc1ea3d70001c587bd84861b4c28af734a3001bd679af41bfb686ca000389797ae984429a2192a754e3cd6fedb4000712f227deb0040380680010e2184220e3d500c2083d0720dc9812da5049468cce193318680cd992316328618bb16ad154fa9b528a4001bd379af41beb7f6dadb1b53696ca000389762f0f5003098,
0xafb058f54821023b87756ebb6388f496e2d838600187005006c61eeb9d7b6000bcbdc14ea1cff1be7b2af001bda704b75783d47aef41bfb776ca00038bdb7902bda528c79af61b40000e2295ed3be76a29c4d08450e9ed309be3686895e2b153af60003475b6bc1ea3d76fedddb9b6d0001c40209f7b2000e11c068eb6de92dc,
0xb696fe000a209f35a5081cc7d903235a506d7c40092b25733aa60af8c46f8f6dbfb6c00027cd6c834fad2df08050b01242304445a8710b000288d35a7b592840ddf00050821481e03642489506a05000510a134a688d21aa0397be454fe0083f641481af905a769d53dd5baed8e23d25b8b60e180061c01401bde2287e8041f9,
0xb4e612b8575800e3c5090790727c9189e23f7ce8782493300a025f22e15c4f1c0075269e0f01c93e48c9089e24047cf9897809434c15820445c4003a934d0780e52324227af9404b0c614b88007520789092323e282f90c6a4551a5505b37f6d20004f9ad8fa9f435b457c6f7c6e0bf16caa54aa8d360658c6a704a4919b8b6b,
0xa9551a310d819631af893825248c2403a86e5c2f71bfb6c6e2dadb4800ea4508d689f0721b4b7beb00c1d84e07a4a49f52b8027d2f71beb7c7b60004fb7c2ecdf9c716e7d40184b8821009d52e1a253a6d158bdc6fadfdb9b6d00027cbb16e0d6fa5a78057ccf91f3be55c2f1d75800e3cd35a783c07283c8393e48c909f4005,
0x8df082ab5091b12be9cdf609300cfb41e03b5c2fad2c07a4aedc9bfbdc6fa003a914235a5d84f8390dadfa263ee00a16c272344403a46a2b454a6d8d727d4d82704683b078dd1b837f000510a11ad13e0e436c4c2eafb402b606bab841d83c7b8003a91428989f0b8bec6b8014af8520780d92c22541a814ce8dc17e2d94c2a9,
0x8a114cd99edb736d0d95b837f0005d403412a2c6b04f06d7e25699ba5332a6594a8be7600094fbe9538f71bfb6b6f8f6db6800ea45b8bb1ac692c544fbf000a15027a2b44a37c6e2ad5526c4d82734e0250488060ec948cb29517e8341f03d7dc1e92bae17d6dc9b8b7f7b8df5b5800ea4508d697613e0e436b7e7de15515805,
0x8081fa3f0899123a07e000212628c9802bf505a7edd53b6001c798cb2b61c00dfa16c66e9acd69ae54e00df923d004fc43488d7b8dfdb83656f8f6c007522ea6b1a98068254584f3f3162e6d461856d0dfc0037614afc9a480000e708e00e7158d09a0b4077eacd4600354e6e8d91b735c6f0da9b94d8a053c27e0d22344c09f,
0xbdf78e005d2a1d2be550a81682e05693380a114c800316a2b6554a889b12624046a714da96129a4e48e9013ea734e09b1702e16fcdededbdc6fa003a930e4809118d242aacdd9bc37a6f8df9c3388714e39c1a3e0dafdc0202a03e0700d1f53cc780720cd190ac15029c006a2457349388f49b9b6e6dad95b400021c6ac04bf6,
0xab655eaad53a9a52ea4d47a8a3e2734e28032203f87c13419a50d5c0083c251075905206be40f12f25afd0ed3aa262b75702e15d6eb1fb28c15a701e92dc6fcdededbdc6fadf1bfb736ecdb9ba3726e2dc1b636b6d4da5b4365001c79239ab006c65fc8050aa0f02c0600ba8ad06a3146e000a232aacd581a43566b2d7c1cbf8,
0xbae17c2c15529651200d9ab716d6da1b2b636fe001a1b1513c291fdafb010011cc2dd76c711e92dc001c798720e420428833fa07e01507b3f67ccf59e0017f0874bd9762d05c8ad00a4e49458a0930ec018b99662ca5904488613225d402764c69893a8027ee6d15911f37669cdb1b13606b8ce996328634c313d1c84815d2a2,
0xb736dc0018714300a42dff8061041dc3b07512e97d2927a004a0cbb1633008c90db370b4120cb1bd37c6d0721a2190a555e2b1560a754e00352c2f9e3bdc6fadf1edb7f6d6dddb9b6d6ca003a91436c06b0d58a462aff95d8035123bda50b06eed95b400007ad0db01ad7fa001df1fe71ee096e9c47a4b716c1c3000c39963fc,
0xbfc78ebad6c1c37b6da00030e2860160000612e24c4808f11a9e939a704d8008bb1b13606b931a3255aaa5529680b43786d8d343e7ccf79ed3d01308890e21842cf239104069d509b4562cdcdeabc006ad4743f57fcb75460ad762ed9fea3c0caff1d2b1061ec3986ae178ebad6c1c37b8df5be3db6fedc9b8b706eeda1b2b74,
0xb736dadd1b93716e0db1b5b6a6d2da1b280061c00c8331407a6ae013ab45081c29bb707036c5a184554a3945003538321fc80080083c1fbfe5182b5d8bfd478195d2bbb78ec4187b0e61aed970aeb388f496e2d8386ff1edb716d2da1b2b6d000c38a1c01008059ff81739eb71ff28c15aec5db3fd74ac4187b0e61ab851e065,
0xb1407b010028340660c818ae15d6b60e1c01000c3a23c0300a1642ba322ec9d8013b866ee98da2b21c87c4880047f4e44839e208a10dda1a24366d8740de36036cd70d333a6585d18d1686194f3c156cad5572ab554a9d5329a52ea4947a8e51400d4e0ef518320770ad5b8ff1ef3aa76c8f1e4c015c2bad6c1c36f8f6dee37f,
0xb68000c381e31806e6b49fc074b8200010064b0d658f31a62e56c0519d34458cb11612c0a694f3bd0063255021719e4c10e3bc092bad6c1c36f8f6dee37d6f7015bf37f6d8db5b2b6e000c388331806e6b45213b80c0198e31862ac4d893dc6fadeded8004e7015febb14070091e3b679300570aeb5b070e01bdb000c3801906,
0x837355025adb3600cc798d317014d68b19622c2581de803192f010b0445d700596bb176cb60e1b357b8df5bdbdb80adf9b2b7f6c60018731806e6a85213d8100198f31a62e029f635c2c6588b096077a3250b930012501198e956a00d580e545ac2183b060b61601eae25d6b60e1c015182bde43dc6fadededc056fcdd1b2b73,
0xa9a006a71460c815b0256e2e25d6f79d53b65b070e02b7e6fedcdedb746e4db1b2b6d6d00018703c0064181bc0b0049d92c1732b6df1ed8006fce353bc0a00cc798d361014fb1af9632c4584b03bd006325e021608c0f802c0880f0199aa8c15eec5db2e15d6b60e1c01790f71beb7b80adf9edb656c6dfdb400061c0f083318,
0x8d332c2e8c68b430ca79deab656aab955aa754ca5d4928f51ca2801a9c51832056adc5c4f79d53b600302d702eb5b070dee37d6f8f6dbfb6d6e8dc9b8b706d6da9b4b686ca0018703c0064193eb7e71a6ae06308012f0dd093025e4b42221742c58c0540a368ac8721f1220011fd39120e789da1622c2580740de33aef55aaae,
0xb7f6dcdb40031871a27c35c0e00c218418821009892e1a734425d50a9d4ea00c012994b0310afbdc6fadfdb736d6cadf1edb6c000c613eb7e71a6b45234b81ac20049387860f09311f44cee906a0e40c5c0ad1544de945228900ea1b803097106208401764ea9713b0027707c4880047f4e44839e2768688b19b61d0378d81ae,
0x83c0064193eb7e697044c6a8d48e2d8aa20506c014230444344c2078412528490980281af02073b166a6d06429f562a71db2e15d6b60e1c016feda5be3db6c6db5b980061c0f0833180729f5bf09f820f91848057caef170aeb5b070e0080061c0f08303969a9089f24681e018430831042004ba624b89d4d129d34ea85ee37d,
0x80061c0f0830394fadf850803826441fd3913e241c721e2564ed0da0e81bd031db2d8386ab95abde6e6dfdba372000c381e1064fadf850803357048881f17f4e4472107564788da3b48183a06f3ae188ad5572aa53200d9abf247c0092c15f7bc53de441000302d702eb754ed96c1c36e6dfdba3726e2db1b2b636f8f6c0030e,
0x17ea3a05f3b182800209ab552cb75db1c47a4b716c1c37b6dd1b580061c0f0830394fadf850c157be3705b0c417eb8575ad838700547296532aa9b8b6c6d6da40030e072284d6c147be3705b0bf76304a08bb65c2bad6c1c3802a394b2aa7b6dc5b5b69]

def c_S0 : List Nat := c_S0_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  autoCheckFirst_sound F c_K 11 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := [
0xb7d6f8f6c00006358279bc37a648e36ca4190049d1319722d08a90e93b266df1ed8007140ddc1a7d8b69160c30500a0242c13c0961249993245a8b90e21d36669970ae25d6b60e1c01000c381e03748d6fee4ab182ef7cc599b35e6559bc15828b8575ad838700547a975566754d3dc6fedb1b8b6b6d20018703c20c2841cc16,
0xc127be019019702be1e8ad0720dc550a82714b095d29a4d48c91d201b01b6674cb0be328634c32ab554a694ba96526a3d453f1006b8170ae25e500601bd25b8f456ea8c15aec5db2d8386f79bfb6e7b8df5b8b6c6d6da9b4b686caf6c001ac4fa1b5870036b227a0d0060e41b84c8977e29352327a0049d9e92dc7a2b756c3dc,
0x8fd3d67397c82402d0490195048036cce8be328634c3176554a694b29351ea2a0d00383700d6e9c47a4b71460ad762ed96c1c36fedcdb8b6c6d6da9b4b686caf6c001ac4fa1b587003838fd0758c8570a716c1c36ecdb40030e35600c4fc1b60a0140484b0924cc9921c43a5a1339a754422866858278fe4f0a2d45cedc0f001,
0x80383ab756c1c35182b5ba3716e0dfdb43650001b5871ab00a5d60f80612624139a703626c156aa91bc36c4e89c3de7b53e90e2186d9c8ab40083a00b8167ea73d6e3b60070756ead8386a3056bdc6fadfdb93716e8da1b28000dac38d58052e4c520f3f51d02f95aa966e8dac0021235601450c1d368aca0c8e43e24400410c,
0xb1935908dd70c9190aa9de8032c6f010b93166adc5edb656fed8c0027d1480dd23d54844021a8b4f69abe404bbc802b75712eb388f496e2d83860018713b47c0dd2124448d084028510b215c2b22846500570aeb5b070c0030e6b2d501ec207f40ac890242167dcfc1ec3d03a06d8d3568aa5529b63606b93ea704d82704888d,
0xc232610889d421270711e92dc5b070c1d968438124bda360baf71beb7c7b6dfdbb36e6d8dadb5365000c398f27d1484ed1f0374855721207d4aefc0cea0c10ca609426718473c011d502e98c8000434efe9c8aa104842c019ec3d1074003f9762b7575bb6388f496e2d8386dfdb637c7b6db9b280061cc785244d06f62923b20,
0xaaa5c2b7913b736dcd8db8b6c6d6da5b437f00029050b545630a001aa1556698d7b3784ad95b73717b8003a90a469c9f1aac27006aa5553656e2000525c598309801aaa54037067b656e2db8000a469cd54d6c25000fd1cf8a20fa0183d0721122192ba4d50499c011284c6830dd9a733a2fcca2ba544a694b293006a80760cf,
0xc0380270c6d8c217cbcdcf337760cd54b29955463547994526b85712de44f0a001b7f6e6db9be3db7b8d95b53696e2db1b5b630002904f35406e6b2148e45647c60b910544020860cd1fafe4f59e139cedd7c82403c05a05801000fd901bdf73eb756e40380270c6d8c217cbcdcf3b032a62ccdb2e308cd54528f52ca5d4ca9a,
0x801407050728c917e2c144a96806dadb40001432e6628034240e92430e89b065051ad8569884300200c9398eb1962cc50aab7c7b6f71beb7b000de9c1a75854c14028090b04f116a2e2ed064258492664c8da21c43aac8b40e44c67c4d3910544020860cd1fafe4f59e139c009dbaf90480780b41c81680c003f63fee7d6eadc,
0xf1f8600249e12f24c495172174180012334869a92226b5906f0bce0010386b656c42d0005c450cb95609f26280385d0ad7c81681600501c14160cdce24037d8701b12e25c0f4975add5b8a25ee3680009f0b88a1972ac262803e3d0b6141af000292e20a15630b00411020a3f4f89da39c4f4981280124f09792624a8b90ba0c,
0x9e038e00087319620026190050640c4001442844f8a044786201419031406006178e5564f7df63606bab89709b44043245f8b61b83117ac0a7f6ec0051d15e6bc577aee5b0a394b2995546754d3142e29c8499b155ea78d125c0049343919452620001b737b8dfe02b7e6dad95edb7c6d4dc9bdb6c6e2dadb48004f82904f171,
0xb03566df1edb7f6d6db5b2b696e6f700027c2e3d481e13be3d3165c9ad868e4402017218090e79ed3d8708003ac8644a090a0c4082fc5b42e52ca389d1300060255022427833e1392f25a8b90e2175c4fb1b12db7a4b71e8add65cacc648e56d6da5b2b6e6e6d8dee0004f85c7a94498a51651f71e98b2e4d6837866f5409812,
0xa7c2e3d481e71e2773161bc2954309cd321c0030d59bbb05c0125b73dc0009f0b8f520784ec521ac86c028a99522c22d12425f51a00801a44344a3cc61a13168650286f100c501b04380adf9b4b7c7b6d95bfb7b0009f0b893b1486ad5883986a0092925c32c6894aa9d006a385f8b641a81400c330ec201703ec6c40d82484f,
0x9714ec98d3925149800a0524d34e6d0d899d32c6516e2db544ac957a9a52ea4e1800351833c57a2f4387fc00a301cc1c83b093628b8218b606bad89708490acac202b7e6f8f6dbfb6e6e6dc9b636b6d4d95b43dc6f60013e171ea40f09dcc435b0e00125c49a688ca29e52600d4e43486cacc390806f8f6dbfb6d6d4d95b9800,
0x83c897140d689f8762fd4aa0d32c0052921c00433df4aa0860bc21b4375670e4248760dc1bd703ec6c4dadbfb7c7b6db9b9bdc0009f0b8f520784ee1d1a519cd10d40077162adf92a3518cd21b33787038c708e06fed99edb6e6d0d8dee0004f85c7a903c2773121c8003c273ce581e02c050023526aad5c9f1562e8598ac80a,
0xc40000708e02db7a4fd96e3d15babcc001ab61f0fc0041e836b6dfb2dc5e60004f9ab2e41b58a30e87d0b155b71000291588a187aa78d10c94b88580100149a824ca0bc526a4801c3b0e4201b6b7f6f8f6db53650005c41d03c897140521ad878a44ca0bc49a824010014b8858d10c953aa70390806d4dfdbe3db6da000b883a,
0xbc98370061fbf65b8b6d79bb037a6ccd31a053eaf158aa153aa71702e15c4cddee4056fcdededb7d6fedadbe36d6eedcdb70004f9d48d609f884c80053e92e6584b00864ec975311a253a69d509b4562dededc056fcdfdb9b6e6da0013e09f0d7104db2b44fa3a04dbf587cb740041b87efd96e2db5e6dfdba00013e6ac36b14,
0xb42680efd59aa351800d49991320638da9944f0995268a412c21c390676ccf6db9b6e6d0d95b537f0002783697188a0298bb1680adf9bdbdb0009e13e27a2e71100531a633015bf37b0009e13e27a2eb10c04b5e6100140536162e0189412624a0f01d9592b01dc3b07541c83529a5232a6594a8be88107c01001479104003e0,
0xb656d2dfc0009e0da5be241b81d4d1403c3f156d0da0b4077eadd46003534668cc1973726753f3994ae2944f0810f41a1b33db6eada1b2b6c6fe0004f06d2e711cd9b451cc01e1f8e7158d05a134077eacd4600354e6acd51a936a6b93c26c14c260468696ccf6db9b686cadc1bf80013c1b4bac46366d147300787e34055343,
0x8aa152fc959aa353ea41462db5d6f496e3d15babc1edb666e6db9b6b696d00003697714b12e188343fe0051d3c9784f1c780ca15ed29702e1518a7d5eb776dada00075214a6b6250a777eff035bdb0005dc52c7a8926cda28e600f0fc54b42686d05dfab351800d4798a312620da98d4f0e65230a312a1fc370666ccf6db9b68,
0xa8a00712d712e15c0f48052eb5bab716db2063ec798eaf000d12223c4688adf5ee3db6f6dfa02b656d0da5b5b6c6e2dfc0009e0db13867969544998d3b6e6fe00036a7d1426b5c144d1ca5dd59279368dcdbf8000da9f4509ad719130020290367d0ef89a108e493c3934bce38738d01962dc03c4a000708e043f0d5124560ab,
0xb730001ac509ad4fad62281a253c974649636fedb40006b1426b53eb4c89ec14048052664c82584943a870b426789a1609e93c45a8b8bb27a898264f8910010430450fd3d6784e72f90480780b40b85200000b9f7be80ce24038025c04907d2be5683b9542a01ad38a704ae96129a5248e9011f9b033a658c6986556a694ba8f,
0x8a135a0dd3c3836b2d362a31e00c02a2237b7b8df602b7e0009f13c2742dc5d0b827a8a6fd0e000073e5752b07a00c5e84d00a4ee5cd6dbd25b8f71bec056fc00035b7e4f89e13a16e2e85c38f31964ac818a008b36e32cac5234e98d5116819ef81e3a1b8a085a27ae15eadfdb70000d6284d68374fb144da2765645d872b7f,
0x8092704c4932244308318184f0860ed71000ea40dda4354078d31213192771553a8978a4018bab208a6a00ddaba864b70761282424e89e9305de8d91242f4188121d05d09e0ec1b00508c1110ba1633aa685b28e17ea586e2aa5c2b8a28c2a328a4c430894c48b82c3c74648b57abdc6fadededb7f6ecda9b8b6b6d2db00006b,
0xb056081501e0058aa5892e9a253c3242c13c8a88b5170e55645e0da27c738d844d87a5c2b885fa96188a64cea9a1b8aa86faae36cad9e3af56405d16dadd8acf496e2f12cc028b996585465149a636fedb5b9bdb7b8dfa02b6a6f6dd1b93716d8dac001ad06e2853e06b7060f2ca9738ae078f0c0b3800001b83c63704801c56,
0x93d27915116a2e1caac8da17573915db087a00cc8229c5878eb85712f517ea586229933aa686e2aa1beaba1519452621844a622ca98dbfb6d6e6f6dee37d6f6da9b93716d8dac001ad06e2853e06b7060f22cc3c0880e402c3a6c0d76252e05c2f1d7abdc0006b53e03c2e31600202a0500700d1f53c0001fa9280124ed1520c,
0x93d13edf13a37e71c9f22d93c45c0247293456459cda2647382203d006640876298cf2c25804113b5449752e22a34e689ad0df33b1654f44f55ca680100389ca7064a16420b8820054608c161e044894b817a8396e6dfdedbdc6fadedb736d6e4db1be3650006b41e13d06f1689d809454c158205400b154b125d344a7864858,
0xc0a36c6755a2981d23111aa224264fc9a9297caf1c26c3c0883254e1a253a6d1589bb5726594a8bf41a0f2151a7542651488035251285e209003169702f5073015edb7c6fedd1b636a6cadb9b5b766e6db4001ad0784f52345d050f54fa9e0000c659290e2180262e00a640c7df535a8146d158c056fcdededbdc6fedcc00752,
0x8040320580a9d439e724003ac5b6b700071e62cc498a002011181fa1c07a4b700071e632cac01c5f4284a80087d67af8496803262a6606a10189129702f5080d95b600035a4f53e9776fc91dc6b4b8bcfd0e00008b8f49fab585bab716d89d0ee2884cb807d22184127c4a29fd3aa624b80083d24e2d5034bcbe12b455cb5c5b,
0x93d4fb18c00a094642f228c5052400801c4e894b817a8390aeda9be3db6ca000d693d4fa27a3102a8b87d63045f1441dc3a0994fe945262750044c12721a32c650dd8c952aa455ca9c006a489595a17e55c5e21341a82400c5a42b17a252e05ea0e41e040088b717837c7b6dfdb5b6a6ecdb5b280035a4f53e9776fc91dc6c61,
0xc5d78e87d0b00236869c678c9882ac550aa053912970039078110250546b518d7ab6c6fef71beb7b7b6dc9b5b6a6f8dcdb736d0006b49e89f8ca0aa2e1f50004398cb25013191f095e4a895630be910c9880124e328a44ab8bc4120062ea1f42c6d0d38cf192ac550aa0539189702f50721102537c7b6dfdb53736dcdb4001ad,
0xb7d0009f0b816e4ec5c93d468886c6dbdbdb0009f13d1758ce0062d2094062f05829251200e32839065129702f56d4da1b280035a4f63300822041481af93e2769d51c08c0eb23212b426310ba2984f46744bbef00c564ab3208a6250b8a734e894e1524e362658ca2ad52aa45e91301be2fc5e2dd5b886915a0d412bbc00c3c,
0xb070b6160208052664c82584943a87067aa234f1622cc51002f7de3ae05c2b8a3300289c2d9470bf52c3114c99d534371551b05563a55a803894bd5b6b7f7b8df5bdbdb6e6db9ba3656e2db1b5b696f8000d689e0791a8123fa3d844c0c9003f0750ea9c27a4b71e8add000c599371e6400163480a63ec740346780adf9bdbdc,
0x8036ca0005209e1411b4013db6f80003606a8d8709e8bd279cb756e0420740e1a32ee86300c1a03342a82d03a038d43105e0b6160a654928e51200e252e15eadb1b53696d0d94001ad13d1ac982178c83240029e8d25b8d126f4b8244410062e8c82340978ad0293b2757a46d16e2b23ae4d1779421ca4ac04a3345a845ae308,
0xdc98f66c5bf800b8ce2e3d1b06fe002e23898f26b9bf800b84e1e3c1a76fe001c15bf8ee689bf8007016f63b19d6fe002dd37f8ea659bf800b70df63a1946fe002db37b8e6635bf800b68de6391866fe002d93778e2029bf4050009d93d27c4e89e2380076cc000d21a835c688d31aa3591bc0337d7b8000b916e2e05d0bb46e,
0xa986d80004fdbb96f2254bb6b000286dcc8852cdac000a196b21d4ab6b00027e5adb990ca51b500096429642a936d400050db7908a45b500013f2cedbc83520da4004b014b20946b6900027edacb1902a31b400095c296402886d00004fcafb671fcdf37f000e52e8c7e376dfc00392b9f1f4db37f001729c7c7c368dfc0038c,
0xb7100028660c98552dc40009fb8b3064baa86e00025f0a592ca95b800013f70e5fc95548dbc004bd14b25151b6e0012ec52c93544db8000a19756fa492a16dc002df09f922a81b700097427e4829f6da0025c8a591ea79b68001432e2de48e53adb4005bc13f2354e36d0012e04fc8c536db0004b614b22d4d36c000286ddc8a,
0x8004ee5de53b1d6f60013a97794caf5bb80099a29652abc6ee002e809f948aedbb80099827e51aba6ec00050ccab9d2895cb760017384fca1568dd00009f98f72e502b26e600050dc898927d58b730017204fc9e560dcc004c413f27557b72000286e3c9c55adc80009f98771e4daac6e2002600a5934aadb88001437164caaa,
0x808e3cc5c9f552960eb5ed800ea4c81583496ab1481cb0e35602123b450072bdcb3db000dddbcb7b6fe5dc83a10705c79c038495ce19ed800b3ade5bdb7f6eee1dca4ad700f6e028004ec5c13c1744e85b8b971f958d85ee000ea49f0b9941956cddee000ea4ac13e1ac954c81edb7b0005dd3dca963edec002792ef2a18f37b,
0x80035a0140471e62f2cc3ea577df1b220cb18eb224620017c03964e8c991833e482e0478f2570af51df28e3580035a5098bb4b9642813fbe98d81f52c3e12bf1f650c759123123580035ac5da5a7d962020808ff3acbe5f401881e4ac948017c03964e8c991833e482e0478f26009c27a4b71e8add5c2bd477ca38d6000d6805,
0xa3c792b857a8ef9471ac001ad00a438a131627c9f25b0dc92e8963c84f4e2014b6cab8891ba33c668b0fae36441002f8072c9d19323067c905c08f1e4ae11df28e35af5968000d694227c9f13d4b58e12a6544a794c0013e1779692c020a134252c800be01cb27464c8c19f2417023c793004e13d25b8f456eae15ea3be51c6b,
0x8b640a0d80285c4683a65047c4fa26e3707b0f2965f7beb8d92de330017c03964e8c991833e482e0478f2570af51df28e3580035a5089f27db0c5da5c0a04fefa63eca100027cbb06b96ee7cb71594e294e3cc7484d2186e0bf44a8342783b00b2ae3707b4b25725abef968fae364418b112a330017c03964e8c991833e482e0,
0xc01384f496e3d15bab857a8ef9471ac801d5032750001ad00bc78863166952f0ef105036fe8021c27a4b71e8add0000178f10c41c4298c9069771e136c952d83511004e00a0d902cb98cc005f00e593a326460cf920b811e3c95c2bd477ca38d6000d694227c9f436cba8e491e4095416d1ac001ad4fa1b5a2cb98e491e40954,
0xa057c6248389ec38c09008cbb96f03a20c4a5c519a3dc9e002f8072c9d19323067c905c08f1e4c01384f496e3d15bab857a8ef9471ac001ad00bc788620e2141ae5f3e4616003a903c47c918a0cbd7c80149091f06c81902be30e271808cbb81d1b25d4b82bd2d89484142684a3347b93c005f00e593a326460cf920b811e3c9,
0x18f29be131701b88989c009610c1c02cbd24247c1b206]

def c_S1 : List Nat := c_S1_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  autoCheckSeg_sound c_B1 11 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := [
0x8c44241065d0017c03964e8c991833e482e0478f2570af51df28e3580035a50836a7d984708e23d17a52fd6eadc980000d68059827087b010386b696cad80000178fcc02bf2d12c3ef8d92fa3ac891892f00c9003a875659801478f81e4c01384f45e93ac5bab71702e15ea326460cf9203964e8ef9471ac001ad00a0238f4bf,
0x800ea4024a1cc61331925ba7581d1ee4f00013e0248706b98a05002355396559273578e720c5e20a244f99a930300b30c8f2001611fe38a4029d2d494841426848624898eafbe5a4c28cc711e92dc002f8072c9d19323067c905c08f1e4ae15ea3be51c6b0006b404f1e2841b6623e4612003a903c484918a0cc38ea9624495f,
0x8e593a326460cf920b811e3c95c2bd477ca38d730a364c9802700002db983321e92dc0006b78f3199940016dc5f5e028a5ba7f81d1ee4f47d9431ae60cc80006b435cc95b8bc262cb78d931e3580035a026642120832ca5a9d75e2b62614c4002f8072c9d19323067c905c08f1e4cc65c2bd477ca38d6000d68090db31da33c7,
0x84f0920ecba0054f52ac4bc6e10497cb14ca96a105090c49131d5f7beb96916000a3c984f81e4c01380f48002dc5b7129702e15eb19864c8c8ed23467c901cb2763dc9e1df28e35cc19911b26480035bc7a658974f51b8ba07b3e29648815c010748829035f2060ed3aa8f72796ebac8b0fae5a84142431244c757df2d000be0,
0x89b1852263aa570f45d93d0978dd07c003f65b906d6dc3f0ec1d43ba528e92185f4408f727a212eb5e6ec247c8c89d3300006d27f335090410028f2594b5984f81e49d75e2bb96c4cb8d9324778e519e32651c9d92123235ae15c0bd4001ad998788839347f4ef1db96e2b29c529c798e909a430dc17e0a48822543c834f81f1,
0xc425d6bcdd848f91913a660000da4f6678050a40f01da2541b0057095a4a65c138c7984c36e348e89411f13e89b1852263aa570f51ba0f8007ecb720dadb87e1d83a8774a51d2430be88110975af376123e4644e99b3300006d073338049382508990700145ac2183b060b0b817115a4a7080b82718f30986dc691d12823e27d,
0xc408f727a212eb5e6ec247c8c89d3300006d2833400492483082182b040a80e63bc915c51ea4d8de3de434aba4e8e720c5d1ca1f40217ccbb032750643b6200754899f85ba4f11700199cb82101704e31e6130db8d23a25047c4fa26c614898ea95c3d1764f425e3741f000fd96e41b5b70fc3b0750ee94a3a48617d1023dc9e,
0x9d51d030a504898f85da3aa7d4f495c4d8970f51b83b8760eb07d290008e910970ae07ed21a0dbb6802bad6eadc5b62fa200c887ebcdd847b91f27a4644e99800036cd1274892618522788b800cce5c1080b82718f30986dc691d12823e27d13630a44c754ae1e8bb27a12f1ba0f8007ecb720dadb87e1d83a8774a51d2430be,
0xa7d69f61401cd62d12a9319a68ef351f94d34387fc18849999348007522760f01bcd58ac3340049283b1b648adb5baf49fb2dc5e6ec2660000780dc525be9a92a8a798347d1c6664d2001d49a13779a71b2688000d534a1222460613c02cd099e4f11700199d336101e92e0429388088f2be41142697636c898192011a4fc1d4,
0xcaa9a5330007521489f26c2518e81de434b717d1b4e7c1d001358ad1685b6b75fb2dc5e6ec00b2634c534a6600027c0f01cb4969a918521077069f66b95f4269589487a7d11b80410c0ec3f4f5a5139c36e3ac7417d2624548890e22a369e18370fd6e81603c0917cbf65b8bcdd808611334a6600027c0f01cb4d48c29083c87,
0x8c517a2dcc0c6f9690fe373c80d21a0338669a68f4560ab1542a5f94a592d22e42c8290133269000ea40f1b08a59b60248e11b23480669bf29b2b8818b030033557000027dd489d83c48d368f08cd00124a0ec6d9231de6bcd803cfd9de2dd5b8b6e1faf37608341da19003355700439980009f7522760f1230a49b31b61ec41,
0x93eea51949d83c9c12bc000db83b0f64c2db5bb0fdfb3b05b8bbe66000ea51481cb496aad15238a414337e392459021c45a1c60232ec0c9003a8754000c88372316dbf65b8eda1fcd2001c78d5d812eec584fcde2be9590987d2573480003948e9f4bbb7e62f376448c28da1f2452548eaec2694cc000290bbb7f9b92b4788d5,
0xcb48dc1a4340670cc8f4560ab1542a5f949a90138514b3c43680e7004f0860c56fbc99993480013e2845109dce2010d31f3b505f2ef093bfb91b1d9fb25d5bab70b1c3f5e7361d803706c496694cc0004f8a1752276d0da623f1493866ecdc9bd2de36cdf2a9361d84db5df36902a2541a8e800cd55c00d81d84909f34a66000,
0xc479d4b76728004273a56e4e500043e742db9ca00003ce787f3900030f9ccbce72000e3f395d84cc9c6000d54e4708e5dcc07c0e61c1c94ae4a892d223881a2340658c517a2dce146f7a2f4a1fadd5b81aa5646e29a530a58690d019c3323e47a2b0558aa152fca4a49391f22e42c8290134a6600014b38c6ec6f4dd0fcb786a,
0xce49d3396734ed9ce0009f14228827a78cc3616003a903c48c506780050be1291c21f2f65a1402638fb1de514921d6334fd9e105a07a0200083afee36ca48fca0cc023c406f26714d85bf34a724e69db39e74ce39d40009f1422880f677bd19d20028bcee7ed392740000133b5e94e800104e763b69cb3980010d9d700e73000,
0x8017c058d2ec7691a5d93b47b93c5a131c779233c66c2e05bf3be72ceb9d138e694e79db39a7200027c508a213d48d3ca14a230028242803900b3c0aba4c0e51b84ba758f727c7208a112218f8a622211dc044922183347ebf93d6784e73b75f20900f0168240006dc7517d1ce0ec9891521e4246d5c138a6c2df9df33271cd2,
0x8000773e200ce600050e7bae19ea000a2cf65d7394007539ea016794f09e6005f01762d058d3b2634bb1ee3bc7693d24646cf19df362712e05bf34a7180027c508a24f438c04490cbb40c064801543a87566f4dd1912326e4b700106e75ce59c939e76ce69c73480027d13e0e523cf36a92ec023e59aed586448c00106d0683c,
0xc2612436cf6024976064801d43aa1f52b0009b83220dcb791934a71ce49d739676ce79cc002c3d9113f41183cf59f800120d0360d3d67e00047f4082f4fc00118a808589f80022ed000a33f0004599fe1167e0008a13f820cfc00113a7ecf49ed3dc0013e9f8f267bcf60011927dcd89c73d40027c9f4b8a7a8004933e5704f5,
0xcf59f80001e5088f69da4f1768528b511cd29f533271d009fe0001bd074c65a23ba1d9a8006829339a53ea71cf80000f122d064c51dc454928dc334498900f47853926f4ac0780047a8f31d60b41d939266453f38db410b91702be8b1132214244d89c13b9a539276ce79cd3a6774ec9993d671cfa9fa0001e2450734163ca6f,
0xd148ed440005bda271fa87800ba3449404d2a1c001c9d114bb34a8680070344141cd2a18001cad0f2f73ea85800b37438b1cfaa14002c4d0d3013ea84800b3b4311c501a10001afd0b4373fa8400069b4291e4fba10001b0d097f2edc000db17d05a0ec9890f1b679801013419844e49cb39a76ce79d338e7d5079f140a81cf9,
0x18bf3968d51ba380028e8eb9c94640032aa3832272518000c628d8009cf3b68b80000546a51514a2c0026551991d44e8b0009714620ece99c945800005a2f1b671d150002828b4a4a240004fd158fb444005cf]

def c_S2 : List Nat := c_S2_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → False :=
  autoCheckLast_sound c_B2 11 c_S2 (by decide +kernel)

theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg2 a (seg1 a (seg0 a ha))

end PEqualNP.Outside.V_meta_75396__k8.Face30

namespace PEqualNP.Outside.V_meta_75396__k8.Face41
open PEqualNP.Outside.V_meta_75396__k8.Auto
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x8330000c81883005e00000000000000000000000000000005c0b400000000000000000000001602b0540a40002804e0980000004a0000002400000000000000000118220420800000003e0780e8000000700d81a0000640c01702c0000000002a050000130240000880002003c0700d01802c0500901001c0300500800c01001,
0x8000bc174000000001702d8000b40000000000000000000000164000000b015c2b0000000002a8540a6000000000001480000000000000000000000000000001440005009e138268000001302580009400000049000120238000000000004608a110218420001042003f07c0f41e0000000ec1d0000720e00000006e0d81a834,
0x80000000000000000000000000000000000000000041882102000000800000000007f0fc1f43e07b000000000000f41e400078000000000000001dc3b0750e81cc3900000000038870000000378000000000006e0da000000000d80003586a0d21a0338660ca19000063000188308600be000000000000000000000000000000,
0x8a7000000000a614a29051800000000000a20002845009f13c2744e09b1342644c00012e0004b0950000000000000000000000000000000001280004980000000000000000000000000002484889011e0000000000000000000000000000000000000000011c00046800118000458001142244408710c0000000000000042884,
0x8cb00032800000000000000c90003206380018c00000000000000000c518830c0000018400000000000000000000000000000000000000000182000600bf0002f8000000002f4000bc0002ec5d000172000000b8000000000b716c2d45a0000002cc000000002c8000b1160000578ae15a000000000002b0558aa1522a000000,
0x8e91d039c730001ca0007200000038c710e1000000700df1bc000000dd000370000001b6000000da0003646c0d71ac0006a8001a834c690d100000000000000000000000000000000000000000000000000680cf0000000000000000000000000338668cc0000000000000000000000000000000000000000000000000000000,
0x9112200000010f0000008710d00043000000216428001090000000000021041c83105208000819022024007f8000003f87e8000000007e0001f63e87c8f81ee3d8000f51e83cc790000000000000000000000000000000788f000000000000000000000001de3b8000ed0003b0758ea000000000000000000000000000000000,
0x8000004b80012d0000000012c00000095800254000000000004a40012800049c0012624a490918002440009092023e478000000000000000000000000000000000000000004748e11b2340000000000000000000000000000002320008c00022e000001160004548a00000044c00112000000000000000000000000000000000,
0x800000000000002a6000a90002a25400000000000000000000000000000000000014f29c5340014c00000000000296000a5000292000000002900000000028e000000000000000000000000000000000000a3145000510a1800000508001412800009f93e0004f4000002784ec9d1392704dc9b1350004d0999322624c097800,
0x800000000be8002f85ec0017a000000000002f2000001782ee5d8000000005d4ba1732e4000b89700005bc000002dc5b4000000005b0b596a2d25a00000000059c000002cc594b20000000000000000058c001622c25800015f2bc574ae15b2b4000ac800000000ac1572ac55400000000000000000000000000000055000000,
0x98f0000000000000000000000000000c700031a000000000000000000031862cc50000000000000000000000000000000000000000000000000000000189000620000000000000000000061cc300030a000000000000000000030860cc1000000000c0800000000000000000000000000000000000000000c017f0005f800000,
0x9b9000000000000000000000000000000000000000000003706dc001b636a000001b43666c8d8800360000d780035c6b4d61ab0006a8d49a8000000d39a634a000d2000346688d09a033e6780000033a6700000000066ccd000000664cc0000000000019732c65400000000650c9800324644001900000000000000000000000,
0x9dd3b8000ed800000768ec9d83ae758001d5000000ea1d33a4000000003a2740e79ce000000e69cc39600000000394000e480000000000000000000000000000000000000000000000000000001c8000000001c738c0000000000000000000000000000000007140000038870ce1000382700df8000006f8de8000006f0dd9ba,
0x8004007fcff1fd000000001fc3f67e8fc8000000000000000000000000000000fc0000007dc000000007d8fa9f4000000f9800000000f91f1000000000003e07bcf70000000000000000000000000000000f68000007b0000000007acf5000000000f4800000000f41e7000798000003ca790f1800000788f08003c077c001de,
0x800000000000000000000000045a001160004560011522945089c0022600089400224446888000000008851021f0008790ea1c00086c0021a4328610ba160000000021542884c002124220000000042083c0000041c8350620b00082904a0840e819028000000010220340400000000000000000000000000000040200000000,
0x8000000012780000093926a4c0000000024b49400124a4848e000002460000000024548890c002420000000000000000000000482900000000000000000047e0011f0000000011ea3c4760011d0000000000000000000000000000000002390000000023846e8d80000046a0011a0004668c8002310000011822f00000117000,
0xa714e09bc000000000000000000000000000000000000004dc000000004da9b1358000009a8000000009a5340004ce000002664ca99000000000000000000000000000000098c000004c4000000004c29812f800000978000000009752e0004b60000025a4b2960000004ae00000256000000002554a80012980000094928a50,
0x8000000000028b00000000000000a28000000000000000000000000000000a24000000000000000051000000000000001438000000000028650a00000000508a0d4100000000140a800000000027f4fc9f53e27b4f49e400000000000000004f09dc00000000000000000009d800275000000000000000013a2730009c800000,
0xac057eaf95eabc00000000000000aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a15400000029f53ca754e000000a6d4d2995300014ba9652aa5149800000a494880052000000000000a3c000000000000028e0000000000051a000000000000000000000000000000000a3000000,
0xaf6000bd57a2f3000001792f15e0bbd7700000000000000000000000005dabb175aea5d2ba17380000000000000000001730005cab90002e35c4b84002e05be0016f00000000000000000000002dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd000b316580000000000000000001652c9590b1d632c5588b0d612c1,
0x800000000000000000018900000000000000000000000000000000000000000000000000000003116200000000000000000000000c3c0000061c0000000000000000000000c3400000000000000000000000030c0000000030b000c2984b0800000183b0660ac1181b0200000180b005febf97eafc0000017dafa5f2be17b800,
0x800000000000000000000000000000000000000000000000000000000000000000000000c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0000000000000000000000632000000000000000000000000000000000000000000000000031862ec5800000000000000000000000000000000000000000000000000000000000000000000000000c558a000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def bankw_0 : List Nat := [
0xc1521a04c004152160480041420e0440027e4f89e93c2764e89c805800490919222424808f8050004248410720c414024001b035c6b0d51a834c690d10080005e8bc1762e85c8b816e00e000a21422804f89e13a00c0008710c21442083005000290510a013c010000700dc1b0350030000f01d03806c0080000800c01001001,
0x9430800022594107e0022593f07c0022513d07a0022593b078001884492860ec004492820e80044927a0e4004482760e00030e88e50c1b80088e5041b00088e4fc1a80088e4ec1980085442c1680084e41c1480084a42c1380084a4241300083e41c1000083a4240f00083442c0e00083242c0c0008304240b80083041c0b000,
0x9430b20022d93f0b00022d13d0ae0022d93b0ac0022c93f0a80022c93d0a60022b1410a40018dc52286144004532821400045227e13c0045227a13800453276134003188a250c260008a2504258008a24f42500089e5042400089c4fc23800629134a1846001134a08450011349f8440011309e843000c4e251430820018944b,
0x88100121cb7880000c62429770fc002429750fa002429710f60018bc822ee1e8004822e61e0003149025dc3b0009025d43a8009025cc3a0009005c4398006271f8bb8710011f8b886f0011f0b786c000c3e3d1770d20023d9750ce0023d9730cc0023d9710ca0023d96f0c80022f1410b80022f13f0b60022f93b0b400191c5a,
0x9ad15400189cb23562a4003129666ac5400068b2c0d68a5000c46581ab146001a1cae35a27c0030f95c6ac4e80061d2bcd589c000c9e49177124002491751200024917311e0019148f2ee2380048f2e62340048f2de2300032091a5dc4480091a5cc4380091a5c44300063d22cbb885001228ba884000c6a4397710400243975,
0xb569866b46580064530cd58ca000d52609ad18e001904c13563180035397c6b46200069f2e8d68c0000d3a5d9ad17e0018d4bb3562f8004bb3462f40034c9726b45d0006312e4d58b90012e4d28b8000d2e5b1ad16c0018bcb63562d00034896a6b4580006292d4d58af0012d4d48ae0012d4d38ad000d1e591ad156001a34b3,
0xd4c48e3f800310a9a91c7e800a988fc7e00061f529238fb00152d228f900152d218f80014b9088f10014b9078f00014ad078ee0014a5078eb0014a5068ea00148d088e9001485088e5001485068e4001479078e2001475088e0001475078df001469068dc001461058da000cb2669ab1a2001adcc635a3380032798c6ac66000,
0xb20aba91c8b000aba90c8a800aba9048a00063f5692391300156922912000c6aaba47222002aba45220002aba3f21e0018c55548e4380055548a4340055548243000316aa691c85000aa490c84800629545239080015452290700154521906000c4ea72472060018954f48e4080054f48a4040054f4864000054e4823fc00311,
0x93c0016193b937000d22c2a7d2660018ad844f64c800314b0a9ec98800b0a9e498000b0a9dc9780068f6093e92e000c4ec127b25a002c1275258001a2d804fa4ac00311b009ec95000b009cc948006875f93e928000c9eb124723a0019356348e4700056248a46c0056248646800322abe91c8c800abe90c8c000abe8fc8b800,
0xaaf2be001ae5994fa55000327b2c9eca9000b2c9e4a8800b2c9dca80006ad64d3e94f000c8ac9a7b29a002c9a77298001aa5914fa52c00320b229eca5000b229dca48006a76393e9480016393c947000d3ac5a7d28a0018d58b4f65100058b4f250c0058b4e65080034cb129f4a00006316253d93f0016253c93e000d2ec327d,
0x8006ad71d58988000e22e2ab330c001aa5c556261400387b84accc20007056fd5997f000d3adfab12fc001c05bd5665ec0034cb7aac4bd0006ff6e959978000df2dcab32e0001a45b95625bc0037bb6caccb600068f6d95896a000d1adbab12d200189db655e5a000379b68accb30006ef6c959962000d0ed92b12c000187db2,
0x8033660029041c632014d8000a40c64019ae0010718c80335a0028fb1600a6a40041b62c014d4000832c54049a60014718a8033420020c3150066800051b624014ce800828c400499a001465880053320020ab1000a6600041261c024cb8007217355998e000d72e6ab131a001c7dca5666300035bb94ac4c500071571d59989,
0xd4e68e0dceb800894d1c1b9d6001121a203d3aa002a6b44072750004496880e4e9800a9b125a20373a40022334207a7440054b6840e4e7000a94d0c1b9cd001119a183739800218b2d01272c0052f64c014e3800856c98029c60014a991803382002133230067000052864200cde000848c84019bb0014898d8033680020f31b,
0xb4d0727a40055469a0dcf40008a0d341b9e7001139a503d3cc002a9b4a0727940044f6940e4f2000aa713da50373c600226b4907a7880044c6900f4f0800aa1131a48393c0002a8b4807277c0055189ad201b9de001541a48373ba0022634906e7700044a68c0f4ed800a9ed181c9da00112da30393b2002a7c4b68c0dcec000,
0x800ac6d681c9fb00117dad0393f4002b1c5f6b40dcfc8008b6d5c1e9f800157a2d3570727dc0055e6ae0dcfb0008b4d5c1b9f50015722c3550727cc0055c6aa0dcf90008b0d541b9f100156da90393e00022bb520727bc0055b8aed481b9ee00114da783d3da002ab45269e0e4f6000aacd3c1b9eb001149a78373d4002aa450,
0xc847021ad11800b0edf836a2100120dbf06d440002c24806fa1b50d800b0b205be06b432002c237d0d6860004806fa1ad0b800b06de836a150011fdbd06d428002c1c7f6f41ad09800b02de036a100011f5bc06d41e0023d3760e28300057f6ec1b5050008f6dd836a09001591ae8373fc0023035d06e7f4005628bcd6c1c9fc,
0xbaa142920005987221ad1f800b2ee3836a3d00124dc706d478002c948e7161b51c800b24e2c35a38001239c586b46e002c848c7121b51a800b20e2435a33001231c486b464002453860e28c40058f70c1b518000916e1836a2f00162a433830da8b00058a7061ad1500090ce0c35a29001622423810da898005887021ad12000,
0x8a14bc002de3b513e974004b876a27d2e000b76ec850a5a0012ddd90a14b2002ddcb776427d2c000b712d1d88a14ac002dc3b113e954004b476227d2a000964eb852a530016ddd70a14a400259bae142944005b7966eb84fa500016d5d60a149c00258bac142934005b5962eb04fa4c0012b9d50a5496002d9baa142924004af,
0xccc79227d3b800b98f144fa7400172de10a14e200263bc21429c0005cb98ef084fa6f00171a613bf1429b8005c677e27d36800984efc4fa6c001712603bd1429a8005c477a27d34800980ef44fa6800170ddd0a14cc0025fbba142994005c397eee84fa640016fa5d3b7142988005be76e27d30800974edc4fa600016f25c3b5,
0xf524864fd60800ea49049fac0001d491f93f57e0001e7524824f55f000011c790890d5760038f20b216ad400008e3c83484ab4001c79059095660000471e41641d5900035bd4d57000357c7d560004f7c7d5480048fc7d53800e3dd4d51800493d494d00028bd494c800077d494c000427c794a80021fc794a00000fc7949800,
0xad5001e193a9775a8003c32732eeb4c00070f0c9e4baad2001e193b9755a2003c32752eab4000070f0c9dcb9ace001e193a97359a000387864ea5c566000f0c9ccb8acb0000f3a9247286b280075248650d64000ea4904a1ac7001d491f94358c0001e75248a50562800ea490ca0ac4001d4920941586003a923f282b080003c,
0x93b212c3400246285c7920a1127641d8600048c50b8f24141e4ec83b0b000918a171e06e9050693b20ec28002ae3562958000048c50c1eaf60009089f83d5ea0011f13b07abcc007525609f0d61785dc000527ba5666bd76800f74ac4d7aec001ee9569ab5cc003dd2a9356b94007ba54e6ad72000f0c9e4bbad6001e193b977,
0xbad642001d5b200006c58f000146c74007bb6360013e178ea45cca0b180009f0bc7522e25058b8004f85e3a916f282c580027c2f1d48b893f62a0013e178ea45bc9fb140009f0bc7522de4f58980048c50b8f13d216c4400246285c789d90b62000123142e3c90d0893d212c3c00246285c781ba4341e4f484b0e000918a171e,
0xb1b6460158935b001c7804315636014842116b400087315632c6c01b59001c790810d6900038f21061c42da38000e05b8b81722e89c93a2764f1c7d9b000564cd40027f668000bdb330001bd99000f0ecc4003c865a001e232b000f0d9500077cca4003bc650001ddb27000ed993000768c94003b3648001d8323000ebd91000,
0xb4f48e9ecb893c634dc8001782dc5d9bd37e70c1b5b800021d04db7800e3cc399636e0005081c9442806a84f36d0006a84f1ac148da4001446845091f2404840f5b3000684a99542ae35cab052b630009f43697306e27db1000ea40dc9f14027559523c616c20001d54a88c0f1a1b5e001c7883a0d48c8fdae800e3c02187315,
0x800ea4d20bc27c13ee0c00006010cb1c10004f627cd68390dac64012442800f12113e62ee04007522800f09f14247ee000071e4885001e24227cc5ca124665a8f9bf80049091121246aa0df80027b0726b44fb2d62ec8ca103c276df00010e860dec0027b0726b44fb172e2dd40071e632c4991b1b61cc55b98002840e4a2140,
0x80013e5d835bb20005e5d5000b666ae57ba60009218754b7420000471e61ee74000088f65ddce0004f81c0bbb9b000d09bb0094e49d13b2780e2e680014428450223b99000c398ab12356c6591b8d0000e9a303c69a4f5c5000074d25a503c27ee2400144692c39a103d710000bc3146fae05c586b70e0000309e358d2d58b85,
0x8000e01b0354310000d81e038860000381ac06f0a40003713e1b53ec100005c0bb17290f0300007006e27c35c0b0006a8d689f2eef38001ad13e9f4a013e0daf30001ad68427d2227d2804fde480035a27c1bbc70006a8d689f072915e280035a4e920bc300027c38bc10006aa57bc00006b51fbbe0006b4a1bbd0006b41ebbc,
0xc466871c40020d20e9191fc700000158ab1b01042108c6e0000f09fa438d00011f93f8ce0004fcb7b771600009f9636d628000b74dfe23800b68de62200096cc5e1e800960c461d0004f89d93c2724e89ea1c00048c9112124047d0dc0020c414841074360005c8bb1702dc5d21a80027c5009d13c2850d00010821842883433,
0xca50004365200061f28c0000494400004ca1000e2a4f000645274003829380018d49b000e024d0006312640037c9300018a4970001c64b00013d2300034406c8f89dc860000218b3152171f800316620c6c043156331f4003190108280290941d1f00003c68cd349ec78000d098734907b1d80013e078500a123f8ea002a503c,
0x8000dadfa5780068c0d9a114195c001a7b466872b40037b954002594a800152e538006252980020b]

def bankw : List Nat := bankw_0

noncomputable def bank : List (List Nat) := decodeF (unpack 11 bankw)

def pick (b : Nat) (ys : List (List Nat)) : List (List Nat) :=
  match ys with
  | [] => []
  | y :: zs => Bool.rec (pick (Nat.shiftRight b 1) zs) (y :: pick (Nat.shiftRight b 1) zs) (Nat.beq (Nat.land b 1) 1)

noncomputable def c_B1 : List (List Nat) := pick 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff bank

noncomputable def c_B2 : List (List Nat) := pick 0x7ffffffffffff80082000000000000000000000000000000000000000301915f0060080087100001000000000404427e8101014400080000010010001b8058080a744000000 bank

def c_S0_0 : List Nat := [
0xb1b000ef99428a636001de327512c6c003bb64ca218d80076cc9543b1b000ed192286636001d9b23508c6c003b0644a058d80075ec853fb1b000eb59027d636001d5b1f542c68002b563ca818d000362c754fb1a00028d8e2906340031431b4f49e4caa7b52273d3e2a252a8293eaa35349255229e4fca014128350a003ddb1a,
0x9732d8abd56aab544a8d96b2e63ac7d8e323644c6800787556cbc038985f692801a5c4a2b856f9782ccabd56aab544a8d96b1d63ec7192321634003c3aa965c9284b80300e98126ae05bcb74be16255eab555aa2546c7d8e31d64ac818d000f0ea9d96a8f636001e432c51cc6c003c6656a358d800788ca94631b000f0d94a8b,
0xd7f2f2cd96e00a00caa153b30666cc8000702dc5c0b91744e49d13b278e3ecd405aeb5d4ba5742e75ccbb98f31a6600015933453acc00027f666a71980002f6cc94db300001bd98807134bf57e2fb49400d32a543005b405b2f65ccb5562ab55cab5512b055ea8d8eb1f638c999131e001e1d98007132bf17da4a0069652a2e2,
0xa0640a00922332662001bb8706f2dedbfb877296759d804036bbd781ab00064d5c8d7524a4c0071e61ec5c0220a41883d9d004028bbccf000326ae15a8d6524a4c0071e61ec4c0220a41ace4cd010000010c9ab7568ac86aa925260038f30f62201105b380103d0798f21e20010953466e0296e2db24448c92125666cc000070,
0x9945740019e1930cea49498d80006bf8f2118f65dd9e80245a8644207637269012018008bbd782f160c2c52b0c44ccbb06c8da1b6370708e2662c999a31a644000d790e4225dc04b3c00809177af05e26e4001931b00219d3396707259b8951081e03786c0ce0199b294526a499a92524848c910660ca19031a4245a87508a0d,
0x8ab4a4295273065d8a4949b37528cc599334634c8190b2364ccb19132464e000d7b77e3c845a180246681443866662001bb8707105d5a10024488143d865662001bb8707005cda080243281439064662001bb8706f85c5a000243281438863662001bb8706f85bd9f80a5b8b6d99b300001c1392744ec9e0bcb3e0080380680c,
0x808572ae15ba94001c790810d68ead80419656aad007294001c790830e216d18001c832c0bc06a92392cdd4a000e3cc399610968a000e419605c031491c966ea500071e61ccb083b440080c01782e390000de09511290d1980240aae99eb3c1d6019a10c84d4d045da5e680cfc58a5667c55cab1552a8cec6a2781889985b25a,
0x815018a499ba94662001bb8706f2dedbe3827285df8f21020ed300120548619c4a99239003017331000ddc383942ef4d483803696ce4ca06f0ce845028024321d9a48dd1aca49988006ee1c1bdb7c2efc7a0941901082906b4a000684d100000d0640451d628d240120d4541b04119a36c0400fb310001c1bcb822ee41c04b48,
0xb0016001d7fafe5fabf17da5663ac88001ae54caa1552ac55d6e452b5169a36000212a2ed400200f01c0340010621d04da780401c034ca34d0ce81401347486d0c6a09f4f09297629312a7259ba9454ecc59631f634cd0001062ee1c0029af69c0206b8d61aa00109210a2ed340120548619c4a994392001a58d7010d2958b48,
0xaae6f6de5bfb8f728d540201005a06c0a19738a69ccd86d1221e43821047a8850a802486254e4a9366ea5198800e3cde5bdb7f71ee50bb86a00ad519f1572ac554aa006676d09a0b4067ed4999000686df1bbb796f6dfdc0387710e3dca1766a60183588f0ee1b83521047a8850aa0c664001a1b776f2dedbfb8f2ec1c5a916e,
0xa482c2a9d9a31d652c8d90b20638cb18f8006ee5dc38b570080c4181c8000d15a21c9524a4d9ba94001c780430e658d58040e51c66ccd68810fa37c6f22c44c680bf97b0ea5f4bca1b6002fc5d17000ed457fafe5fabf17db064c4978018004eed50c81592b456cae248524a5153b02668c7592b24638cb18f800b665dc3886a,
0x80468cd1dac8db028670cda935280038f00861cc558db2300ac49ad00403e05cda9a35743a06fa93001c7804315636014842116b20100f81d03005cd91ac33e00087315632c6c01b582d4d54b49642c65d8c5175312c00660b415228c03aff5fcbf57e2fb60c9c52d25249c00d3b99048a255ab15d0d0815063022b2568ad95c,
0x8054007f82ea98001d481b93e2804eab2a478c2d8003899600bfd7f2fc5f69298eb1f000a99542ae35cab1580a56be2480323f5f2be17baf6664001aea744e49d93c3912ec1c5af00139c7300003aa951181e3436ba01583ac5582af95e2985440038f10741a9191fb5c0124849011f23c4740024865b5a1ad8ed01070d58828,
0x9ad0db2bdb21305f41d9af21c2de950c6a7325c4bd9a32a6440004fb5db0a9d1390716c601c4e8995febf97e2fb494c758f800684a99542ae35cab052b62592024898050a47848b05508810c831053ea7d0f89f03b6770a714a2648e11a21a310614b7a6c4d09514c2995541cc4308c668ca193b220009f43697306e27db0ac9,
0xa4c006bb18eb26646c859031c634cd0001aa13c6b0523680069bd3a0cd19ec7194b2a000d6dae89e35ad9c0284c09210cf59e83be2f85c8af00ebb05e0b74ac2b45625f4b694d8eb1a668c8992b24000512a8554aac5081c94035427db303500a7417a2f35e4000a23422848f92024207ad95049272c22752333463e0013e89f,
0xa026d2c8d90b1c658000a1039288500d509e6d800d2627414833cff9d20b80dd8e3206540001c89e35a4edb5aed67c560ab9562aa5519d8b618827c528ab1a8c19758071342644c0974f09992d25249c929b431a63acb193323642c818f800ea4d84d509e358da8028600be178001422885023236900e304590a61429912c250,
0xb156e4014263143d65148814352cb6d980002840e4a214069e91d3d971278c69b88060f41d039a2242c5bd2a17a4b8cc99a3246440004f9782dc5d835b7000c20c3b86e45c87d09b320005e0b71766f4df9c306d6ded3c0600021d04db719669ed59a2293001c798732c6da0142303c3c67605a8aa4b094001a786d634db5296,
0xa44484919ba90f0127ad5d84c00ac58851080901187f1da0784e8f21e33b27605a8aa4ae93cbb96b44084c012225ee1e8372db530a65512a82f49705f25f26a4e591b21668cc592b246600013d83935a27d8b9716e800d2c278166345b531c646cb0007526c2cb58b9ac13cdcc0035a6b0a48cb36e5260038f319624c8d8db0e,
0xb78008ac5590086ecd19a39946a0a51b72935500013d89f6bb61d9186c010015062106ee009193632924c4de9a204a058020283863b4751854d04d09ab4768c651a82946dca4d54331668c9c0027b13ed76c3b230d80150820f6ec021842b1000728d330b05c06585004012c4587b0c524a4d4a2995440038f32d62e5089da3e,
0x89f65ac5d919420784edbd8040620c01782e00043a1837a032010d4ab31c0ddda33476f0650002926dca4da82945505bd2a17a4b8635399392965359a32a648c880027b13ed758bb236361b0010086f21f9af2270046b90b81e260011ac81a0326a55d0e2526aa09a13526e4e5988004f6df5c0b5d722c5d3b31b0d802002a11,
0xb2d47cdf8049042060012424448491aa837d000720e48956040183da4544ebe57b2db524cdd4a37a526aa0bd25c3209dd99334658c91980004f627cb82724f01c5be0040540681101f37e698d93794405dd2b8b53c84408537522e43cfb1eb576154262a217c97c6526b19c9c8e537a526aa09cb34646ca9943250009ec1c9ad,
0x9784f827dc1000390725bd29366ea514880000c02196381038010d8b1161ec3000005392af5bf0096fe428241e43c62d52b9774404e54929366ea514c299544aa191b340009ec4f9ad0721b58c8024885001e24227cc5dc0005576af14c000ea45001e13e2848fdbfabd00a025baa98532a880071e4885001e24227cc5ca1246,
0x8995fcbf17da784d49892f2564a4939250034b25d0b91716dca4dc0a92662cc98eb2c64ec9592322642c818fb1c6460038f17813c6b038008b76e15c0b041a201c4cafe5f8bed3c24a006964ba1722e2bacbab1d658c7d8e3236340000309e358d2d58b8467cc0d6d2d95b0b5d9800007a5e5c1aed2dc2bd2a253644003a9348,
0x995650c959200061cc55891ab13ee28009e63b01241e000074d181e34d27ae24009e33b611821800074d25a503c27ee200283606a0d0210413a078400144692c39a103d70e0184587a0ea1d039a36444859990002f0c51beb817161adc32050ce008c9243000255a734c00cd09a0b4067ed0c640bb1623004f8a5156350038d1,
0xa7d8b561c1cd9748ec55891ab3585e03838e46e538c41f64da46064b346500013ec5a07291cd58a10d6c89c68081d838c6f8de3806b4d0000716dc94a1ca6dade949a9132a289260cb4de00dc524a136ca58fb1c640001873156246ad8cb237180206c8f01ce398cc1c63680010931064cc6802b8b6e43245e8b84d697d2da91,
0xaf95eebd9c713426a4e1b9a036b6a65c536d544a44cab32000c393ec5a4ec9e2c3839b2e91d8ab123566b0bc38f566010040ec0500600b8df1bc700df99f340001ad0bd4c25f91407f00c1f43d2222f49745c38c71a23c3ba3a43c0091017770aa50e536d6f4a4d489953169c001b8a49426d92b34664c9198b2963ec700030e,
0xa573ec2d4650075d8cf8bf0bc2f42dd2b0ad158d8d35a604be9712da536d8e414c2a25226549712f2684d49db31668c8d8eb1a644ca192b24000c393e942281169a15856960e5adb5d48ec55893914161a59f38f2c292001b677149284d93426a5499a31f6380018727d8b4d093b278b0e0e5adb5d48ec55891ab7200197c2fa,
0x93315e94c9e14017296ca094517c97d98b34642c95923226540018989f35a9f5a3b936e01c03fa124505ac0124f4402a8969773b295c008b527676dc40432fc9819f36319c9c89792e2662bd2993c2802e52d94128a2f92fb34662c8591b25648c8995000074c4ea789f35a0f13e93f724dc83e8816e01fd14222004880bb918,
0xb9700699d238c613c7cce805406ac158e32763e000d683d282e58028340660c8e809e48e00d3b0d2408da54c2ad60ac7d8e32c0006b41e942280e540284c0887a4ed801712765c9b9252ea6057a5317296c5f25f64ac9191000ea4c4ea789f35a0f0a127d728dc03807f4248a0012142d693c5512d2fc9819f36319c9c89792e,
0xb505280000471e61ee7000194324d41b7294526a4833aa70000223d9777360296b2d55a8b4d693336600013e0702eee68030695f2be17baf660482d99000684dd804a724e89d93c0717320141a033064000a214228111dcc00032864c1b1d013c91c01a761a481031381602e55cb305524db949b50528c7d8e32c0006b78f03d,
0x9901782dc568ac4ee9d92fa5b4a6e0d4ba98532aa59f2d75b4b656c2ec494c759a32c64ac919131a63ecc0001796866b25709f73e9d868003394d7dbd39c2bca4c4dae55c6aac0389f48e2684c89812e5819631c634c758fb34000dd9581ac5512bdcf0034ce91c6330013cc7193b1f000d0d5835435ae7400194324a49b7293,
0x869418cf96bada5b2b618d31d668cc0001798f6e90c2a354d022801b9d60057cb020c67cb5d6d2d95b091dd1069668c9d8e31f660000bcc7b35ae8db409c73e279253a163e000bcb4395ce881b39806ad75d038352ea614caa90005e5a1b0e7420247c8f81ee3d87a800490c3aa5ba07300d81a9cb00280dad8961a027122807,
0xadb49058505ba467cb5d6d2d95b0e998eb34654c9592322638c7d980002f32b9d38050c41843005f0bc80400a0312c914c835b4eedb40189c494e9555b8352ea614caa949058505ba467cb5d6d2d95b0cd19631c63ecc000179356e998239c00626d23248556c718f800b666ae57ba55c801dcf3a313e2684c89812ee88af960,
0xb572c8628b51602ec58cc49692be5d4660b415228d8009d00ec184b898132269272524b49c59a31d652c8d90b200006aa578a50e2ea9d42da5b2b616bb300005e5d4b0600601d2309d1342644c09774ee99241614161a9d233e668c7d8eb1c0009d13b2782f29c9d40ce6bc01cc68bc16e2b4562734e497d2da53006281252fa,
0x97b2e0590c516a2ec63cc21812fa5e4b71633125a4ba8d319831c610bf1742d0580a9146c004ea4e4a49592d25e4c4999352714f0cc59a32c652c9d93325648c8d91321640002578a50e0ddcd6bad0080740c0173606903f07644886549aa7000df1c017701241836bac4862540136d40a1a153b310001c1bbb942ef1e9d5b52,
0x802758d1da434370aa4d9a8062ae558aa954684d04bbb4067ecec640bb16c2c4620c014a2ac6a00775a25c4c099134939292564b4979312664d49e1d500348ecc5d4b32668c758fb1c658c9d93325648c8d91321640000d54af13cdddd700405a0500d9c733c6ac4806f0f08e508a1d004eb1a439b756a4d53b53322618c117f,
0xb120d6a5d4c2ad640cd1d480013e6b5a186d4f85bdd9093480dc0c7275752cd19580013e5d835bb100a0d81a8340660c9aeba00d081c011276c8e5dcd2a72c29184ea97530a6556b31668c7c004af13e6b43817776057d8009d00e27cb03ae00625c4c09913491d8eb34638c7c001aa95e279d780402806ccf1ab0de1e108a1d,
0x9b10420780034d69e510a114007291c0493e216ed4052d159c0183b93643e8803721325685199b30752cc8000702ec1b53e16e4f4de9bf3b46de60cbb96b4c695d278c316a2a8f79e43b2448851023706a8ce82303204dd4b3464cc8d9080013e6b4bb06d2dc0e52380920eecce90a400292ce58372cae61ca80541cc658ab13,
0xa5b17c97c632671949ad4c2ad526a99d9802762cc59432764ac900009f35a1c0bb27c2dc0f0a114007291d3d00927cedd2796b154ed1c497700a95c260b53d67908810a36e6a81001a17296c5f25f52ea6156802762c859a323662c959200013e6b4381764f85b81e1422800e523a7a0124f884bb600a130249eb3d0440869b7,
0xac4586b096083552ea6599ba9660cc8007526861c0bb27c2dc0f0a0bb900c23c3ba3b43e62cbba6e4ae3345a9f9710c502d3b7738a9893009002e807c0f71ec3d4e5b5d7302bd29a97530a6556bb2004ec5d4b32668ca591b316440004f9ad6861c0bb27cafc0f0a11407700142a8523ec7c88c1153886f815827008ed9da8b9,
0xb1f64ec90001aa95eefddd2096c8009d8bb02c29184ebbb662cd18f80095e27cd687077cdfd60abe55aeedde00035a8fdde809592b2163ac658aa6556bbb0006b4a1bbc54ae55cbb960006b41ebbb012b25642c758cb15dc3b9532ab5d9002762cc40009f35ad0c381764f95f81e3ba014c6168ad059eb380080601272d8bb16,
0xa437860155eac257eeedde29855a000d693a482f08b2a0f4964a852334640000d689f4fa1b5a2bc16f8be96aad200c21c3d8720e28d513a1c2de950bd25c30a9a1983a9664cd193b246440004f871780c09cd80610e1ec390714168d513a1c77c01d7616130a5e8b7a5648c9a12e2544a6ebc4d09913025dd4b3263ac699a322,
0x805098128298523d2798f83bc530ab45ca5b17c97c6326764ec959200035a27c1bbc600a10c250493be7a08390d012f11e1bc206e749de3bd530a65568af4a62e52d8c64cec9d923220006a8d689f630d118a03978ad996210f218419ddbbc530ab4001aa35a27c1ca45788148029f2580b0c8a3bb778a615680035ad541c93a,
0xb88580afc2d057086ef1dea9919c9c8e680178ca5d56bbb2662bd29b22654000d6b4213e9113e94027ef20813947227e5c405a0ae014250493d03e886809786f081bbc53a4f040107e444ef1dea985322e52d97a4b8319338ce4e47344f3bf788005e329755aeec99b9a7802bd29b31644ca993b34648000d51ad13e5de423c7,
0x92d154e24028373a4f05de29817296c00bc652eab5ddb34642c90001ad13e9f4a013e0daf2ccb8fd02074c023c168c0087702b0528d8e11c111a001b93583109b000bc652eab5dda9232cdb949aa7792e69e0331668ca0001ad13e5dd8ca4761cc6d8abca204e5156bbb778000d689f4fa91d89bc9204e51c88fa20e024fc9df,
0x8be4be7344f3bf788005e329755aeed92b220006a8d689f2eef34fb1170aa024028fe712e51c9bca6b4e70001ca6b0250468814828d914386004f2de43bc77aa614c96f4a82e52d97a4b85f9300ca4d6621361904ee005e329755aeedcd3c0524de949aa7752cc59a32c650c95923220006b5a109f4885dd8c9407985ad0a24f,
0x5e50fa22041c049eb3beb0d6104f088f303ebc777aa6457a53]

def c_S0 : List Nat := c_S0_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  autoCheckFirst_sound F c_K 11 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := [
0xaca0dcef1dea985322e52d8ca4d6f0000bc652eab5dd94f2a08f0c5a6e19ac859a333660ca5943240006b44fa440da5013e35b27c5c5e8006626c504708f752cc8007522ec9f24913f79e0198b31511c51c41a3b45e8b8c59834dc98c668c33f27b82d851002f194baad776009d8bc0752cc99a32964ccc4001ad13e5d8a0bce,
0x80600441de98a43a492c1b96500a8398906b778a6000bc652eab5ddb20668ea4001ad13e1b4a027c27c5bde90a43a492c1b96500a8398906b00cf41e788f11c8ecc5a6e19aef14c00178ca5d56bbb004ec5e03ce640cd1d4b32652cc4001ad13e910bb27c6b6f440491b22e7ecfb0590aa3f8029d97122a9279512d602909acb,
0x929286aa09f1300148ad12a1a5a2b41678800f81d0b7a542f4970bf260780005e329755aeec94333660cd192b24644000d689f4881b4a027c27c90ac01757acd1c023597a83647081b3306a0d38007a6d6149a92000c558cf1e636c418b0087aa390041af5660754a000633c780400541c82884bd4000694cb8150200018ab10,
0xbbb666cc19a320650c9d9100035a27c36a7cac44ecb9bdc68eae80071e010435ed80034e67c0d817000c540300862c42ded0081e03bce30002386e9862b35640954929400050ab113be3cc84041097b26fde9828000c418ab2300c41dec0040240440b0153326940031062a43804bd700804808816332695eabd3700d6149a92,
0x9854d0464fd3d20b47e5e880178ca5d56bbb79c009d8bc0666c859a330752cc99033164ec959200035a27ea52442ec9f09dbde0006e8d38260360018b32100c02085bdd7b6011ed3d97b0dedc0bd7526a48a61492604a55400a25e8e11a21a59ab30460860e6ef0b7a5430a9a0c426c7804a107965496290e9037002f194baad,
0x804562ad1592937b60038f008416f84040ea1c838cdd9ad0008498cb2141400df00081b63c07099c38c6a000326424c490531600af7c001b232e07c080047baf6dec9966e23e804b6e1fca4d491d92924a5ba2a81540292794827a5ad1a225426b2c4287a0dc019ee3d625083cb2a4b1487481c037778ef54c2992f49705f25f,
0x965496290e98fd25865cce0101b6010043d40583c0779c538c001f03e12561b90a2137b65ace537a49e45486b6d528a4d490aa3e47a08e0fa54ce2429049012015e13de7a44642d1fa3f2f45de3bd530a64b7a5417296c63267002f194baad776009d8bc079cccd983a9664cd190321662c9d923220006b44fd4a4885d93e3e2,
0x86b41c59526a0b41058524334650c7d90321646c99d4b290006b45086d06e91083be52fc8ad3094417ce69b786b41c595269774b260d3296b4a282d04161490cd192b1f752c8593323640000d68a10db219a73e4796f21f13ce004ec5e6bc439a005e33c013cefddda9755acc4001aa35a27df192f0148696687300cf589420f,
0xa590dc84cb5a510d6838b2a4d416820b0a487cacd18fb20642c8d933a90006b45086d2800dc9f244634f98c42384da538651f522e025e104c2207a4f53e411a204df9b205007ddea9955ae68003df7c21e4382941228ecc5a70394db43436f6f4a4d4933528c8bc41a2e3069949b22025083c95a140ee87cbba590dc84cb5a51,
0xb26752ca4001ad1421b4a003727c425f417a44a9749f8b9734dbc35a0e2ca934bba59306994b5a51416820b0a48668c918fba9642c9991b200006b45086d908d31f380861ac395980462002402bc2098440f49ea7c8205de3bd530a6556a947b6f84e536d0d0dbdbd29366a5191788345c60d329364404a10792b4281dd0f977,
0x80035a2843694006e4f9f53460083a00f9b3364f6ce536d6f4a4c0071e61c00c8431b7d2c30868053cee25f387d358075ddbbc52ea61568aa4a0001efbe10f21c14a09147662d381ca6da1a1b7b7a526a499a94645e20d171834ca4d91012841e4ad0a07743e5dd2c86e4265ad2886b41c59526a0b4105852433463ec8190b23,
0xa132d694435a0e2ca93505a082c292001be3494efd9a327644c7d8e320642c8d933a9652000d51ad0da501f59ea21ef91f30817d2fa0003df7c21e4382941228ecc5a70394db43436f6f4a4d4933528c8bc41a2e3069949b22025083c95a140ee87cbba590dc84cb5a510d6838b2a4d416820b0a48668c7d90321646c99d4b29,
0xa653169c001be3494efdd4b34652c7d8e326646c85900003546b436bec04a010dd3da1101d51a21a30a5bdf2a694aa468a50c62642bcfc1f071016829bea002db1ddbbc52ea61568b54b033537b9a7b6001efbe10f21c14a09147662d381ca6da1a1b7b7a526a499a94645e20d171834ca4d91012841e4ad0a07743e5dd2c86e,
0x91215e024f69db588b0d61051088eeddea9955a30d321834cacc59a32264c000d68a10d85dc1b9417da075f49ac1021f5f23e73d2798009ee0a213c253eb000f7df09ca6f4db54a2935242443c8700d0cd5b79461061dc9b12b0dc4a035a0b4768bd1721f44085109a0f41c821dda9755a5852416549a5ad289774b230d32183,
0xb1c0006a8d68397e4e6d05b995a4b4d6a2d5660001a13762ee1c5f896f42e954990af710015c4bef0987a5f739a004eedde297530ab45525016a961f6b34644cc591b210006b45086c2ee0dc383f02f488d2e93f172cd19200035a28435a7d698fbcbf2294c25105f33464a000d68a10d69f5a73ee26485dcd0024605bc42255,
0x8aa4a02d52c325648c899a323642000d68a106e500359757ec018330650c818dd4b320005da3dbf500c198328640c682c013f32de954579e63b6fb4250442c2921d4b32662cd19131f0006b45086c06e505fa0060e8c5d8b31542cfbd56ba9664000d68a12825d9a637d0d6fcc2d9f96d8ef14c2ad19a9bc01be3494efd94b1f,
0xa613105f91b2281161fdddbbc52ea61568aa4a0ea594325668c84001ad1420dca006b2defe0028550a47d0f838819431857a6d4d2954c41852de8d918a1611821839bbb778a5d4c2ad16a96194327644cd19180035a2841b9400d65cdfb84c00a7a5c4b8817c2e457a614ba954bf17a2de8a1112161001f03a3bb778a5d4c2ad,
0x90b3e27c0f3b8918c2e534a5d30a5e918a22424b2d650850f41c8370067f0fddfb002416fd5ddbbc77aa5d4c29955a585240a44982a92816b4a2fd199b34650c9593b24660ea599331642c818f80035a284360372ecfe8ee10715e4c52aa182dec899a00035a2841b86b90291d3db7c7f2fbd8938900a15c261f43d23285f26d,
0xae3634ff0002a77fcaadfe000e3eff4038bc16e2b45625f4b694db43fb5d8929dfb1d64ac919131a668c7c001aa7f8fc1f8bfa002fc9f616149000df1a9777627956a4a77ecd18fb1c0006a8d6bfb738dc9eb93042efe4a6143258028a594246e8a4c417e4da984653ee17c3f4fa1e93a2a4c2a84c06e435530050124502990c,
0x9fc3ea7d0f89f026454ca714a7348f91ba3242eec4b7a5430a9a0c426c31a9ce02409668ca9943276440003803713e1ae0529980800124c0953101000145810a5e0200007701dbd4020010c20336e80400209c05544ff400753808a51fe80042700d49bfd00043e012927fa00003c015cac69fe00055b0017231a7f800154bff,
0x8b84b62b9298c94d65f9304047fb025fe320668ea59940864ac85943226490199600006e27c36a7d6930381e1d700a40964c088080001bb1368c4e81e13e28091e06ac901201485b893cf01204c0880e0001bb4647c4e81e2424884f8a034d8180184007f752cc8001702ec5ca43c0b6c00242210622c1548a1130a676cee1fd,
0xa603109b10a06e0e084cb5a4f150dc9ce1ca1a09d85ea5f17096c572531929ae023fd812ff190334752cc994322648c960332c6420001b89f0da9f607ac66fc02606bd514492cb2a0e0d60183e22527f0302204320c414ed9dc70e5e92e1cc7404b50a10e3d4130f494445702db08700dc84cb5a4f150dc9ce1ca1a09d85ea5f,
0x93e274d260900557ab1a044040005009f13a078906088096c01308710b3fa7f0f49ea3ce1102190620a630be9793b677176b8281e00a052734c097204c04752cc595325648000381ac06e27e082c66fc02606bd522e15c511f53e892ca71654708384586b00c1d10d1323d813c87c0e098438f49ea2888ae0592d6c25bd2a17e,
0xc142f2e24c39e52d0014fa9e23ac731639172103fc7baeb7f8c919432263ec7190c078110118d00006e27958b4a2804f89d5b848705401b624a059c5431c800ffdff3217f80004f1ae6856d989c14012b16088053c0108eeb7d825026024080000dd2314027c4e922242826dfd62809822784831053b6772024090000dd23140,
0x84c0760dc192eb802ff601c057f8c9594b23640c7d8e3216340001b89e5629189dc177aa6585e8b815c2cc5109c4c29752aa5849891c01a5214f050be9792d07a8f39d639843c861001f104e0a96e824badfec057f8c9592322646c818fb1c642c680003713cac5a52462804f89d4167182e0648ae13897536a5548e00d290a7,
0xc4a8370660c4170000dc4f2b169491a0d2c401279561ac258211e0b4098080004f2b16949181b93a27d065381890067e12911a14e0260a1082d0788ea9cb57eaf82d04607a0d175b29638c85fe409808c680003713cac5a524627f060003e97bec31f083a32c2f4658b314427130a6f4b0931238034a429e0a17d2d07a4ea9cb,
0xb1f0002960f1023af0720d80006e27958a472804f89d34683af80628b84d2974c21793e0e242936500a0fc003df2103edf09091f8658658b314457c4e26f4b0931242470063f92910114f06e01bfc64ec9203c08802ff602b29646c818fb1c6420001b89e56291ca013e274d198941c592014ed03c809020002472804f89d346,
0xc02802ff19432764501d8e41e6430158fb29806c8dfeb200000dc4f2b1694502108081daacc741c07d26cc648bd4da984c397d3e87a42a84c000f7df08b34b02a1280cb4de6584e247806ff5fe32864b00602b1f652c859180006e2855893b8410741e83b2d294401b216390780003713cac52394089707caf3a5136bfd253fc,
0x8bd1702b930a5d4aa5f4bc96e3d2798ed84f09411210b84000f7df08b34b02a1280cb4de6584e247007009fe325648c8a00c0563ec720f329806c8591bfd0006b01b89e56308812804374f69ec0c918a2b936a694aa61cc216e3e87c1c40570a7074ed41f144931ed8007bef8459a5815094065a6f32c271239694a306a10003,
0x94184902c3708d1188ad09a38004538c42233ea9b4bf17a23032530a5d7b02f45c0047d26b5598e301037c6f1a07b42892616b4a2f6c003df7c22cd2c0a84a032d3799627e798251443d213c04ac43a00d4e63a013891d61ac1584cc59a3287f8c9592401804ff601c09808c7e02b29642c8d900000e00dc50a7d282c5611b58,
0xba9662cd1913fc7fb0158fb26646c85900000e00dc50a7d6290980430a616c240200961ec31bfc1308a10c8390620a784ed9dc806ff6014098080001b90c4145018a34984a0183a8830d61dc3721a45c8390fa1300485cb7a5515d08c991db0885952696b4a25dd2c9834caea599331668c89fe326646c85900000e00dc50a7d,
0xa4d48e00e0831c83cc7d90321646c9994c05803011d4c037faff19232764acd1988000e06b01bc2800a1302984b0927a4f81e62885289fa2b468894408880fadbc35a0e810ea4000376f0de9bf3864fa5018c320634e05c4b830db09db78750d68690700242e4ca1296f4aa2b8b2a4d2d6944bba59306995edbe132c27123c24,
0xbfd00028435971854011ec3da1922b936a553105bd1b2161181cc5124c166961ed99613891e014017f8ca1913347fb0158fb236400005086b2105ce14c0b11021842a2846200a1397e30a5e930a694ba2f4628b87d26ecd6ab31d238c040df1bc682134245db088003df7c2658659832ee2ccb58a82ca27137a654b296128a50,
0xa6f32c27123ba9668ca1913fc64900dfec0180ac7d94b216460005086b6370b062a6937461412a31852218003df7c22cd2c0a84a032d3799613891dfe32766900602b1f65300d90b237fa0005086b2e70adf00c51709a52e9852f48c5110850f4001efbe1166960542501969bccb09c48f00dfe327648cd200c0563eca590b23,
0x96e2e90d002c080004f8a013a27850a198048040008410c21441a1900383cc700009e1410c4013310001c03606a8600060380006c0f01c42f001004000080040121740b1028a0bf26117b0b215c2a7f8c959a0001421ae16b863105bd36a552f43245725d3806805c0ed1bc6b0042b303a3a1f49b3000f7df08b34b02a1280cb,
0xbfc00133596441196ff0004c664f10064bfc00130d9143f17aff0004bb6350f85c3fc0012e58c43d166ff0004b662f0f0573fc0012d58a43b150ff0004b26270e8513fc0012c188c39138ff00030f95d0e0053330009f13b2784e49d13d437013024002464889092023e86c022018004188290820e86a019993a90005c8bb170,
0xc51498c80000a196314125b2000027e58db589e9218f8001436ce2724763e00050caf89a72a0300065a0262619680a001870098966219a00071571e25183668002e13878925f99a0007056fe2417a668001c05bd88e5dd9a000b74dfe2316f668001be5b988a5ad9a000b6cdee22165668002da3798865859a000b64dde210d0,
0xc604cac98000a1b8717d30b25000286df4ba8bc98192800b7c27e2ea5f64a0025d09f8b897192000b7827e2da5b6480025c09f8b4965918001436ee2ca5864600050cb78b095d9180013f2deddc574a8c88005b813f15929b220012d04fc554a2c84000a1b6f1512832100028659c5349ec840009f9676de2924d64000050db5,
0xc6e6b2ff40000562ac6c041084231b5ac40200000d8db156331b1624040005041e2458d6b0e02000486506352c2808001209418d2b060200047e506342c08080001e13f48719d5f4040008fc9fc667b6ff40000821b19559bfd00002084a0d8c89d99600099827e31a6f65200050cc78c49b194000b8c27e30a6b6500026109f,
0xc08000500a14478f0e2603800078d19a693d8eee22038006940f1a493f8ece1e04000684c39a483d8eadfe0200027c0f0a014247f1d1bec0900090922246aa11cdb7ba9000de9c337e0da5d8b74726cb020002424808f9a114207b1c5aec070015281e4466871c1ae3fd00083483a4647f1bdad3fd0000218db2361cc498a805,
0xc828370d8289112103f87d8373dc7bcf21d83b274ce942f8ed1d40030e68cd29a13446a40d9a4c817d2ff40030e006c6c844807c2ff4000084171fdefc03000c998931600a82a3f3da8020000431662a42e3ebd57fa0018b3106360218ab198f8f51fe8006320210500521283a3dba08120018754b8f4e71fe80061e0223cb98,
0x83690f0bcf1af408d20a429081f64247e4848731421e4589030e226800142d19a5342688d481b14090d0bce92f206e001a203647c4ee42c785ea74217c83000d29a135206cd20a02469091cc889083bc7bcf2000694d49a424607320e17c713b00fc840fe1f706c849011f90e62843a8a70f22c000142d19a10362804f89d247,
0xc3a88710a1c42d8c517e2cc588a914e28c4e89a00050c8a0d71c907430416fd616c4289d10e28c448a911a2cc498be0005097691321e140bf28851c951272764b515a2f41e825102147350c1058817370b62144e8871462245488d16624c5f8970e226c488bd0f8000a16345de4442f3dc7402883590c001a334a684d1050b52,
0xc8c000c524b3c091600038c958c722c004cc92918645800b8d24e3048b00130a4945d916002df4918b922c004ba92116e45800b7923e2d48b0012e247456916002dc48d8ab22c004b49190c64500013d22e131a090e378a392a86a49c9d92d45e83d04a204291907439a861200d9a0b910e6e44c2e8fd1fe25c4089311a1e444,
0xca50012ca53c7a944002a5ca68dd25a4d49c945282508006252963fca000082e5246594000086ca38f32800030f9450ba5049f00001250c4c93c00004ca08d925a4d49800000e4fc419280019649e89524c0038a93b0fe4900064527224491000e0a4dc3e9200018d49a88f23c003809330f64700063126222c8d000df24bc3b,
0xcad9585120793b25b0dca114145702c3b93643e880370704264ac9621494b22e4dca90001b5bf4ae2050d8ecc6b85e742354698d00d65280068c0d9a114195a76a3803e06b2ae5300069ed19a1cac8660ec2804e09a768f647095526a5300068cd3da19409571e01b4a200050223caa8892a00037b95314a45ca70016de5443a,
0x27ac8784c86d0ce3a10808c1001e1021fc790f19d83b30bce84aa]

def c_S1 : List Nat := c_S1_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  autoCheckSeg_sound c_B1 11 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := [
0x86d6852c4834363bf19c21c3390b1bc2003c2043f8ec1d985f0a054c328fb0d636c7b1c26a09513286e4bc9612841f10e27c398f90f22bc4695c4b895a144352be52c9594f25e54c8b93125a4d4a0943292518000da5001e3469610d03a0730dc1c10986b41d10e27c398f90f22bc4695d22e4c49693528252ca90001b640caf,
0xc9894b2a40006d9670cc2c05607a0ecfb9da9605391c08c8168aca24ac9624b43806e4270dc9792c25083e21c4f8731f21e45788d2b89721a95e4ad0a49c95325e45c9892d26a504a593b26c0006d2812ca584ad8ea4c896c0f86e4bc9612841f10e27c398f90f22bc4695c4b90d4af2568525148b95325e4c49693528252800,
0xcbe27f2f25c0006992f5cd49596c0013e4bc0e12965b0008fd2ed1bc9d968002c94ba45326e5a000b152e511c99968002c44b842f25e5a000b092ddd8c8b968000bb4b681525645cb40000de5ac3092b2cc0006a9687523803906b2ca5892a86e4bc9721a95e4a107c4389f0e63e43c8af11a5712c256852534979172824d496,
0xccd08129664800287330814a599000123ccb1fd3200024199476260cc600112e649d99833180054f9911de5ecc19880009ecc785f2d66200007131a56cc196b30c0014198b1d661ca29840001ecc49593065f00068730c994b7978001a44c225b3025e00068f305094a99692ec0058398053a5e4ba000d5a5f9449792e40034e,
0x120d346690009a70da65ccf995340002449a477e634c299c002a84d18cf31266800487342334cd0008fe6784399a00226cce86c45c879f63d61542647486732a65cc697f2fa62cc499931c0013e]

def c_S2 : List Nat := c_S2_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → False :=
  autoCheckLast_sound c_B2 11 c_S2 (by decide +kernel)

theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg2 a (seg1 a (seg0 a ha))

end PEqualNP.Outside.V_meta_75396__k8.Face41

namespace PEqualNP.Outside.V_meta_75396__k8.Pivotal
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

lemma wire_agree {M : Model} {p j k r q : ℕ}
    (he : ∀ i < 5, i ≠ p → r.testBit i = q.testBit i)
    (h : ∀ i < j, M.w i r = M.w i q) (hk : k ≠ p) :
    M.sv 5 j k r = M.sv 5 j k q := by
  unfold Model.sv
  split
  · exact he _ (by assumption) hk
  · split
    · exact h _ (by omega)
    · rfl

lemma gate_agree {M : Model} {g : ℕ → Bool} (h : Valid 5 6 g (· < 32) M)
    {p d r q : ℕ} (hr : r < 32) (hq : q < 32)
    (he : ∀ i < 5, i ≠ p → r.testBit i = q.testBit i)
    (hu : ∀ j < 6, M.s1 j = p ∨ M.s2 j = p → j = d)
    {j : ℕ} (hj : j < 6) (hjd : j ≠ d)
    (ih : ∀ i < j, M.w i r = M.w i q) : M.w j r = M.w j q := by
  have h1 : M.s1 j ≠ p := fun hs => hjd (hu j hj (.inl hs))
  have h2 : M.s2 j ≠ p := fun hs => hjd (hu j hj (.inr hs))
  rw [h.w_eq j hj r hr, h.w_eq j hj q hq, wire_agree he ih h1, wire_agree he ih h2]

lemma output_agree {M : Model} {g : ℕ → Bool} (h : Valid 5 6 g (· < 32) M)
    {p d r q : ℕ} (hr : r < 32) (hq : q < 32) (ho : M.so ≠ p)
    (he : ∀ i < 5, i ≠ p → r.testBit i = q.testBit i)
    (hu : ∀ j < 6, M.s1 j = p ∨ M.s2 j = p → j = d)
    (hD : M.w d r = M.w d q) : g r = g q := by
  have hw : ∀ j < 6, M.w j r = M.w j q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases hD' : j = d
      · subst j; exact hD
      · exact gate_agree h hr hq he hu hj hD' (fun i hi => ih i hi (by omega))
  rw [← h.out_eq r hr, ← h.out_eq q hq]
  exact wire_agree he hw ho

lemma preceding_agree {M : Model} {g : ℕ → Bool} (h : Valid 5 6 g (· < 32) M)
    {p d r q : ℕ} (hd : d < 6) (hr : r < 32) (hq : q < 32)
    (he : ∀ i < 5, i ≠ p → r.testBit i = q.testBit i)
    (hu : ∀ j < 6, M.s1 j = p ∨ M.s2 j = p → j = d) :
    ∀ j < d, M.w j r = M.w j q := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    exact gate_agree h hr hq he hu (by omega) (by omega) (fun i hi => ih i hi (by omega))

lemma pivot_side {M : Model} {g : ℕ → Bool} (h : Valid 5 6 g (· < 32) M)
    (hn : NF 5 6 M) {p d r q : ℕ} {a : Bool}
    (ha : M.op d = if a then 0 else 1) (hpad : ¬ M.pad 5 d)
    (hd : d < 6) (hp : p < 5) (hr : r < 32) (hq : q < 32) (ho : M.so ≠ p)
    (he : ∀ i < 5, i ≠ p → r.testBit i = q.testBit i)
    (hl : r.testBit p = false) (hh : q.testBit p = true) (hg : g r ≠ g q)
    (hu : ∀ j < 6, M.s1 j = p ∨ M.s2 j = p → j = d)
    (ht : M.s1 d = p ∨ M.s2 d = p) :
    (M.w d r = false ∧ M.w d q = true) ∧
    ((M.s1 d = p → M.sv 5 d (M.s2 d) r = a ∧ M.sv 5 d (M.s2 d) q = a) ∧
     (M.s2 d = p → M.sv 5 d (M.s1 d) r = a ∧ M.sv 5 d (M.s1 d) q = a)) := by
  have hw : M.w d r ≠ M.w d q := fun heq => hg (output_agree h hr hq ho he hu heq)
  have heq j (hj : j ≠ p) : M.sv 5 d j r = M.sv 5 d j q :=
    wire_agree he (preceding_agree h hd hr hq he hu) hj
  have h12 : M.s1 d < M.s2 d := by
    rcases hn.ord d hd hpad with hlt | ⟨he3,_⟩
    · exact hlt
    · cases a <;> simp at ha <;> omega
  have hrp : M.sv 5 d p r = false := by simp [Model.sv,hp,hl]
  have hqp : M.sv 5 d p q = true := by simp [Model.sv,hp,hh]
  rcases ht with hm | hm
  · have hn' : M.s2 d ≠ p := by omega
    have i := h.w_eq d hd r hr
    have j := h.w_eq d hd q hq
    rw [hm, hrp] at i
    rw [hm, hqp] at j
    cases a
    · simp [ha,gfun] at i j
      rw [i,j] at hw
      have hz : M.sv 5 d (M.s2 d) r = false := by cases z : M.sv 5 d (M.s2 d) r <;> simp_all
      exact ⟨⟨i.trans hz,j⟩,⟨fun _ => ⟨hz,(heq _ hn').symm.trans hz⟩,fun e => False.elim (hn' e)⟩⟩
    · simp [ha,gfun] at i j
      rw [i,j] at hw
      have hz : M.sv 5 d (M.s2 d) q = true := by cases z : M.sv 5 d (M.s2 d) q <;> simp_all
      exact ⟨⟨i,j.trans hz⟩,⟨fun _ => ⟨(heq _ hn').trans hz,hz⟩,fun e => False.elim (hn' e)⟩⟩
  · have hn' : M.s1 d ≠ p := by omega
    have i := h.w_eq d hd r hr
    have j := h.w_eq d hd q hq
    rw [hm, hrp] at i
    rw [hm, hqp] at j
    cases a
    · simp [ha,gfun] at i j
      rw [i,j] at hw
      have hz : M.sv 5 d (M.s1 d) r = false := by cases z : M.sv 5 d (M.s1 d) r <;> simp_all
      exact ⟨⟨i.trans hz,j⟩,⟨fun e => False.elim (hn' e),fun _ => ⟨hz,(heq _ hn').symm.trans hz⟩⟩⟩
    · simp [ha,gfun] at i j
      rw [i,j] at hw
      have hz : M.sv 5 d (M.s1 d) q = true := by cases z : M.sv 5 d (M.s1 d) q <;> simp_all
      exact ⟨⟨i,j.trans hz⟩,⟨fun e => False.elim (hn' e),fun _ => ⟨(heq _ hn').trans hz,hz⟩⟩⟩

end PEqualNP.Outside.V_meta_75396__k8.Pivotal

namespace PEqualNP.Outside.V_meta_75396__k8.Extra
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def g (r : Nat) : Bool := (4008241888 : Nat).testBit r
abbrev I (kd j k : Nat) := ix 5 6 kd j k
abbrev pp (kd j k : Nat) := P (I kd j k)
abbrev qq (kd j k : Nat) := Q (I kd j k)
abbrev ll (kd j k : Nat) := L (I kd j k)
def sides : List Nat := [1,2]

def forcedOP (p o : Nat) : List (List Nat) := (List.range 6).flatMap fun j =>
  sides.map fun sd => [qq sd j p, pp 0 j o]

def forcedUnique (p : Nat) : List (List Nat) := (List.range 6).flatMap fun j =>
  (List.range j).flatMap fun i => sides.flatMap fun sd => sides.map fun se =>
    [qq sd j p, qq se i p]

def nonePad : List (List Nat) := (List.range 6).map fun j => [qq 7 j 0]

def existsPin (p : Nat) : List (List Nat) := [
  (List.range 6).flatMap fun j => sides.map fun sd => pp sd j p]

def high (p r : Nat) := r + 2 ^ p

def eitherVals (a : Bool) (p : Nat) (prs : List Nat) : List (List Nat) := (List.range 6).flatMap fun j =>
  sides.flatMap fun sd => prs.flatMap fun r =>
    [[qq sd j p, ll (6-sd) j r a], [qq sd j p, ll (6-sd) j (high p r) a]] ++
    ((List.range 5).filter fun v => v != p && r.testBit v != a).map fun v =>
      [qq sd j p, qq (3-sd) j v]

def pivotVals (p : Nat) (prs : List Nat) : List (List Nat) := (List.range 6).flatMap fun j =>
  sides.flatMap fun sd => prs.flatMap fun r => [[qq sd j p, qq 3 j r], [qq sd j p, pp 3 j (high p r)]]

def extras (a : Bool) (p : Nat) (prs : List Nat) : List (List Nat) :=
  existsPin p ++ eitherVals a p prs ++ pivotVals p prs ++ forcedOP p (if a then 0 else 1) ++ forcedUnique p

def p3 : List Nat := [1, 17, 3, 18]
def p4 : List Nat := [10, 3]

def augF (rs : List Nat) : List (List Nat) := enc2 5 6 g rs ++ nonePad ++ extras false 3 p3 ++ extras true 4 p4

open PEqualNP.Outside.V_meta_75396__k8.Pivotal

def reads (M : Model) (j p : Nat) : Prop := M.s1 j = p ∨ M.s2 j = p
abbrev Unique (M : Model) (p o : Nat) : Prop :=
  (∀ j < 6, reads M j p → M.op j = o) ∧
  ∀ j < 6, ∀ i < 6, reads M j p → reads M i p → j = i

private theorem Vop {M : Model} {j k : Nat} (hj : j ≤ 6) (hk : k < 45) :
    val 5 6 M (I 0 j k + 1) = (M.op j == k) := v_op M hj hk
private theorem Vw {M : Model} {j r : Nat} (hj : j ≤ 6) (hr : r < 45) :
    val 5 6 M (I 3 j r + 1) = M.w j r := v_w M hj hr
private theorem Vpad {M : Model} {j : Nat} (hj : j ≤ 6) :
    val 5 6 M (I 7 j 0 + 1) = decide (M.pad 5 j) := v_pad M hj

theorem qside {M : Model} {sd j p : Nat} (hsd : sd = 1 ∨ sd = 2) (hj : j ≤ 6) (hp : p < 45) :
    litVal (val 5 6 M) (qq sd j p) = !(M.src sd j == p) := by
  rw [litVal_Q, v_src M hsd hj (by simpa [LinkN.wd] using hp)]

theorem pside {M : Model} {sd j p : Nat} (hsd : sd = 1 ∨ sd = 2) (hj : j ≤ 6) (hp : p < 45) :
    litVal (val 5 6 M) (pp sd j p) = (M.src sd j == p) := by
  rw [litVal_P, v_src M hsd hj (by simpa [LinkN.wd] using hp)]

theorem src_ne_read {M : Model} {j p sd : Nat} (hsd : sd = 1 ∨ sd = 2)
    (h : M.src sd j = p) : reads M j p := by
  rcases hsd with rfl | rfl
  · left; simpa [Model.src] using h
  · right; simpa [Model.src] using h

theorem forceOp_sat {M : Model} {p o : Nat} (hp : p < 5) (ho : o < 4) (hU : Unique M p o) : ∀ c ∈ forcedOP p o, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [forcedOP, sides, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, sd, hsd, rfl⟩ := hc
  simp (disch := omega) only [cs_cons, cs_nil, qside hsd, litVal_P, Vop, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq, or_false]
  by_cases h : M.src sd j = p
  · exact Or.inr (hU.1 j hj (src_ne_read hsd h))
  · exact Or.inl h

theorem forceUnique_sat {M : Model} {p o : Nat} (hp : p < 5) (hU : Unique M p o) : ∀ c ∈ forcedUnique p, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [forcedUnique, sides, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, i, hi, sd, hsd, se, hse, rfl⟩ := hc
  simp (disch := omega) only [cs_cons, cs_nil, qside hsd, qside hse,
    Bool.not_eq_true', beq_eq_false_iff_ne, or_false]
  by_cases hs : M.src sd j = p
  · right
    intro he
    have := hU.2 j hj i (by omega) (src_ne_read hsd hs) (src_ne_read hse he)
    omega
  · exact Or.inl hs

def BitPair (p r : Nat) : Prop :=
  r < 32 ∧ high p r < 32 ∧ r.testBit p = false ∧ (high p r).testBit p = true ∧
  g r ≠ g (high p r) ∧ ∀ i : Fin 5, i.val ≠ p → r.testBit i.val = (high p r).testBit i.val

lemma bv3 : ∀ r ∈ p3, BitPair 3 r := by
  intro r hr
  simp only [p3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> unfold BitPair <;> decide +kernel

lemma bv4 : ∀ r ∈ p4, BitPair 4 r := by
  intro r hr
  simp only [p4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> unfold BitPair <;> decide +kernel

lemma noPad_sat {M : Model} (hne : ∀ j < 6, ¬ M.pad 5 j) :
    ∀ c ∈ nonePad, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [nonePad, List.mem_map, List.mem_range] at hc
  obtain ⟨j,hj,rfl⟩ := hc
  simp (disch := omega) only [cs_cons,cs_nil,litVal_Q,Vpad,Bool.not_eq_true',decide_eq_false_iff_not,or_false]
  exact hne j hj

lemma existsPin_sat {M : Model} {p : Nat} (hp : p < 5)
    (hex : ∃ j < 6, reads M j p) : ∀ c ∈ existsPin p, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [existsPin,List.mem_cons,List.not_mem_nil,or_false] at hc
  subst c
  obtain ⟨j,hj,h1 | h2⟩ := hex
  · refine cs_of_mem (l := pp 1 j p) ?_ ?_
    · exact List.mem_flatMap.2 ⟨j,List.mem_range.2 hj,List.mem_map.2 ⟨1,by simp [sides],rfl⟩⟩
    · rw [pside (.inl rfl) (by omega) (by omega)]
      simp [Model.src,h1]
  · refine cs_of_mem (l := pp 2 j p) ?_ ?_
    · exact List.mem_flatMap.2 ⟨j,List.mem_range.2 hj,List.mem_map.2 ⟨2,by simp [sides],rfl⟩⟩
    · rw [pside (.inr rfl) (by omega) (by omega)]
      simp [Model.src,h2]

lemma pivot_facts {M : Model} {p j r sd : Nat} {a : Bool}
    (h : Valid 5 6 g (· < 32) M) (hn : NF 5 6 M) (hne : ∀ j < 6, ¬ M.pad 5 j)
    (hU : Unique M p (if a then 0 else 1)) (hp : p < 5) (hj : j < 6)
    (ha : BitPair p r) (hsd : sd = 1 ∨ sd = 2) (hs : M.src sd j = p) :
    (M.w j r = false ∧ M.w j (high p r) = true) ∧
      M.sv 5 j (M.src (3-sd) j) r = a ∧ M.sv 5 j (M.src (3-sd) j) (high p r) = a := by
  have hout : M.so = 10 := (hn.out (by decide)).resolve_right (hne 5 (by decide))
  have ht := src_ne_read hsd hs
  obtain ⟨hr,hq,hl,hh,hg,hb⟩ := ha
  obtain ⟨hw,hh1,hh2⟩ := pivot_side h hn (hU.1 j hj ht) (hne j hj) hj hp hr hq
    (by omega : M.so ≠ p) (fun i hi => hb ⟨i,hi⟩) hl hh hg
    (fun k hk hd => hU.2 k hk j hj hd ht) ht
  refine ⟨hw,?_⟩
  rcases hsd with rfl | rfl
  · simpa [Model.src] using hh1 (by simpa [Model.src] using hs)
  · simpa [Model.src] using hh2 (by simpa [Model.src] using hs)

lemma either_sat {M : Model} {p : Nat} {a : Bool} {rs : List Nat}
    (h : Valid 5 6 g (· < 32) M) (hn : NF 5 6 M) (hne : ∀ j < 6, ¬ M.pad 5 j)
    (hU : Unique M p (if a then 0 else 1)) (hp : p < 5) (hr : ∀ r ∈ rs, BitPair p r) :
    ∀ c ∈ eitherVals a p rs, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [eitherVals,sides,List.mem_flatMap,List.mem_range,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_map,List.mem_filter] at hc
  obtain ⟨j,hj,sd,hsd,r,hr',hc⟩ := hc
  have hbit := hr r hr'
  have hlow := hbit.1
  have hhigh := hbit.2.1
  have hd' : 3-sd = 1 ∨ 3-sd = 2 := by rcases hsd with rfl|rfl <;> decide
  have ix' : 3-sd+3 = 6-sd := by rcases hsd with rfl|rfl <;> decide
  rcases hc with (rfl | rfl) | ⟨v,⟨hv,hvb⟩,rfl⟩
  · simp (disch := omega) only [cs_cons,cs_nil,qside hsd,litVal_L,← ix',
      Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq,or_false]
    rw [v_u M hd' (by omega) (show r < wd 5 6 from (by omega : r < 45))]
    by_cases hs : M.src sd j = p
    · exact Or.inr (pivot_facts h hn hne hU hp hj hbit hsd hs).2.1
    · exact Or.inl hs
  · simp (disch := omega) only [cs_cons,cs_nil,qside hsd,litVal_L,← ix',
      Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq,or_false]
    rw [v_u M hd' (by omega) (show high p r < wd 5 6 from (by omega : high p r < 45))]
    by_cases hs : M.src sd j = p
    · exact Or.inr (pivot_facts h hn hne hU hp hj hbit hsd hs).2.2
    · exact Or.inl hs
  · simp (disch := omega) only [cs_cons,cs_nil,qside hsd,qside hd',Bool.not_eq_true',
      beq_eq_false_iff_ne,or_false]
    by_cases hs : M.src sd j = p
    · right
      intro hsrc
      have vv := (pivot_facts h hn hne hU hp hj hbit hsd hs).2.1
      rw [hsrc] at vv
      have hb : r.testBit v = a := by simpa [Model.sv,hv] using vv
      simp [hb] at hvb
    · exact Or.inl hs

lemma pivot_sat {M : Model} {p : Nat} {a : Bool} {rs : List Nat}
    (h : Valid 5 6 g (· < 32) M) (hn : NF 5 6 M) (hne : ∀ j < 6, ¬ M.pad 5 j)
    (hU : Unique M p (if a then 0 else 1)) (hp : p < 5) (hr : ∀ r ∈ rs, BitPair p r) :
    ∀ c ∈ pivotVals p rs, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [pivotVals,sides,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hc
  obtain ⟨j,hj,sd,hsd,r,hr',hc⟩ := hc
  have hbit := hr r hr'
  have hlow := hbit.1
  have hhigh := hbit.2.1
  by_cases hs : M.src sd j = p
  · obtain ⟨⟨hf,ht⟩,_⟩ := pivot_facts h hn hne hU hp hj hbit hsd hs
    rcases hc with rfl | rfl <;>
      simp (disch := omega) only [cs_cons,cs_nil,qside hsd,litVal_P,litVal_Q,Vw,hf,ht,Bool.not_false,or_false,or_true]
  · rcases hc with rfl | rfl <;>
      simp (disch := omega) only [cs_cons,cs_nil,qside hsd,Bool.not_eq_true',beq_eq_false_iff_ne] <;> exact Or.inl hs

lemma extras_sat {M : Model} {p : Nat} {a : Bool} {rs : List Nat}
    (h : Valid 5 6 g (· < 32) M) (hn : NF 5 6 M) (hne : ∀ j < 6, ¬ M.pad 5 j)
    (hU : Unique M p (if a then 0 else 1)) (hp : p < 5) (hr : ∀ r ∈ rs, BitPair p r)
    (hex : ∃ j < 6, reads M j p) : ∀ c ∈ extras a p rs, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [extras,List.mem_append] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | hc)
  · exact existsPin_sat hp hex c hc
  · exact either_sat h hn hne hU hp hr c hc
  · exact pivot_sat h hn hne hU hp hr c hc
  · exact forceOp_sat hp (by cases a <;> decide) hU c hc
  · exact forceUnique_sat hp hU c hc

lemma aug_sat {M : Model} (h : Valid 5 6 g (· < 32) M) (hn : NF 5 6 M) (hl : LexNF 5 6 M)
    (hne : ∀ j < 6, ¬ M.pad 5 j) (h3 : Unique M 3 1) (h4 : Unique M 4 0)
    (hex3 : ∃ j < 6, reads M j 3) (hex4 : ∃ j < 6, reads M j 4)
    (rs : List Nat) (hr : ∀ r ∈ rs, r < 32) : FormulaSat (augF rs) := by
  refine ⟨val 5 6 M,fun c hc => ?_⟩
  simp only [augF,List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc)
  · have hvr : Valid 5 6 g (· ∈ rs) M :=
      ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
        fun j hj r hr' => h.w_eq j hj r (hr r hr'), fun r hr' => h.out_eq r (hr r hr')⟩
    exact enc2_sat hr hvr hn hl _ hc
  · exact noPad_sat hne _ hc
  · exact extras_sat (a := false) h hn hne h3 (by decide) bv3 hex3 _ hc
  · exact extras_sat (a := true) h hn hne h4 (by decide) bv4 hex4 _ hc

end PEqualNP.Outside.V_meta_75396__k8.Extra

namespace PEqualNP.Outside.V_meta_75396__k8.CompactAuto
open PEqualNP.Library.LRAT

def lead : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | m + 1, p, v =>
    let h := Nat.shiftLeft 1 m
    let q := Nat.shiftRight p h
    Bool.rec (lead m q (v + h)) (lead m p v) (Nat.beq q 0)

noncomputable def afterHint (k : Cont) : Cont := fun db id mode C F P =>
  Bool.rec (tokenStep k (lead 14 P 0) db id mode C F P) (k db id mode C F P) (Nat.beq P 0)

theorem afterHint_good (a : Nat → Bool) {Q : Prop} {k : Cont} (hk : Good a Q k) : Good a Q (afterHint k) := by
  intro db id mode C F P hdb hinv h
  unfold afterHint at h
  cases he : Nat.beq P 0
  · rw [he] at h
    exact tokenStep_good a hk (lead 14 P 0) db id mode C F P hdb hinv h
  · rw [he] at h
    exact hk db id mode C F P hdb hinv h

noncomputable def tokenA (k : Cont) (x : Nat) : Cont := tokenStep (afterHint k) x

theorem tokenA_good (a : Nat → Bool) {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenA k x) :=
  tokenStep_good a (afterHint_good a hk) x

noncomputable def wordA (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w => Bool.rec (tokenA (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w 1)) fuel w

theorem wordA_good (a : Nat → Bool) {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (wordA W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenA (wordA W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenA_good a (wordA_good a W M hk fuel _) _
    · exact hk

noncomputable def runA (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => wordA W (Nat.sub (Nat.shiftLeft 1 W) 1) fuelW w k) words

theorem runA_good (a : Nat → Bool) {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runA e W words)
  | [] => he
  | w :: ws => wordA_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runA_good a he W ws) fuelW w

noncomputable def checkA (F : List (List Nat)) (K : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runA stop W words (loadF F K .nil) 0 false 0 0 0

theorem checkA_sound (F : List (List Nat)) (K : List Nat) (W : Nat) (words : List Nat)
    (h : checkA F K W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runA_good a (stop_good a False) W words _ _ _ _ _ _
    (loadF_all a F K (by trivial) ha) (by simp) h

noncomputable def autoCheckFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runA (verify B) W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def autoCheckSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runA (verify B') W words (loadB B .nil) 0 false 0 0 0

noncomputable def autoCheckLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runA stop W words (loadB B .nil) 0 false 0 0 0

theorem autoCheckFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : autoCheckFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runA_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem autoCheckSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : autoCheckSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runA_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem autoCheckLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : autoCheckLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runA_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

end PEqualNP.Outside.V_meta_75396__k8.CompactAuto

namespace PEqualNP.Outside.V_meta_75396__k8.CorrectedCert
open PEqualNP.Outside.V_meta_75396__k8.CompactAuto
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 5 → Bool) : Bool := (4008241888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [9,30,25,15,11,1,31,10,14,4,21,0,17,29,7,27,20,3,19,2,18,8,12,26,23,24,6,5,22,28,13,16]

def F : List (List ℕ) := PEqualNP.Outside.V_meta_75396__k8.Extra.augF rows

def c_Kw_0 : List Nat := [
0x4000000000009800000000000940000000000090000000000000004602200000000000000000000000000000008404001f00000000000000000000000000000007803a01c000000000000000d80000000000000068032018000005c02c01500a004c024011008003c01c00d006002c014009004001c00c005002000c004001,
0x400000000000000000000000000000000000000000000000000000660320000000000000000000000000000000c4000030000000000000001780b800000000000b4000000000000000000001600ac00000000000000000000000000000000000000000000000000a800002900000000000280000000000000000000004e000,
0x4000000000000000004c02581280000000000000000049024011c0000460228110086042020810000000000000fc000000000000000000001f000000000000000f407803b000000000000000000e80000000000000072000000000000000000000e000000000000000000370000000000000000000000000000000d806a034,
0x4000000000000000006d000000000000000001b000006b000000000000003501a40d0000000019c00000000001980ca064000000000006300001880c206000000000be05e02e81700b605a0000000000000000000000000000000000b2058000015c0ac055000015000005300000000a405100000000a004f000013809a000,
0x400007800000000000000000000000000000000000007700001d800000003a81d000000000000000000000000000000000000000000007303901c4000000000000000007000001bc000000000000000006e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x41100870000000000000000000010c0850000000000000000000000000000000000000000000000000000000000000000000000001080000000000000000041800000000000000000000000410204000080000000000000003f81f80fa0000000000000000000000000000000001f000000000001ec0f40790000000000000,
0x40000ab05502a41500a705302941480a300000000000000000000000000000000000000005100001420a0000027c13c09d0000000000000000000000000004e0000000000000026c134099000026012e0960000000000000000025400000004a000000000000000000000000498248122090000023c11c08d046022c114089,
0x40000bd000000000000005e000000000000000000000bb05d000000000000000000000000000000000000000000000000000000000000b900000001700b7000000000000000000000000b60000000000000000000000000005a82d01660b200000000000b100000000000b00000000000000000000015e0ae05680000000ac,
0x40000d4000034c1a40d1000000000000000000000000d0000000000000000000000000cf0000000000000000000019c0cd00003300000cb065032400000000000000000000000000000000000032018e0c6000000018a0c40000000000000061800018400000000001820c0000000000000000002fc0000be0000000000000,
0x400000000000000000000000000000000000000000000000000000000e607283901c60e20000000000000000000000000000000000000e1000000000000007000001be000000000000000000000001bc00006e80000000dc00000000000db06d03641b00d700000000000000000000000000000000000000000003580000d5,
0x4000000087800021c10d086042c214109084041c000000000000020c00008284100001030810000000000000000000010108003fc0000fe00003f40000fc000000000000000003ec0000fa00000000000f900003e00000f700000001ec0f507a03cc0000f207883c01de0ee07683b01d60ea07483a00000000738000000000,
0x426a13400004cc26413100000000000000000000260000000000000012f0000000000000000000025c00009684b0256000000000000012a0948000250127000049824a124000048c000122090800024011f08f047423811b000046823211808b845822a1140898448222110000000000000000000000000000000000000000,
0x400015200005442a014f0a7000029a14c0a585280000000a4852028e1460a280000001440a18508000000000050400014000004fc00013e09e800000013c0000000000000000000027613a0000000000000000000000000000004e4270000000000000000000000000000000000000000000000000000000009b800026c000,
0x42cc1650b20000000000000000000000000000000000000000000000000000058c000162000058400000000005802be15e000000000000000000000000000ae857000000000000002b60000ad000000000000000002b200000000000000000ac055c00015600005542a8153000000000000000000000000000000000000000,
0x4000000000000000000000000000000000bb800000000000000000000000000000000000000000000000000000000001760ba85d02e61720000000000000000000000000000000002e20000b805bc000000000000000000000005b80000000b68000000000000000000000000005b02d600000005a800000000005a42d0167,
0x434019f0cf000033a19c0cd866800000000000000001990cc00000000000000000000000000065c0001960ca80003281930c906440001900c78000000000000000000000000000000000000000000000000000063800018d0c6062c3141890c400000001870c306140001840c186083021800bf85f82fa17c0bd85e82f2178,
0x4000000000071c0001c60e280003880000000000386000000000000000000007080001c10e006fc0000000df06f437800000006ec3741b90dc000036e0000db06d400000000006d00001b30d906c43601af0d706b43581ab0d506a43501a70000000000000000000000000000000000001a600000000001a50d2068c3441a1,
0x43b01d700000000001d60000000000000000000000000000000000001d50000000000000000000000000000000000000000ea00000000000e9800000000000000000000000000000000000000000000000000000000001d20e880003a01cf0e7000039a1cc00000000001cb000000039400000000003920000e40000000000,
0x43f81fb00000000000000fd00000001f90fc0000000000000000000000000007dc3ec1f50fa07cc3e41f100007c00000000f7800000000000000000000000000000000000000000000000000007b83da1ec0f587a83d21e80f380003cc1e500000000000000f2078c3c41e10f0077c3bc0000ee80003b81db00007680001d9,
0x400000010c8000430000000085c0000000000000000000000000042c21510a00004262121088000000210000000000020f000083800020d000083000000010580000000000000000000000000000000000000000000000000000828412208103881840a20410188084022000ff87f800000000007f40000000000000000000,
0x400023411988c800023111808bc45c22d11608ac454229114089c0002261128890000000000088c000000111000000000000000000000000000000000000000000000000000000000000000000000000000000088400022010f887843a00010e086c0000000000000000000000000000000000000004340000000000000000,
0x400000000000004a2250127893849a24c1258928492000124000000024700000000000001230000000245000000000000000000000000000000910000000121800048400012089000000000000000000000000000000000011f800000023e0000000000000000000000000000008f400023c11d88e847223811b88d846a000,
0x400000000000004e400013880004e00000000000000000000000000000013789b84da26c00009ac4d42690000000000268133899800000000000004ca26413189884c20001300000000000000000000000012f89784ba25c12d89684b225812b80004ac25512a094c000252000000000000000000000000000000000000000,
0x400000013e800000000000000000000000000000000000000000000000013e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f627a00009e44f027700009d8000000000000000000000000004ea00013a00004e600000000000000000000000000000,
0x400029714b0a545282930000000000000000000000000000000000000000000000000000000000000000000000000002920000a4452028f1470a34518000145800000000000000000000001450a245102871430a14508283141000000000000000000000000000a0400028013f89f800000000000000000000000000000000,
0x40002a80000000000000000000000000000000000000000000000000000000000000000000000000000000000a9c0002a61528a905460001510a845400000000000000000000000000029f0000a7800000000000000000000000000000000000000000029d0000a7000029b14d000000000000000000000000000000532298,
0x40000000000000000000000000000000015b8ad80002b50000ad00002b30000000000000000000000000000000005640000000ac4000000000000000000000000000000000000000560000157800000000000000000000000000000000000000000055c000156800055800000000000000000000aac0000000000aa80002a9,
0x40002ce16680000000000000b305962ca164800000000000000000000000000b2000000000000000002c700000000000000000b180002c5000000000000000000000000000000b105862c216080000002c015f8af857a2bc00000005762ba0000ae40002b80000000000000000000000000000000000000000000000000000,
0x400000000000000000000000b6800000016c8000000000000000000000000000005b02d716b00000000000000b545a8000000000000000000000000002d300000000000000000b4800000000000000000000000000000000000000000000000000000000001688000000000000000000000000000000002d00000b3c000000,
0x40002f20000bc45e02ef17700000002ed0000bb05d62ea1748ba05ce2e600000005ca00000000000000000000b9000000000000005c62e21708b8000000000000000000000000b7c00000000000000002de000000000000000000005ba00016e0000000000000000000000000000000002db00000000000000000000000000,
0x4000000187800061c00000000000000001868c30000000000000000030b0000c2800000000000000003091840c1c60c30518200000003031810c0460000017f8bf8000000000000000000000000000002fd17e0bec0002fa0000be40000000000be0000000000000000000017b8bd85ea0000000bd00002f30000000000000,
0x400000019180006440000000c8464031f0000000000000000000000000000000000000000000c7863a00018e000063631a0000c646300000000c5c62c3150000c500000000000c4c0000000000000000000000000000000000000006243110000000000000000000000000000000000000000000c400000000000000000000,
0x400000000000000000000000000000000000000000033619a80006683331990cc4000000000000000000000000000000001980cbc000000000000000032e1968cb0000000000000000032b195000065200000000000000000000000000000000000000032819380000003260000c9400000000000006480000000000000000,
0x46c035f1af0d74000000000000000000000000000000000000d706b635a0000d646b00000000d5c00035600000006aa0000000d506a60000000d486a23501a78d3869a000000000000034c1a580006943490000d2068e0000000d1868a3440000d0c6840000000d0400034019f8cf867a33c19d8ce8672338000000066e000,
0x400000000000006f80000000dec6f40000000000000000000000000000000000000000000000de46f03770000dd8000000000000000000000000000000001ba80000000000000dd06e60001b900006e20000000000000370000000000036f1b70db40000000000db06d60001b50da46d03670000d980003651b20d8c6c4361,
0x400039b00000000000001cd00000000000000e64000000000000073000000000000003971cb0e5400039400000007263920000000000000000000000000000000000003911c80e3c71c38d1c60e2c7143890000e2070e3861c28e107060001c100000003811c0000000037f0000df800000000000000000000000df4000000,
0x4000000000000000000000000000003b00000ebc0000001d70eb40000000000000000000000000000000000000000000001d60000000000000000000000000000007560001d50ea400000000000000003a81d38e980003a51d200000000000000000000000000000000000000000000003a31d10e8474039f1cf0e7400039c,
0x479e3ce00000000003cd0000f300000000000000000000000000000000000000007960001e500000003c90000f200000000000f1c78c3c51e2000000000000000007860000000f080003c11e0000077e3be1de80000003bc0000eec7743b91dc0edc76c3b51da0ecc7643b1000000000000000000000000000000000000000,
0x40000001fa8000000000000000000000000000000003f41f98fc87e20001f8000000000000000000003ef0000fb87da0001f60fac0000001f50fa40003e81f380007cc0001f28f907c63e21f08f800003df1ef0f747b83db1ed0f647b03d71eb0f540000000000000000000000000000000000000000003d41e98f487a23d0,
0x4822000208103c00040e000103481840b2051024810407000000080c405000101000040300000000000000001008000000000000000000000000000000002008000000000000000080000000000000000001ff8ff87fa3fc000000000000000000000000001fd80000000000000fe87f23f80000fdc0003f60000000000000,
0x4000000000000000000000000000000000000000000428213909884a424211800000042200010840004200000000000000000000083e41e000000000000020e90700000000000000000000000000000041b20d106400041820b9058000000000000000000000000000000000000000000000000000000041520a0000826412,
0x4000000000000000000000000000000000000000000000000000000000000010e4000000000000000000021c0000000000000000086e000000000086c000000000000000000010d40000000000000000000000000086800000010cc864000218800086042f000000000042e00010b485842b00010a80000002148000000000,
0x48a24500000000000000000000000000000000000000000000000000000227800089c000226800000000000000008980000000000000000000112c0000000000000000000000000000044a224800000000000000000000000000000000448000111c88c445222110c88444122010fc87c43d21e10ec00043a0000000000000,
0x48e800023980008e4000000000000000000011c48e046f00011b8000000000000000046d000000000046c23580008d400023480008d0000000119c8cc46500011908c646223091808be45e22e80008b845b22d116400000000000000000000000000000000000000000000000011608ae45622a91508a64520000000000000,
0x40000000000000000484000120c00000000000009040000001204000000000000090000023f80000000000000000000000000000000047e0000000000000000000000000000000008fa00000011f08f647a23c91e00004770000000000000000000000000000000000000000000000000000000000000000000000008ec475,
0x494c4a50001290000000000000000000000000000004a3251128494049f000127893a49c0000000000000000000000000000000000000000000000000000000000000049b24d126493049724b12549280002499248000000000124492048f247123491848b2450000000489244121c00048600012140000000000000000000,
0x40000000000000980000000000097e00025f000097a000000000000000000000000004bc00012ec0004ba25c800097000000012dc96c4b500000000000000000000000000000000000000000000000004b425992c89624b025792b895a00000012b00004ab00012a80004a900012a000000000000000004a70000000000000,
0x49a84d326913449a04cf26713349984cb26513249904c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013180004c5000131000000000000000004c3000000000000000000000000000000000984000000000000000000000000000000000000982000,
0x49c24e000000000000000000000000000000000000000026f80000000000000000000000000000000000000000000004de26e80009b8000000000000000026d80000004da26c8000000000000000000000000000000000000000000000000000000000000026c00009ae0000001358000000000000000000000000000004d5,
0x49ee0000000000000000000000000000000013d80004f527a00000000000000000000000000000000000000013cc9e400027880009e00000000000000000000000000000000013bc9dc4ed27613ac9d44e9274139c9cc0002728000000000000000000000000000000000000000000000000000000000000000013909c64e2,
0x4000000000000000000000000000000002810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050128013fc9fc4fd0000000000000000000000000000000000004fc27d80000004fa00000000000000000000000000000000000000027c80009f0000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000001458a2a5142899448a22000288143c00000000000000000000001438a1a50c000142ca14000000142400000000000000000000001420a0e5060001414000000000000000000000000000000000000000a085030000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000525292148c00000029100000000000000000000000000000000052100000000000000000000000000000000000000000000000005200000000000000000147c0000000000000000000000000000051e28e9470a3651a28c9460000517,
0x400000000014ac0000000000000000000000000000000000000000000000000000a540000000000000000000000000000000000000000000000000a520000000000000000000000000000000000000000000000000a50000293800000000000000000000000000000000000000149800000000000000000000000000000000,
0x400054029f8000000000000000000000029f0000a7a000000000000053c29d94e80000000000000000000000000000053929c000000000029b94d8a6a00029a14cca640002988000a6052f29714b400052c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000002a980000000002a90000000000000000000055100000000000000000000000000000000000000000015400000000000000a9e54e0001534000000000000000054c0000000a9654a2a495200005472a315140005442a18000000000000000000000000000000005420000000000541,
0x40000000000000000000000000000000000000000000000000000ac8000000158cac45610000000000000000000000000000000000005600000000abe0000001578aba0002ae0000000000000156cab45592ac00000000000000000aae000000000000000000000000005562aa800000000000000000000000000000aa8000,
0x4000000000000000000000015e400000000015e000057700015d8aea57400015ccae400000000000000000000000000571000000000000000000000005702b7800000000000000000000002b715b400000000015b0ad60000000000000000000000000000000000000000002b515a4000568000159c0005662b28000000000,
0x40005a10001680b3e59e2ce9670b360000000000000000000000000000000016680005992cc165c0005962ca80000000000000000b280002c99648b220000000000b2058f0001638b1a0002c6000000058b2c500000005892c400000005872c31614b080002c19608b020002c015fcafc57d2be15ec00000000015e8000000,
0x40005b52da000000000000000000000000000000000000000000000000000000000000002d98000000000000000000000000000000005b200000000000002d8800000000000000000005b0000000000000000016bc0000002d700000000002d696b00000000000000b565aa2d496a0b4e5a60000000b4a5a40000000b465a2,
0x40005cf2e7000000000000000000000000000000b9a0000001730b960002e50000b9200000000000005c82e3800000000000000000000002e300000005c50001710b8600000017080005c10000000000000000000000000000000000005c00000000b7e5be00016f4b785bb00016e80005b900016e00005b72db0000000000,
0x4bd600000017a8bd25e82f38000bcc5e52f20000bc65e22f09780bbe5de00017740005dc00000000000000000000000000000000000000000000000000000000000bb6000000176800000000000000000002ec800000000000000000005d800000000005d700000000000002eb0000baa0002ea174c0005d20000000ba25d0,
0x4c1c60d3060000c1660a00000000000003049820c0e00000000000000003031814c080003019808c0260000017fcbfc5fd2fe17ecbf40000000000000000000000000000000017e400000000017e0bee5f62fa80000000000000000be80000000000be600000017c8be20002f817bcbdc000000000000000000017b40005ec,
0x400000000018a4c500003138000c4c00031298900006230001888000621310187cc3c000000000000061d30e186c00000000000000000000001868c32000000000000000030c000000000030b98580000000000000000000000000000000030a800000000030a184cc2461100000000006100000000000000000183c000000,
0x4000000000191000000000000000000000000000c860000000000c84641000190000000031f98f8c7a63c000000000000000000000000000000000c7600000018e8c7263831b98d8c6a00000000000006343198000000000000000000000031900000000003188000c6000031798b8c5a62c31598a80000000000000000000,
0x40000000000000cc065f32f000000065d000197000065b32d196400000000000000000000000000cb0000000195ccac65532a0000ca66523288000ca064f3271934c9864b000192800000000000000000000000000000000000000000000000000000006490000000c90647323000000000000000000000000000000000645,
0x40000000000000d120003440000d0e6860001a140000000001a100000000000000d066820000000d020000000000d0067f00019f800000033e99f0cf667a33c99e000000033b99d8cea67433999c8ce267000019bccdc66d33619accd40000000000000000000000000000033499a00006673331994cc86633311984000000,
0x40006ac00000000000000000000d560003550000d526a83539a98d4a6a4000000000000000000000000000001a8c0000003510000d426a034f9a78d3a69c0001a6cd3469934c1a5cd2c00034a80000006943499a4800000034880000000003481a3c000000347000000000034680000000003461a2c0000000000000d14000,
0x400000000000000000000001b100000003619b08d820000001b0000000035f8000000000000000000000000000000000000000000d7c0000000000d7a0000000000d786bb0001ae800000035c9ae0d6e000000000000000000000000000000000000d6c0000001ad4d686b33591ac4d6000000000000006af3571ab4000000,
0x4dcc6e537200000000000000000dc60000000000dc46e10001b80dbe6de36e9b70db66da000000000000000000000006d936c00000006d70001b580006d536a000000000000000000000000000000da60000000000da46d10001b40d9e6ce3668000d986cb3651b24d906c70001b1800000036280000000000000000000000,
0x4e0e000000000000000000000000000000000000e0c0000000000e0a704000000000000000000000000000001c0ce040000001c04e006ff0001bf80006fd00000000000000000000df86fb0000000df40000000000df26f80001bdc0006f637a9bd0de66f23789bc0dde00037700000000003769bb0dd66ea0001ba4dd06e7,
0x400000000000000000003989cc000072f3971cb4e5872b39500000000000001ca4e5072700000000007260000000e4a72400000000007233910000e4272038f9c78e3a71c000000000000000000000000000001c6ce3400038c9c60e2e00038b1c54e287130001c48e227103879c38e1a70c385800000070a3849c20000000,
0x400074a3a49d200000003a380000000003a31d1400074400000000007430000000e84000000000000000000000000000000001d040000003a01cfce7c00039e800000000039e0000000000000000000000000000000000000001cece740000000000e7200039c0000e6e7360001cd400000039a1ccce640000000000000000,
0x40007660000000eca7643b180000007620000000ec20000000000ec075f0001d780000003ae9d70eb60000001d68000000000000000000000000000007590000000eb07573ab00000007550000000ea800000000000007533a9000000075100000000007503a79d3800000000000000000000001d34e980000001d2c000000,
0x4efe0000000000efc77d0001df00000003bd9de8ef20000000000ef00000001ddceec77500000000000000001dd00000000000000ee60000000000ee40000000000ee2770000000000000000000000000000000000ede0000001db8eda76c000000000076b0000000ed400000000000000000000000ed20000000000ed0767,
0x40007973cb00000000003ca80000000003ca1e4c0000000000000f247913c80000000000000000000000000000000000003c7800000078e000000000078d3c600000000000001e2cf1478900000000007880000000f0e7863c280000000003c200000007833c11e04000000000000000000000000000000000001e00000000,
0x40007a6000000000000000000000007a5000000000000000000000000003d2000000000000000000000003d18000000000000000000000000000000007a20000000f427a00000000000000000000000000000000000000000001e7c0000003cf1e74f380000001e6c00000000000000000003cd1e640000000001e60000000,
0x400000000000000000000000000f5e00000000000000000000000f5c00000000000000000001eb400000000000000000000001eb000000000000000000000001eac00000000000000000000001ea800000000000000000000000000f5200000000000000003d4000000000000000000000003d380000000000000000000000,
0x400000000000000000003db800000000000000000000003db000000000000000000007b500000000000000000000000000000000000000000000000007b4000000000000000000000007b3000000000000000000000007b2000000000000000000000000003d8800000000000000000000003d800000000000000000000000,
0x4f800000000000f7e7be00000000000000000000000000000000000000000000000007bd000000000000000000000000000001ef000000000000000000000000000f76000000000000000000000000000003dd000000000000000000000000001ee40000000000000000000000000000000000000000000000000000f70000,
0x4fc00003ef9f78fba7dc3ed9f68fb27d83eb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d63ea9f50fa67d23e89f40f9e0000000000f9c7cd3e600000000003e59f28f920000000000f907c73e300000000003e29f10f860000000000f847c1,
0x502a814409a04800000000000000000000000001022810407a03901a80c405a029012808403a01900a000402200d0048014001ffcffc7fd3fe1fecff47f93fc1fdc00000000000000000000001fd8fea7f43f99fc8fe20003f81fbcfdc7ed0001fb0fd67ea3f49fa0fce7e63f29f9000000000000000000000001f8cfc47e1,
0x50ae85642aa1510a6852428a14109e84e426a13109684a424a12108e846422a111086842420800108083f41f000107a83c41da0e907283841ba0d906a0000000000000000000000000000041a20cd06483141820bd05c82d41620ad054829414209d04c825412208d044821410000103e81e40ea07103681a40ca06102e816,
0x4000000000000000087643aa1d10e6872438a1c10de86e436a1b10d686a434800000000000000010d0867433000000086543200010c6862000000000000000000010c2860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042fa1790ba85c42da1690b2858,
0x40008a8453a29914a8a4451a2891428a044fa27913a89c44d800000000044d2265130897000225912a8944498000000892448a24111e0004472235118000445a229112888443a21910a88400000011060000002209102880000000000000043fa1f90fa000000000000000043e21ed0f487943c21dc0000000000000000000,
0x400000000000000000000000000000000458000000000000000000000000000000000000457a2b800000000000000000000000000000000456a2b000000000000000000000000000000000000000000000000022ac000000000000000000000000000000000000000000000000000000000000000000008aa0000001152000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001166000459000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011620000000000000000,
0x4000000000000000000045d000000000000000000000000000000000000000000000000045c8000000000000000000000000022e116e00000022d916a8b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000460a3000000000000000000000000000000000000022fc0000000000000000000000000000000000022f80000000000000000000000000000000000022f51780000000000000000000000000000000022ec000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000464231d18c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118a8c4461a30800000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40008d30000000000000000000000000000000000008d2468800000000000000000000000000000000000468233c00000000000000000004670000000000000000000000000023340000000000000000000000000000000000000000000000002330000000000000000000000000000008cb00023280000004648000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b68da46c80000000000000000000000000000000000046c00011ae00000000000008d600023551a800000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000008e4471a3891c28e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046fa3791ba8dc,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ec475a3a91d28e84738000000000000000000000000000011cc00047280000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000023c91e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c00000000000000000000000000000000047780011dc8ed0000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000011ec8f547a00000000000000000000000000000000000000023cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f947c23dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000241d20c905482240d20400000000000000000000000000000000240400090047f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023f91fa8fc47da3e800000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000122090f487243521890b4850000000000000000000000000000000009090002420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000049100012420000000000000000000000124091f000000000091e48e800000000048e246c00000048d0001232918000000000000048b8000000000000000000000048b245400000000000000000000000000000914000000000000048980012240000000000000000488800000000000000000000000000000000000,
0x528894300000000009424a080000000004a0000000093f000000127c93d000000000000049e0000000000000000000000049da4e927200000024e126e00000024d926a93400024cc00000049924c4000000000000126092f00024b8000000000000125a92c495800000092a4948000000000494249c0009264928001248923,
0x40000004af25752b895b4ad25652b09574ab2554000954000254c0000004a900012a20004a8253d29c0004a6a53129600000025280000004a4a52000000000000000000000000000000000000000000000000000000000004a380000000000000000000000000000128c00000000000000004a280000000000000000000000,
0x531698a4c4a62130e9864c2a6113069824c0a6012fe97e4bea5f12f697a000000000000000000000000000000000000000000000000000000025e400097800000012ee97600025d400097400000012e697200025c400097000000012de96e4b6a5b000096b00025a92d29684b380000009664b2a5912c69624b0a58000095f,
0x40000004d980000009b24d8800000000000026c135e0004d7000000000000000000000004d6a6b0000000000000000000000026ac0000000000000000000000000000000000000013549a900026a134e9a64d2a6913469a24d0a68133e0004cf267533899b4cd26653309974cb26553289934c926453200004c7a63931a98c,
0x539c9cd0002731396000000000000000000000000000000000000000000000000000000000000000009ca4e4a720000000000000138e000000271938a00000000000009c44e18001384000000270538000000026fd37c00000000000009bd4de000137600000026e937200000026e136e00000000000009b64da8001368000,
0x5422a10507a83941aa0c505a829412a08503a81940aa04501a809402a004ffa7f93fa9fc4fda7e93f29f84fba7d93ea9f44f9a7c93e29f04f78000000000000000000000000000013dc9ed4f627ad3d40004f4a7a13ce9e64f2a7913c69e24f0a7813be9de4eea7713b69da4eca7613ae9d64ea80013a89d34e927453a09cf,
0x200000000000000000000000000000000000000000000000000000000000000000a1d50e286d434a1950c285d42c0000000000000a150002851426a12]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def bankw_0 : List Nat := [
0x44f202b00027f44fa02a00027f04f2029000276c4fa02800028144f602700027884fa02600027dc4f202400027b84f602300027bc4f202200027744f602000027704f201f00027e04f601d00027e04f201c00028344f601b00028584fa01a00028584f6019000285c4f201800027b44fa01500027b44f601400027b04f2013,
0x4000a4716a8104000a4616981000009fb13e80fc0009f513d80f8000a1213e80f4000a1313d80f0000a1313c80ec000a0713c80e80009e513d80e40009e713c80e0000a0e13d80d4000a0f13c80d00009fe13d80cc0009ff13c80c8000a0113e80c4000a0013c80c00009e013c80b8000a0213e80b4000a1013d80b0000a10,
0x45ae0570001ded4942dd02a00014942d502900014942d30288000f04a5316e8140000a5316d813c000a5216b8138000a5216a8134000a6716b8130000a6716a812c000a661698128000a7016b8124000a7016a8120000a71169811c0007775230b7408c0003bb291c5ba045000291c5b604400029185b2043000291c5ae042,
0x40dc00052b0b4c0da00051a8b5c0d800052f8b640d400052f0b5c0d200052f8b540d00003b6a8f05ba06700028f05ae06600029445b606300029405ae06200029405aa06100029445a60600001de14922dd02f80014922db02f00014922d702e00014902d502d80014922d302d0000ecca3716e8164000a3716d8160000a37,
0x410800051f8b641060005208b641040005200b5c1020005208b4c1000005320b640fe0005328b5c0fc0003cca9a05ba07c00029a45ae07b00029a05aa07a00029a45a607900029305ae0780001e254b02dd03b80014b02d503a80014b62d703980014b42d503900014b42d303880014762d703800014742d303780014b82d7,
0x555832d04b000158033504a800158232f04a00015943330498001594331049000159432f048800159632d0480000fa2aa019c823c0007d05508ce411c0003bbaa8066e08d0001dd9542337046000154233504580015403330450001542331044800154232f044000154032d04380014aa2d504300014aa2d304280014c02d5,
0x4ef2aa219b82a40007785518cdc1500005518cd414e0005518cc414a0005510cbc1480005518cb41460003e02a446720a20001d995223370508001522335050000152233104f800152232f04f000152032d04e800154832f04e0000f06aac19b826c0007825568cdc1340005568cd41320005560cc41300005560cbc12e000,
0x400079b5620cdc17a00054e8cd417600054e8ccc1740005580cd41720005580cb416e0005478cc416c00055c8ccc16a00055c0cc416800055c8cbc16600055c0cb41640003b6aa5866e0b10002a586620b00001e0155633705780015563350570001554333056800155632d0560000fa6aa219c82ac0007d25518ce4154000,
0x553e3350678000fc4ab319c83380007895590cdc19a0005590cd41980005598cc41960005590cbc1940005598cb41920003f2aad06720c80001f9156a3390638000f16ab419b8318000ab51998314000ab519883100007c454a8ce41860003b52a5466e0c20002a5065e0c10002a5065a0c00002ad866a0bf0002ad86620be,
0x557632d0708000edca9919b8380000a99199837c00077054d8cdc1bc00054d8ccc1ba00054d8cb41b80003caaaf866e0db0001e5157e33706d000157c33506c800157c33306c000157e33106b8000fe6ac219c83580007995610cdc1aa0005610cd41a80005618cc41a60005610cbc1a40005618cb41a20005530cc41a0000,
0x400082b57d0e541e40004152bec72a0f10001f455f43930780000fa0afb1c983bc00077757d0e441dc0003bb2bec7220ed0002bec71e0ec0002be871a0eb0002bec7160ea0002bec7120e90002be870e0e80001f7955e3390738000f3aac619b839800079c5638cdc1ca0005630cd41c80005630ccc1c60005630cc41c4000,
0x42120005758e242100005750e1c20e0003ea2bfc7261060001de95fe39108280015fe38f08200015fe38b08180015fc3890810000f06b061c884040007825838e442000005838e3c1fe0005830e2c1fc000425ac6872a0fc0002c6871e0fb0002c6c7160fa0002c9071a0f60002c907160f50002c907120f40002c9470e0f3,
0x472a11a00020b15fa39508c8000fa6afc1c984600007d257e8e4c22e0003bcabf07221160001de15fa39108a80015fa38f08a00015f838d08980015fa38b08900015f838908880015fa3870880001034aeb1ca843c0007c05758e4c21c0003b3aba872210d0001d995d639108600015d638f08580015d638d08500015d638b,
0x4000b131c484ac0007c75780e4c2540003e32bc47261290001db15e239109400015e238f09380015e038b09300015e238909280015e2387092000106ab041ca848c0007db5820e4c2440003ed2c147261210001e0160a391090000160a38f08f800160838d08f000160838b08e800160838908e000160a38708d800105aafc,
0x42800005880e3c27e0005880e2c27c0005888e2427a000427ac7872a13c0002c7c71613a0002bdc71e1390002bdc71a13800020e961639509b8000fc0b0b1c984d80007865858e4426a0005850e3c2680005858e2c2660005858e242640005850e1c2620005748e1c25e0003c72c4c72212e0002c4c71a12d0002c4871612c,
0x42a20003f22c3c7261500001e2d61c3910a78000f14b0f1c88538000b0f1c68534000b0f1c58530000b0e1c4852c000b0e1c3852800081e5778e542920003e2abb87261480001f115de3930a38000ed6aee1c8851800076a5778e4428a0005778e2c2880005770e242860005770e1c2840003f3ac407261410001e35620391,
0x4fe6b1c1c9858800079958e0e442c200058e8e2c2c000058e0e242be00058e8e1c2bc0005800e342ba0005800e2c2b80004142be472a15b0001f395f23930ad00015f23890ac8000fc4b0d1c985600007895860e442ae0005860e3c2ac0005868e2c2aa0005860e242a80005868e1c2a600041fac3872a1520001f9561c393,
0x4f38b211c885d4000b201c785d0000b201c685cc000b201c585c8000b151c685c4000b141c485c0000b151c385bc000af31c785b8000af31c485b4000af51c785b0000af51c685ac000af51c385a80007ef58c0e4c2d20003f72c647261680001e556303910b38000f28b191c88598000b181c7859400084d58e0e542c6000,
0x4000b7e1f18618000b7f1f086140008855aa0fc43080004422d547e218300020ad6a83ef0c10001054b551f786040007d15aa0fb43000003e82d547da17f0001ddd6a83eb0bf0000eecb551f585f4000b551f485f0000b541f385ec000b551f285e8000b551f185e4000b541f085e0000b091c485dc00079d5900e442ec000,
0x47e219700020dd6c03ef0cb000106cb611f786540007dc5b08fb43280003c1ad807d61930001e096c23eb0c900016c23e90c880016c03e50c800016c03e30c7800115eb7e1f886380008555bf0fbc31a00042a2dfc7de18c0001fed6fc3ed0c58000ff4b7f1f686280007a15bf0fac3120003d02dfc7d61880002df87ca187,
0x43500005ab8f8434e0005c00f9434c00043aad107e21a500021d168a3f10d20001036b441f7868c00081a5a28fbc3440003e0ad107da1a10001f0168a3ed0d00000eceb441f5867c0007665a28fac33c0005a28f9c33a0005a28f943380005a28f8c3360005a20f843340003eaad607da1990001f516b23ed0cc0001122b60,
0x511cb5f1f886e80008355af0fbc37200041a2d7c7de1b80001f696be3ed0db8000f00b5f1f586d8000b5f1f486d4000b5f1f086d00008875ab0fc4366000416ad587de1b100020b16ae3ef0d80000fa6b561f686bc0007d25ab8fb435c0003bcad587d61ad0001de16ae3eb0d600016ae3e90d580016ae3e50d480016ac3e3,
0x43960004392d0c7e21ca0001ef96863ed0e48000ec8b431f5872000089d5b60fc438e000421adb07de1c600021096da3ef0e28000fd0b6d1f68710000b6d1f3870c0008215a50fbc3840003e3ad287da1c10001f196963ed0e00000edab4a1f586fc000b4b1f386f8000b4a1f286f4000b4b1f186f000088f5af0fc4376000,
0x4000b481f18770000b481f0876c00089b5b50fc43b4000420ada87de1d900021016d63ef0ec0000fceb6a1f6875c000b6a1f4875800079b5bc0fac3aa0003e62d447da1d40002d447ce1d300022556c83f10e90001074b651f787400007e15b20fb439e0003f02d947da1ce0001e196ca3eb0e680016c83e90e600016c83e1,
0x43da00041fada07de1ec00020f96d23ef0f58000fcab681f687a80007e45b48fb43d20003c5ada07d61e80001e296d23eb0f380016d23e70f300016d23e50f280010f0b491f8879000081f5a40fbc3c600040f2d247de1e20001f156903ed0f08000f88b491f6878000076b5a40fac3be0003b52d247d61de0002d247ce1dd,
0x56ee3e10ff0001062b5a1f787f4000b5a1f387f0000b5a1f287ec0008825a98fc43f40003e72d4c7da1f8000225d6cc3f10fb800112cb671f887d800083d5b30fbc3ea00041e2d9c7de1f40001f8d6cc3ed0f98000fc4b671f687c80007895b30fac3e20005b30fa43e00005b30f8c3de00044cada07e21ee00022616d23f1,
0x47c221000021256e43ef1078000fdeb721f688380007955b90fac41a0005b90fa4418000453add87e220a00022996ee3f1104800109ab761f7882000084c5bb8fbc40e0003f9add87da2060001fc96ee3ed1028000f32b761f588100007985bb8fac4060005bb0fa44040005bb0f9c4020005bb8f944000005bb0f8c3fe000,
0x47de2210001fdd6f43ed1100000fecb7b1f6887c00079d5bd0fac43c0003ce2dec7d621d0002de87ce21c0002de87ca21b0002dbc7ce21a000208969a3ef10c8000f90b4d1f68860000b4d1f4885c0008245a78fbc42c0003e5ad387da2150001f2969e3ed10a0000ee0b4f1f5884c000b4f1f48848000b4f1f38844000b4f,
0x4f40bd922288d4000bd921d88c80008de5d79134460000442aeb889622f000221175e44b1170001056bae22488b400082a5d791244580003e8aeb888e22b0001f4175e4471150000eeebae22288a40007765d791144500005d790fc44c0005d790f444a0005d710ec44800041cad887de2230001f796c63ed11100010a2b7a,
0x488e24500023ad77444d1220001120bbb225890c0008365dd91244840003ee2eec88e2410001e0d7744451200001148bcf22588fc0007f15e7111c47c000484af6089a23d00022bd7b044b11e000115cbd922588ec0008555ec112447400042a2f648922390001fed7b044711c0000ff4bd922388dc0007a15ec111446c000,
0x4ef0bb1222895c000bb121f8954000bb021e8950000bb121d894c00090b5ed11344a40004672e7c89a25100021d573c44b12800010e8b9f225893c00081b5cf112449c00040d2e7c89224d0001f0573c4471260000f80b9f223892c0007675cf11144940003b32e7c88a2490002e78876247000222176644b1230000faabb2,
0x574a43d133800174a43b133000111cbb922589940008355dc11244c800041a2ee48922630001f6d7704471310000fb4bb922389840007805dc91144c00004702ec489a25f000221d76044b12f000110cbb1225897400082d5d811244b80004162ec489225b0001f4d76044712d0000fa4bb122389640007795d811144b0000,
0x577e44913c0000fc2bbe22389dc0007875df11144ec0004392e74896274000206173a4491398001138bc722589c80008425e391244e20003f42f1c88e270000235174a44d13780010f6ba422589b800087a5d2912c4da000410ae9089226c0001f1d7484471358000f8cba522389a800076d5d211144d20005d210fc4d0000,
0x451000040fae8889228700020797464491430000f8aba22238a140007c45d1911c5080003b5ae8888a2830001da97464451410001136bc42258a040008415e211245000004202f1489227f0001f9d78844713f0001150bd322589f40008805d5912c4f80004772efc89a27b000225577c44b13d0001076bbe22489e400083a,
0x512ebc02258a6000083d5e0112452e00041e2f048922960001f8d78044714a8000fc4bc12238a500007895e01114526000479af0889a292000226578444b1488001130bc32258a4000083f5e1112451e00041f2f0c89228e0001f917864471460000f14bc32228a2c0008d25d1913451400043cae8889628900021e174644b,
0x48922a90001fbd7984471540001202bd02268a9c0008a75e8112c54c0004532f448962a500021357a04491520001098bd12248a8c0007f25e8911c5440003ccaf4088a2a10001e617a24451500001116bb42258a7c0008315da112453c000441aeb089629d00020a575844914e0000f9cbad2238a680008f05e09134532000,
0x45720003efaef088e2b800024117aa44d15b8001156bd42258ad80008515ea112456a0003fbaf5088e2b40001e757a8445159800113cbc92258ac80007eb5e4111c56200043e2e9c8962b0000208974e44915780010fcba92258ab80008245d4912455a0003e52ea488e2ac0002ea48762ab000228d79844b1550001092bcc,
0x4000c6d27b8b38000c6c27a8b34000c6527b8b30000c652798b28000c642788b24000c5327b8b20000c6727b8b1c000c6f27b8b18000c6e2798b14000c8c27b8b10000c8c27a8b0c000c8c2798b08000c6327b8b00000c6227a8afc000c632798af8000c632788af40008ec5de9134576000449aef08962ba00020e5778449,
0x49ea2e500031a89e62e400032209ea2e300032209e62e2000316c9ee2df00031749ee2de00032009ea2dd00032149e62db00031d09ee2da00031d09e22d900031dc9ea2d800031dc9e62d700031d89e22d6000315c9e62d500031589e22d400032189ee2d3000317c9ee2d200031449ea2d100031649ee2d000031609e62cf,
0x4a922f90003304aa22f80001e0999255317b800199255117b000199054f17a8000f2ecdc2a98bcc000cdc2a48bc80007a1673154c5e20003d0339caa62f00003398aa22ef0003398a9e2ee0001ddd9785531760000eeccbd2a98bac000cbd2a88ba8000cbc2a78ba4000cbd2a68ba0000cbd2a58b9c000cbc2a48b98000c71,
0x400078e66a954c61a00066a15446180003b6b2c8aa630b00032ccaa230a0001e0598c5531848000f00cc72a98c20000cc72a88c1c000cc62a78c18000cc62a68c14000cc62a58c1000077965f154c6060003bc32fcaa630200032f8a9e30000032f8a962ff0001d9d95855317e8000ecccad2a98bf0000cad2a88bec000cac,
0x4a9e3230001e2599c5531908000f10ccf2a98c80000cce2a88c7c00078b668154c63c0003c53344aa631d0003344a9e31c0003340a9631b0003340a9231a0001da996255318c000196054b18b000196054918a8000f1acd22a98c50000cd22a68c4c00077265c954c62400065c95446220003c3b330aa631000032aca9e30e,
0x4000d162d18ce0000784665954c66e0003ceb388aa63360003388a9e3340003388a9a3330001db996a553198000196a5511978000ee2cb62a98cb800077065b954c65a00065b95446580003cab368aa632b0003368a9e3290001e659bc5531940000f30cdf2a98c9c000cdf2a68c98000cdf2a48c94000cc22a78c90000cba,
0x5a6e5ad1a50001a6c5ab1a48001a6e5a71a40001a6e5a51a38000ff6d402d78d180007fa6a096bc68a0003d0b500b5a3440003500b563430003500b523420003504b463410001f45a2c5af1a00000fa0d172d78cfc00077768b16b467c0003bb345cb5a33d000345cb5633c0003458b5233b000345cb4e33a000345cb4a339,
0x5a0e5af1ad8000eced062d68d68000d072d58d64000d072d48d60000d062d18d5c0007d568d16bc6ac0003bd346cb5a355000346cb4e3540003468b4a3530001f75a445af1a90000fb8d232d78d4400078369116b46a00003c1348cb5a34f000348cb5634e0003488b5234d0001fc5a6c5af1a60000fe0d372d78d2c000796,
0x4000d0c2d38db40007db69016bc6d80003ed3484b5e36b0001e01a425ad1b50001a405a91b40001a405a71b38001a425a31b30000fa6d182d78d940007d268c96bc6c80003bcb460b5a3630001de1a325ad1b10001a325ab1b08001a305a91b00001a325a71af8001a305a51af0001a325a31ae8000f82d062d78d700007c0,
0x4b5e3810001f99a5a5af1c00001a585ab1bf8001a585a71bf0000f98d132d78df0000d132d58dec000d132d48de80007e069396bc6f00003c3b498b5a3770003498b563760003414b523750001fa5a5c5af1ba0000fd0d2f2d78dcc00078e69796b46e400069796a46e20003e3b430b5e3700003434b5636f0003434b5236e,
0x5a505ab1ca0001a505a51c98001a525a31c90000fcad2a2d78e440007e469596bc7200003c5b4a8b5a38f0001e29a565ad1c70001a545ab1c68001a565a91c60001a565a71c58000f8ad0a2d78e200007c468596bc70e0003b5b428b5a3860001da9a165ad1c28001a165ab1c20001a165a91c18001a145a51c10000fced2c,
0x4000d342d58e94000d342d48e900007f369c16bc7460003f934e4b5e3a20001e65a705ad1d08000f30d392d68e80000d382d58e7c000d382d48e78000d392d38e74000d392d18e700007d768e16bc73600068e16a47340003e7b450b5e3990003450b523980001f8da505af1cb8000fc4d292d78e5800078969416b472a000,
0x476e0003bb35c4c0e3b600035c4c0a3b500035c0c063b400035c4c023b300035c4bfe3b200035c0bfa3b10001fdda785af1d80000f3ad3c2d68ebc000d3c2d48eb8000d3c2d38eb40007c868796bc7580003e53444b5e3ab0001dc1a225ad1d50001a225ab1d48000fded342d78ea00007ee69a96bc74e0003cab4d0b5a3a6,
0x5b2060b1e38001094d913058f180007f16c8182478a0003f83644c123c40003644bfe3c30002155b3460b1e10000ff6d9a3048f040007fa6cd98247800003d0366cc0e3bf0003668c0a3be0003668c063bd000366cbfa3bc00020adae060b1dd8001054d713058ee80007d16b818247720003e835c4c123b80001dddae0607,
0x5ae46031ec0001ae66011eb8001ae45ff1eb0001ae65fd1ea8001036d603058f5000081a6b0982c7a60003e0b580c123d20001f01ac26091e88000eced603038f400007666b0981c79e0006b0981479c0006b017f479a000417b5d0c163cc00020d9afa60b1e58000fb8d7d3048f28000d7d3028f24000d7c3008f2000084b,
0x5ace5fd1f4800106ad7a3058fa00008346bd982c7ce0003ed35ecc123e60001e01af66071f28001af66051f20001af46031f18001af46011f10001af45ff1f08001af65fd1f0000105ad723058f7c00082c6b9982c7bc0003e9b5c8c123dd0001f49ae66091ee0000ef2d723038f6c0007786b9981c7b40006b998147b2000,
0x400083a6c0982c7f20003f0b600c123f80001e1db006071fb8001b006051fb0001030d5f3058fd40008436c4182c7e80004213624c163f30001fa5b106091f90000fd0d893048fc400078e6c4981c7e0000410b598c163ef0001f1dacc6091f70000f8cd673048fb400076c6b3981c7d80006b398147d60006b397fc7d4000,
0x481a00040f3594c1640c0001f15ac86092058000f88d65304902800076b6b2181c8120003b53594c0e4080003594c0a4070003590bfe4060003590bfa4050002105b0c60b2020000fced86304900c000d8630090080008266b6982c8000006b6980c7fe0006b618047fc0006b617fc7fa0006b617f47f800041db600c163fa,
0x5ade60b20e8000f9ed6e304907000083d6c1182c83600041e360cc1641a0001f8db0460920c8000f12d8230390600007886c1981c82e0006c1181482c00041fb610c1641500020f9b0a60b20a0000fc8d85304904c00078b6c2181c8240003c53614c0e4110003614c064100003614c0240f0003610bfa40e000207dac860b,
0x485e0006b597f485c000424b638c1642d0002121b1e60b2160000fded8e30490ac0007956c7181c854000426b648c164280002131b2660b2138000fe6d9230490980007f26c9982484a0003ccb648c0e4240001e61b266072118001b266012110001b265fd2108001062d763059080000d76301907c000d763009078000828,
0x4cc24410001dd9b966612200001b9665f21f8001b9465d21f0001b9665b21e8001b9665921e0001b9465721d8001072d7e30590e80008516cb182c8720006cb180c870000422362cc164370001e41b1660721b0001046d6830590d4000d692ff90d00008256b5182c86600041235acc164320001dc1ad66072180001ad6605,
0x5b766592288001b746572280001120dd7333913c0008366eb999489c0003ee375ccc644d0003758cb244c0001fc5bd4663225800115edf433391280008ae6fa999c8920006fa995c890000442b728cce4470002211b966672230001056dca332911400082a6e599948880003e8b728cc64430001f41b966632210000eeedca,
0x400082d6e619948c40004163734cca4610001f4db986632300000fa4dcd331917c0007796e619848bc0003bc3734cc245d0003734cb645b0003730cb245a0003734cae45900021d5b7466722c00010e8dbb333915c00081b6dd19948ac00040d36eccca4550001f05b7466322a0000f80dbb331914c0007676dd19848a4000,
0x4cc64730001e39bc666123900010f6dc033391c400087a6e0999c8e0000410b700cca46f0001f1db806632370001b8065b236800111edd433391b000088e6ea999c8d600041a3754cca46a0001f69baa6632348000f00dd533091a0000dd432d919c000dd432c9198000dd532b91940008876e6199c8c80004433734cce463,
0x4cc248a00036f8cb248800036f8cae487000226dbc06672430001082de033292140008806e3999c900000413371ccca47f0002255bb466723e0001128ddb33391ec00083b6ed19948f400041d376ccca4790001f85bb466323c0000f0edda33091dc00089c6f1999c8ec000421b788cca4750002109bc666523a0000fd0de3,
0x4cce49a00020fdbbc66524c800107cddf33292600007e56ef198c92e0003f2377ccc64960001e2dbbc66124a8000f14ddf3309250000ddf32e924c000ddf32d92480008796df199c92200043c36fccce490000207db7c665247800103cdbf33292380007c56df198c91a0003e236fccc648c0001dadb7c6612458000ed4dbf,
0x4cae4ab000222dba06672550001062dd033292a40007d76e8198c9500006e8196c94e0004413724cce4a600020a5b90665252800112eddc333928c0008966ee999c94400041eb770cca4a100020f1bba6652500000fc6ddc331927c0007896ee198493c0003c43774cc249d0003770cbe49c0002265bbc66724d8001130ddf,
0x4cb24c000021f9b8a66725f8001048dc533292f80007ca6e2998c97a000451b7a0cce4bc0002125bd066525d8000fdede833192e80008a76f6199c96800045337b4cce4b30002135bd86652590001098ded33292c40007f36f6198c9600003f937b4cc64af0001e65bd86612570000f30ded33092b4000ded32d92b0000ded,
0x4d824d70001fedc9c6bd26b000110ae24360934c0008847129b049a4000415b890d7e4d100020a9c4a6bf2680000fa2e2435e933c0007d07129af499c0003bbb890d764cd0001dd9c4a6bb2660001156df033393180008516f8199498a0003fbb7c0cc64c400037c0cb64c30001e41bca6612610000f90dc33319304000dc3,
0x400088e7179b049e200041a38bcd7e4f0000221dc4c6c1276800110ce2736093b000082d7131afc9d6000416389cd7e4ea0001f4dc4c6bd2748000fa4e2735e93a00007797131aec9ce0003bc389cd764e600021d5c286c127100010e8e15360938400081b70a1afc9c000044838c4d824dc0001e09c626bb26d800115ce4f,
0x5c726bf2888000fc8e3935e944000078b71c1aeca1e00043cb860d8250c000207dc306bf285800103ce1935f942800076b70c1aeca1200044db8e8d825060002105c746bf282800112ae3436093fc00083b71a1afc9fa00040cb848d7e4fa0002271c7a6c127c0001084e3d35f93dc00087b70d1b049ea00043d386cd824f4,
0x4a640004f69dd800a5300003188eee00329700013d877700194b400087e70f9b04a4e000453b918d825230002131c8e6bf291000112ee36360947000089671b9b04a3600041eb8d8d7e51a00020f1c6e6bf28c8000fc6e3635e946000078971b1aeca2e00044cb8e0d825140002261c726c1289800107ee3835f944800083e,
0x400a5450003190ef20032a200013b876600495080009dd3b30014a820006291d9c0065400003198ef600329f00013f278200294f0000c6f4fc9e0800653b00031b8f0600329d000141879700194e4000a173d08024a700006469e8000a537000323542e7a000194d4000a163d0800ca680004f69ddc01253300027b0eec009,
0x4ee60032aa00013f8786004954c0009fd3c30014aa40006282768eca0052a8800140878f0019540000c593b60014a9e0004f19db000a54e0003160eda0032a680018da7800029530000c6c3c0800ca960004fb1e0400654a00027bcef20092a480013dc7780049520000c644f71de400a5470003194ef00052a300013de778,
0x4ac800063a9e2000a56300027fcf100052b100018ea9ff3c4000cac200063b2800f160052af80018eea013c5000cabc00063b1e2c00655d0002784ed60092ae00013c276a002956c000c574f09da800655a0003158ed60032ac80013c076b0019560000a033c60014aae0005089e6800a556000321d42279a0019554000c5e,
0x4f380052ba800142679c00295d0000c883ce800cae60005091e740065720002818f220032b880018b476f00195c00009e43b7800cade00062e1dc400656e0002798ee20032b6800190279400295ac000a0e3cc0024ad20006422838f320052b4000141e798002959c000c843cc800cacc0005071e6400656500027f8f10009,
0x40be587000339cff405f2c300014e27fa02f9614000ce75389fe80ba58400029c0ff605d2c1800148e7d10319608000a463e8018cb0200065e2918fa205f2c0000148e7d002f95f8000cbc3e88174af80005231f440ba57b00031c13f478500295e8000c6b3bf0014af20004fa1dfc006578000322142479d00295d8000c89,
0x595a7c002f9660000cac3e08174b2c00051b1f040ba595000292cfa805f2ca00019807d502e964c000a533ee818cb220006649f700be590000294cfb805f2c780019907dd02e9638000a523ee8174b1a0005331fc00c658c0003374fe005f2c580014ce7f002f9628000a663f88174b120005389fec0c658800033994e07fb,
0x4f8e05d2d400014a27db0319698000cc65281f6c0be5a5000331cfb405f2d2000198c7db02e968c000a503ed8174b440005241f480c65a100032f94907d302f9680000cbf3e9017cb3e0005249f480be59e00032fd4927d202e9674000cbe3e98174b380005241f4c0ba59b00028d8f800632cd0001958a363e0817cb32000,
0x4f8805f2dc00019607c502e96dc000cd33f3017cb6a00052e9f980be5b400032e0f9a05d2d980014ae7e103196c8000a573f0017cb6200065528d0f7e05f2d800014be7e903196bc000cd452f1fa40be5ae0003350fd205d2d680014bc7e902e96b0000cb33e3017cb5600051e9f180be5aa00032cd47a7c602e96a4000cb2,
0x4fe405d2e500014d07f302e9724000cc33eb017cb900005269f580be5c700032ecf9c05f2e300014b27e30319710000ccf3f1017cb84000667a964fc405d2e080014b67e50319700000cd052d1f940be5bf0003344fc805f2df00019a2a5b3f20174b7a0006681f940ba5bc0002968fca05d2dd80014747c403196e8000a3b,
0x4bba0006652950fbe05f2ee00019c67f602f976c000a613f5017cbb200065a28f8f9205f2ec00019687c902e975c000cb65201f2c0be5d60002904f9405f2ea800196c7cb02e9750000a643f7018cba400066d9fb80be5d10002994fdc05f2e800014d27f30319734000cde5341fcc0be5cc000337cfe405f2e580019bea69,
0x4000acb42a82f4bd60006a02b290aa0b92f50001a8285405c97a4000acb42a02e4bd00006a0ab2d0a80b72f3800159485505b9798000aa141582f4bca00055020a817a5e4000345954082b05c978c000d1741502e4bc4000550a0a81725e1000345d54282a05b9780000d1641582dcbbe00055020ac16e5de0002950fbc063,
0x5a3082d05b97ec000aa241682dcbf4000548206817a5f9000341d52281a05b97dc000d0640d82dcbec000548206c16e5f50002a9505c0b92fa000155a83705e97cc000d2255620dc1725f2000348d06c0b92f88001a46aad41b02dcbe000069120dc16e5ef0002ab106e0b72f70001a6eac142502dcbda000560212c16e5ec,
0x50860b73050001a1a82005c9824000a9741002e4c10000686aa5d0400b73038001a40aaa41a82e4c0c000690a0d01726050002aad0680b93020001a4083505b980c000aaa41a82dcc04000551a0b417a6010002a890580bd3000001a30aa241682e4bfe00068ca0b01725fe0002a8d0580b92fe8001a32aa341602dcbf8000,
0x416e61b0002b1509c0b930d0001a24a9c41382e4c30000689209c16e6170002a7104e0b730b000156083a05e9854000ab141d02e4c28000693aac50740b73098001a4c83b05b9848000d0454720641726100002ae50860bd3078001a5cab842182e4c1c000697a10817260d0002ae50840b93060001a5c84305b982c000ab8,
0x4c5400055aa0fc17a6290002ad107c0bd3140001a54ab441f82e4c4e00055aa0f817262600034a907e0b7312800156883f05b9890000a9440f02f4c460006852a5103e0b9311000152a81e05c9884000d0b54aa07816e620000342903e0b730f800152881f05b9878000d2d42002e4c3a00055ba10017261c00034b556e840,
0x4c72000561a13017263800034e558684c05b98dc000d3842682dcc6c000561213416e63500034750600b931a000154e83005c98cc000d1541402e4c6400054f20a416e6310002ac90780bd3180001a50ab241e82e4c5e000694a0f017262e0002acd0780b93168001a52ab341e02dcc5800069420f416e62b0002ac907a0b7,
0x558e85005c991c000d3d563a14016e6460002ae908a0b73228001a1ca9841182e4c880006882a6904a0b93218001a2082505b9908000a9a41282dcc8200055f212017a64000034d50900b931f800157e84805c98f8000d3555fa12016e63d00034d10920b731e000158684d05e98ec000d38561213417263a00034e50980b9,
0x56488af089995c000d9b457044ccac000592a2b8226655000366d64a8ae0889950000afb442845cca400057d221022e65100035c15f48850899940000d71442044cc9e00057da21022664e00035c55f68840889934000d704428444c9800057d221422264b0002ab90700bd325000158c85005e9924000d3d42802e4c90000,
0x55d687508b99a4000aea43a045ccd00006b0a1d022666600035855d68740889990000d6043a8444cc600057521d42226620002bfd1121173308001ae88890889980000afe4448444cbe000583a24422e65e00035f160c8910899974000d7c4488444cb6000583224422265a0002c6d14a11732c800164a8af08b9960000d9a,
0x511e11733c0001af4b04447844ccee0006bda2382266760002c1511c11333a8001af6b054470444ce80006bd223c2226730002c1111e11133900015fa88708b99c4000afc443045cce00006b92bf110e1133378001ae688608999b8000afd443044ccda0006b9abf510c1113360001ae488708899ac000afc4438444cd4000,
0x422e6890002c2d1281133438001b02b0b44a0444d0c000585225422268500035795d08730899a10000b1344e845cd040006c42c4913a1133408001b1089d0889a00000b1244e8444cfe00057821e822e67e000359d0f411333e80015e287a08999f0000d67578a1e822267b00035990f611133d00015e087b08899e4000b05,
0x4d380006b22bb90f211334d80015de8780899a64000d65577a1e022269800035910f211134b80015dc8790889a58000b1044d045cd2a0006c3a2682266940002c451341133498001b0eb1144d0444d2400058fa2a422e6910002c791521113470001ad8af6440844cd1a0006b6220422268c0002bd91021113458001614894,
0x4000b0c44b045cd540006c12c3112e1133548001b068960899aa0000b0d44b044cd4e0006c1ac3512c1113530001b048970889a94000b0c44b8444d48000587a26422e6a3000361161c8990899a88000b0f44c044cd420006c2ac3d1301113500001b088990889a7c000b0e44c8444d3c000577a1e422e69d0002bb90f0117,
0x5b1e8a20899ae4000b19451044cd700006c7ac6514411135b800163a8a708b9ad8000d9258e229c2266b5000364d14c11335a000163a8a60899acc000d9358ea2982226b2000364914e11135880016388a70889ac0000d77445044cd5e000580a2282266ae00035dd60288a0889ab4000af8441045cd5800057c220c2226ab,
0x5b948df0b59b20000b5446f85acd8e000584224822e6c600035fd12411336280016408aa08b9b10000d97455044cd86000590a2a82266c2000365d6428aa0889b04000b1544f845cd800006c52c5113e11335f80015e487d0889af8000d6a57a21fc2266bd00035a90fe11135e00015e887f0889aec000b18451045cd74000,
0x5bacb6047585b4dae0005b0a3a82da6d600037591d616b36a80016c08eb0b59b50000b7f48485c4da60006faa4202da6d20002dfd21016d3688001be89090b59b40000b7e48485acd9e0005aaa37c2e26ce0002d511bc1713668001b94b5446f85b4d980006e5a3782da6cb0002d551bc16d3650001b96b5546f05acd92000,
0x5b9ab5747005acdcc0006e623842d66e50002d591c216b372000170290a0b69b8c000b4546785c4dc40005a223382e26e100036e96888cf0b69b80000dbb46705b4dbe0005a2a3382da6de00036ed68a8ce0b59b74000dba46785acdb80005a2233c2d66db0002d651c617136d00016b08e30b59b64000b6147585c4db0000,
0x5b828d40b69bd4000b4b46a05b4de80006e0ad2d1a816b3798001b808d50b59bc8000b4a46a85acde20005afa3a42e26f00002d791d01713778001ba8b5e47485b4ddc0006ea23a42d66ed0002d791d216b37600016ae8e10b89bac000b5647005c4dd40006e62d591c216d3748001b9a8e00b69ba0000b5747005b4dce000,
0x56a08db0b59c10000b6547785c4e060005b223b82e2702000376d1dc16d38080016ca8ee0b69c00000ddb5b2a3b82d66ff0002d911de16b37f00016848cc0b89bf4000b4246685acdf80005b6a3dc2e26fb00037896d88f70b69be8000de247b85acdf20005b623dc2d66f80002d291a817137b8001b80b4a46a85b4dec000,
0x51a41713898001b7cb4846985b4e240006dfa3482da7110002d251a416d3880001b7eb4946905ace1e0006df234c2d670e0002d211a616b38680016d68f50b89c30000b6a47a05c4e160006f0a3d02da70a0002dad1e816d3848001bc2b6b47a05ace100005bca40c2e270700037196a08db0b69c18000dc646d85ace0a000,
0x51e01713910001bb8b6647885b4e420006eea3c02da7200002d9d1e016d38f8001bbab6747805ace3c0006ee23c42d671d0002d991e216b38e00016d28f30b89c6c000b6847905c4e340006ef2da11e616d38c8001bbe8f20b69c60000b6947905b4e2e0006ef23cc2d67160002da11e616b38a80016928d30b89c50000b48,
0x42da73300037a56e68fc0b59cc8000b7748085c4e620005bb24002e273000037b16ec9010b69cbc000ded48005b4e5c0005bba4002da72d00037b56ee9000b59cb0000dec48085ace560005bb24042d672a00037451c816d39480016b68e40b69ca0000dd15ada3902d67270002d491b817139300016ce8f10b89c8c000b66,
0x42da7430002d891da16b3a100016f49040b89d04000df148205b4e800005bda4102da73f00037c56f69040b59cf8000b7a48285ace7a0006f22db91f216d39e0001b848d70b59cec000b4c46b85ace740006e22d391b216d39c800169e8d80b69ce0000dc446c85ace6e0005a723642d673600037a51f816d39a00016e68fc,
0x40006061c8845d1120003020e3c22e888000180871a1174438000c0038b08ba2180005fe1c4845d10a0002fe0e1c22e88400016b066e0bd4418000b4c33105ea2080005a419782f51020002d10cb417a88000015305ae06343f8000a942d5031a1f8000548169818d0fa00027709e401287c0002d891d81713a200016c68ec,
0x48961cb44d0000d7c4490e5a2640006bc223872d13000035d11143968970001ad087e1cb44a8000d6443d0e5a2500006b021d872d1260003320fbc2e289200019887da1714488000cc03eb0b8a24000065e1f485c511e00032d0f942e288e00019607c61714468000cac3e10b8a23000060a1ca845d1160003040e4c22e88a,
0x44fe914000318c4fe91300011342e21cb45400008961170e5a29c00044905e872d14c000223818c3968a500011140121cb45200007e21170b8a28c0003ef05e85c51440001f6818c2e28a10000fac012171450000072a0bd08ba27c000393031845d13c0001c8802422e89d0000ce40c60bd44e000066e00905ea26c0006c0,
0x4000d29199a4a4000d0b199a4a00005ab199a49c000d37199a498000d27199a494000d17199a490000d07199a48c000a692a7a4880002d52a7a4840002d32a7a480000a472a7a47c000cdf16ca478000ccf16ca47400055116ca46c000ccd16ca468000cad16ca46000027b27aa45c00027927aa4580009ed27aa4540004f7,
0x47ce93d0000e24c0693c0000e1cc0693b0002becc0693a0002bacc06939000364c71a938000360c71a93700035d471a936000359471a935000181471a934000364471a93300035c471a932000358471a9310000cbcb529300000cb4b5292f0002a54b5292e0000cb4b5292d0002a84b5292c0002a44b5292b00034e466692a,
0x40007c516ca54c0007d016ca54800079827aa54400077a27aa54000076b27aa53c00079627aa53800077627aa53400076727aa53000076b13fa52800077613fa52400076713fa5200003e332ea5140003e132ea510000b5532ea50c000ded1f3a508000ddd1f3a504000dbf1f3a500000deb1f3a4fc000dcb1f3a4f8000dbb,
0x4b52967000207cb529660002128b5296500020ecb5296400020a8b52963000206cb52962000213066696100020f4666960000207c66695f00020a866695e000206c66695d0001fc8a9e95c0001f8ca9e95b0001f50a9e95a0001f14a9e9590001fc0a9e9580001f84a9e9570001f40a9e9560001f04a9e9550001f8c5b2954,
0x400005e16ca5f000000427aa5ec00000413fa5e80008f132ea5e40008d332ea5e00008de32ea5dc0008cf32ea5d80008f11f3a5d40008d31f3a5d00008de1f3a5cc0008cf1f3a5c8000897301a5c4000879301a5c0000884301a5bc000875301a5b80008971c6a5b00008791c6a5ac0008841c6a5a40008751c6a5a000084c,
0x471a99200009fc71a991000153cb52990000153c66698f0000b6466698e00013d4b5298d00009fcb5298c00013d466698b00009fc66698a00013d4a9e98900009fca9e98800013d45b298700009fc5b298600005b0cba98300005b07ce9820000448c06981000044871a98000002e0b5297f00002e066697e0000178a9e97d,
0x40005a91f3a6940003331f3a69000054f32ea68c0002d932ea68800054f1f3a6840002d91f3a6800004f532ea67c0004f51f3a67800027f1f3a6740005a9301a670000333301a66c0005a91c6a6680003331c6a66400054f301a6600002d9301a65c00054f1c6a6580002d91c6a6540004f5301a65000027f301a64c0004f5,
0x4b569bb00034a866a9ba000342866a9b900034e066a9b8000346066a9b70000b5caa29b60000b4caa29b50002920aa29b400032c05b69b300033785b69b200032f85b69b100009f49ee9b000009e49ee9af00027b89ee9ae00031905029ad000180ccba9aa0000e34cba9a90000e347ce9a800016a4cba9a70000ccccba9a6,
0x400077927ba73800078a140a734000798140a730000779140a72c0003e532fa7280003e132fa724000b7632fa720000dbe1f4a71c000dec1f4a718000dcc1f4a71400038b302a710000387302a70c000afc302a708000d841c7a704000d641c7a700000d921c7a6fc000d721c7a6f80003312d5a6f400032d2d5a6f0000aa2,
0x471e9e2000221c71e9e100020f8b569e0000207cb569df0002130b569de00020b4b569dd00020f866a9dc000207c66a9db000213066a9da00020b466a9d90001f90aa29d80001f14aa29d70001fc8aa29d60001f4caa29d50001f145b69d40001fc85b69d30001f4c5b69d20001e289ee9d10001dac9ee9d00001e609ee9cf,
0x40001101c7a7d40000b62d5a7d00000b619aa7cc00005c2a8a7c800005c16da7c400000227ba7c0000002140a7bc0008d332fa7b800090032fa7b40008e132fa7b00008f21f4a7ac0008d31f4a7a80008e11f4a7a4000898302a7a0000879302a79c0008a6302a798000887302a7940008981c7a7900008791c7a78c0008a6,
0x4c0aa0e000154471ea0c0000b6c71ea0b00013dcc0aa0a0000a04c0aa0900013dc71ea080000a0471ea070000b6cb56a05000154466aa0400013dcb56a020000a04b56a0100013dc66aa000000a0466a9ff00013dcaa29fe0000a04aa29fd00013dc5b69fc0000a045b69fb00005a8cbe9f800005a87d29f70000440c0a9f6,
0x47d6a580002350cb416a1f2a95c0008e032c05a87c6a560002338cac16a1f0a9540008df32fa95000060532fa87400038f32fa8700006051f4a86c00038f1f4a8680005ab32fa8640005ab1f4a85c0004f732fa8540004f71f4a8500002811f4a84c0005ab302a848000335302a8440005ab1c7a8400003351c7a83c000551,
0x416c32f53280010345a205b0cb54c80002d51f44eee5a22d21698b50d1653180010565ab531000110c38d530800110a38f530000110a7773038e454be00043d180022038b52f000110c5fe0880e254ba00043a17f022038752e0000c0882b3e89ddcbf85fe3001809ae0a5b0002214c0aa5a000237c7d2a59000237ceee661,
0x45b6a720001f485b2a710001f44eee55316ea9c00007c62a601705aea6f0001f48a9405c16aa9b80007c02a401705a6a6d0001f44aa2a6c00020b0666a6b0001978cac65832d1970ccc6641f7a9a80008df3e89958cb065a32e1998cc83ed534800105633553400010567772d68cdd4ce000410169816c33153300010585a4,
0x4a907d0169aa000002da16c09f4aa454953f00005b42d827a89f4aa454d53e8000eee2da16c1da8f327c53f99f40aa6a7c0000b6c67033353d80009e83322d419707cc38c35b180888054e16c29e80008e032ea9e40008e01f3a9e0000886301a9dc0002803b39de44fc27c001a9d80005503ce1f04fee54e02ea9d40007d1,
0x400038e1c40e30ff63941c30e28f42b245458000ef27763c409e551400019b153cef0334416b4595100002d416a8b445ae19caa1c00054f2d70cbd50c00019b1f446642d72d5aa1400077827aaa1000077727baa0c0002d83bb0b68fa07c02a41528a9805e02e2a080002d869c8ce05b432f3cc9530a942d2031aa04000cbd,
0x47d855135e18207245ae54b8000fa06bc3f1911d52c0003011810c145fe3040e4d52a00008b21e514c333305aa5000011643a8ccc72838b54980011be7d033105b07daa92000237ceec16c3300fad52200008b2ba9ac087554800004fc2803b31da84f80055478000aa24f55470000aa25ae19c169551a0002a896b8b46a8c,
0x40000033bb13bd54600008b0e387183861ca17fd54400027a13c89ecc89550800022c60430117f0c146082ff0e45540000457224071838e42a9e84ff611354f800022c88443aa06905660b54f0000b522db54e800022c8874530e449eea9c000045910e8a63058cd55360003ea8b6d53400008b22110e64f51c8aa60000662,
0x556c00019a87187cc65c1c618089e87c555a8000c081163011828bfc39355a0000c081163010e55566000713a21dc4a44b55880004f233500216b555e0000e33895b963f04422ab00007d016d01705b82d33bbaaac0005493bb954d5540003bb9e809e82795540000fa077702e0b5d54c0003e80188fa67c73e29f3c0baaa4,
0x400006202e017957e0000040010004abe0001f4cfc888644c8458726abd0000cd4718777443221515e60808baaf00003351c61f4cf887d13f2221910a899304aaec000335713a37c9ea44a55d000071c38c3049de510cd731c30e2071411655c8000aa076b16caae000082a7139130ef27e4225071556e00019ab89c896887,
0x49e4aca000113089444422310f088043e21d11215920001f70fc07d03e21f20f987c03ea1f62b200003941c80e3872438c1c50e18710ac70000cb066433019c0cd066c32e56300005b42d216c0b705ac2d456280004fc28013d09e04f8ac400007183941c456180002d81700b52b08000116089044158200005e02d8170ac0,
0x51c0e2756b800119ee1456b000119ce1556a80011c4e2956a00011d6e3056980011d4e315690001210e4f56880011bee2456800011bce255678000cb86563301960cbc65a3321988cccace0001820c005fc30217f8c046063052b340005a42d316a8b505a22d716b15980002a51540a9054e2a6154959600027b13d09dc4f0,
0x55d6000478b8d95d400047838dd5d2000479b8e15d000047938e55ce000469b8615cc00046938655ca00047ab8e95c800047a38ed5c600048139255c400046d38855c2000477b8d15c000047738d55be000466b8495bc000466384d5ba00047b38f55b800046ab8695b6000474b8b95b400047438bd5b2000470b8995b0000,
0x55fc0005e707155fa0005ec872d5f80005ec393838eafb000393838aafa0002f6038aaf90002ebc396af80002eb9c481c757b8001c481c557b000175c1c557a80011dae3257a000120ae4a57980011f0e3f57900011ace1d57880011b0e1f57800011fae425778001202e465770001200e4757680011cae2a57600011bae22,
0x5c5c1c558800017701c558780017601cb5870001c4e1c758680017621c75860001c4e1c55d8ac2c000bdb0e5ac28000b9e0e5ac24000e150e3ac20000b9f0e3ac1c0001c570aae7d60c0005d9872d60a0005d938a038eb040002ec838ab030002eec396b020002ee9c601c75808001c601c558000017741c557f800179e1cb,
0x4000e205d5071d64400071007156420005d507156400005df072d63e00071a871d63c0005df871d63a0000e2b8d577eb1c0002e70396b1b000384c38eb1a00038f178c1c758c8001c781c558c000178c1c558b80017481cb58b0001c361c758a800174a1c758a000038ae1b5d2ac4c000bb90e5ac48000e2e5dc071d622000,
0x566a0005e0072d66800071b871d6660005e0871d6640000e2b8dd782b310002f0c396b3000038e17841c75978001c701c559700017841c559680017441cb5960001c321c759580017461c7595000038ae195d1aca4000bc40e5aca0000e3b0e3ac9c000bc50e3ac980001c571daf1564a0007242f4838eb240002f4838ab23,
0x438ab470002e9838ab4600038797501c75a28001c3c1c55a200017501c55a18001c861c75a1000179a1c75a0800038ae435e6ad00000bd10e5acfc000e465e8071d67c000723071567a0005e80715678000715871d6760005da871d6740000e2b8ad76ab390002eb0396b38000388c38eb370002eb438eb360000715c46bad,
0x49e22815ae00004fa008279ad600004f113ead5c0004ef13ead5800027b00413c56aa00027789ed6a800013c93bc010b530002ef0396b5200038cc38eb510002ef438eb500002f50396b4f000392c38eb4e0002f5438eb4d0000715c96bd55a600017921cb5a58001c7c1c55a500017901c55a48001c38ba60e3ad20000e1c,
0x45bab6f00015345bab6e000152c5bab6d00015245bab6c000153c5b6b6b00015345b6b6a000152c5b6b6900015245b6b6800015345b2b67000152c5b2b6600015245b2b6500001885ae54d5b20000a962d75b18000a922d75b100000c454b16aad8400054916aad8000006216995256be00027a8a056bc0002798a056ba000,
0x4b4a3375c08000b463375c00000b523355bf8000b4e3355bf0000b4a3355be8000b463355be0000b5233305e2dec0005a7199ade80005a5199ade40005a3199ade00005a719882f16ee0002d28cc56ec0002d18cc56ea0002d28cbc178b74000168c65eb73000168c17832d5b900000c455316eadc400055116eadc000054f,
0x40006011c6ae4c0005ff1c6ae480005fd1c6ae440001163008e2d7200002ff8e2d71e0002fe8e2d71c00008b0e24bfeb8d00017f4712b8c0000458bfa3875c580001785af19cae280005ad19cae240005ab19cae200005a919cae1c0005a319cae180000bc2d68cdd70a0002d58cdd7080002d48cdd7060002d38cdd704000,
0x4c063955d30000c023955d28000bfa3955d20000c121161c9ae8c0006071c9ae880006051c9ae840006031c9ae800005ff1c9ae7c0001161c8981d73c0003028e4573a0003018e457380003008e457360002ff8e457340002fe8e457320003018e3d7300003008e3d72e0002ff8e3d72c0002fe8e3d72a00008b0e34c06b94,
0x577600032e8fad77400032d8fad77200032c8fad77000032b8fad76e00032f85c07d2bb6000196c7d2bb500019647d2bb4000195c7d2bb3000196c7cebb200019647cebb1000195c7cebb00000f942e065b5d78000cb23e55d700007c66590b82eb00001701f0995d7540003048e557520003038e557500003028e5574e000,
0x40006591f8af340006571f8af300006650b80fbd7960003318fbd7940003308fbd79200032f8fbd79000032e8fbd78e00032d8fbd78c00032c8fbd78a00032b8fbd7880000b80fb4cc6bc300019847dabc2000197c7dabc100019747dabc0000196c7dabbf00019647dabbe000195c7dabbd0000fac2e06615de0000cbe3eb,
0x489abe30001ac489abe2000112c3946c15f08000d7e44b5f00000d7a44b5ef8000d7644b5ef00003946bf224af740006bd224af700006bb224af6c0006b5224af680006b3224af640001ca35e911d7b00000b80fc4ccebd400019947e2bd3000198c7e2bd200019847e2bd1000197c7e2bd000019747e2bcf000196c7e2bce,
0x400055216e09ec9ee54d16aafc400055216e09ec9ee54b16aafc00002d316e09ecaa4bef0000e50c1444835f0fb8cc8bed0001118b5c3923041af06703ec3312fb000044433016b0aa42dc19b1818d743ea1c82fac0001ca226afa80006c1226afa40006bf226afa00006bd226af9c0006bb226af980006b5226af900006b3,
0x40002d72d70ce065ebfd0000b5cb5c338196aff000032f19c16acb5c2d52a9afec0002d519c16b865abfa00016b86705532d68b4c65a0b75fc8000b5c55302f96b45a6338196afe00005ae19c154c5a632d2d3afdc0005ae19c154c5a65a3196afd40002d716e0a04aa4bf400009f45b82d52a92fcc00027d16e0b4caa4bf2,
0x47286072d78cb470ec0900018287285af196980470ec080000cc46705ae16eb01c0005ae19c0cbc5bac060000ce0b5c32d16eb01400033119c0b6cb5cc040000b6c6705ae197b00c0002db19c16b865ac0200016b86702d9197b0040005ae19c0b6465ac0000016b86705a916b8cc4aa6bff00016b86702d72a7969c662bfe,
0x58280003050e50b5a3311c598058260003050e507165a919898058240001ca1828662389608800066260a1ca0e1d8200003050e50c0e3892d78cbd81e0003050e50c0a3892d78cbd81c0003050e50c0a38919796b581a0003050e50bfe5ab1c48cbd8180001978e50c143876058000c143942d7982465a1111c3b02800060a,
0x472838919bb08000060a1ca0cdc70ec1f0000cd472860a1c5b0740003351ca1828712c1c0000e5066a60a1c3b06c0003943050ccc716c1a0000e50c143331c4b0640003333050e5070ec18000182872838b3038cc4b5ec1700018287285af198980c716c1600018287286071c58cc41725ad60a8000c143942d68cc4c0638b,
0x4cc63e16168000ccc3f03058e1ccc23e16160000c143941c78ce58540001c68e50c143396148000c1439419c8e2d8500003050e506723896138000c1439419c8e1d84c0003050e50b5e391304844466ec250000e4472860a30396bc66ec24000182872838f19bb08c00038d1ca182866ec2200018287283371c5b08400060a,
0x47c2c3900019987e03e51c7b0e00006661f80f8c71ec3700019987e03e11c7b0d80006661f80f9471ac3500019987e03e31c6b0d00006661f80f8471ac3300019987e060b1c5998c7cac320000fc07166661f1b0c40003f01c599987c2c300000e247e06661f0b0bc0006661f805acc163873328f8585c0003330fc0c16387,
0x588a0003330fc07ce3936220000ccc3931f80f958860003330e4c7e03e36210000ccc3931f80f858820003330fc02d66651c88facc16c4000019987e06631c88facc16c3f00019987e03911f5982ccc2c3e00019987e03e91c8b0f40006661c88fc07cec3c0000e447e06661f2b0ec0003911f819987c6c3a0000e447e0666,
0x4c082da27b0fa0b546b819a31400003ed1f8199872ac4f0000fac7e06661cab1380006661f80fa472ac4d00019987e03e71cab1300006661f80e547cac4b00019987e03951f1b1280006661f80e547c2c49000182c7e039333285ac7da6666240000c163f01c98fb4cc666662380007263f01f5999988c0003330fc07d2393,
0x466a8861f3071cef0c5a0000cd47186b608b22188803916b822158b20004430e4510a3e762c000066a88508b0e50716c560000cd515e88f08b0e5070ec550000cd47187d34432214c101161c80e2870cc540000cd4fa6886442982022c5fe1c9b14c0002da2a813d8cbc6b81f42215056c52000237c89ac510001978aa038e,
0x4cbc8861f8b19c0006b8695237ca9e4f6443b19800044027a2211c4c3322d79ddcfcac6500011009e88847130cc8eee5a82a7319000044027a2211c4c3322d41f158c60001f8a37c66a4f5631000022c88419a8e40c14c5f0000cd47223e632e1ddd1be60b3330fc07dc16c6e5b17000065c46f99982d8dcb3320fb58b6000,
0x4b5882b05c0cdd8dc0000e385b5a5482c3339f4c71c3ef225a210b4c5af3050448c12d716c2359d5f8c6d000071c89016d69520b0cce54f46f8e3d8d80004700fa10583f00b51980cc43e01f12d5d8d600019a0cc866c338415a0d416ec6a000071c89216d6ea0fbd068c690000e30d70d2a46f953c9ec8961c731a00008e0,
0x4396c800001978ccc3f163f800066a7c53b5154c89ac7e00015280b8cac3e08b558f60003e2b2c0a982d763d000066a54e27a95498f200019a910089a6672a713d18f000019a8b658ec00040d96ad8ea0000e311349e82d82a70fbccce16b639800038c43f639000038c43d638800038c43b63800008884f735db1bc000776,
0x591e00035c13d91be33316d154071cc8d00019788946c033332240004f627a09fd910000222aebc4f89ec6438000eee9ec27a09ec010c860001ddc502c850001da8eee76613f09e04f82806420000eee7663d009f59060003bb89f8f402781401e0d90400046f11007186023bb93d0f8a5a8640800103444c3b51f95c4844a,
0x488054e16c0fc0cccbcc64c8000eee54e16cb260000e261f8199979860364b800088abaf13e16a0b5482b64b00011be3e64429968cc06621f10f80cc817164a0000d6c4f42200f98cb85a8199154510cc920001e1d1be8ee3bca380f88602333b728fa666233019907c038f64800007d03e63311980cc83e01f819687c4171,
0x42e0ca50000f987d03f01f00f887c83ea330b29000038d0b638948907f227b328c0003e61f40fc105816a6e60f807c43e40b899891c0ca20000e3466aca10000e3519c8e046fb6e8cb46580b619807d4b5465000008808ce3e0111089443a21e10f8890b9f64f00009ec38d303199d036c9d0001ae593800047016a06644f4,
0x40004f632f0b68b545501c6b2cc0008852251b00cbecb200020d4b56cb10000e34eec7813cc800d9600001c6a0ad09a32d05c93dd95e0001c6a0acb46caa0000e349ee60a42696b8b585a62d132a400038d3052134b4433005eb2a00005a827b9f4105684d05bb29c00038d1f81999c8cca60000e34cca3e846f8fb4c1016c,
0x489665c3331968cc86603310f8d97600032f1970cccdbf1f719907d06603310f807c4cba0000fc07cc3ee1f40fb07c03e232bb2e400065e32e1998cb466433019887dacb80001978c1665c33336fc7dc6641f41980726cb70001af8c0844830119907dc60a65b0000cbc66632e1968cc83ef65a800071838e19aa0a8c06cb4,
0x4b5cd196620000b540bc2d11690b5c5a619bb30c0006bf40f1af038c1cb6610000cbc65c33336fccc63343050e309ee3941c598099820001f71828728664416a0f8d7ccc00000fb8f8a60a27b8e5071660240f199105a600360b89d97e00032f1970ccc3e63318b60a9c2da2a80fa07c2cbe0001add97a000220b2f000065e,
0x4c0accf0000cb49ec55016d19787d08796670000a98cac02e1f045aeccd00020b0d7e1c43bc91199980002d6954c5b00b71968b68b5ccca000389888e1cb664800067033219b0cb0660ac26640000b5a84d3cc8cdd98e00041a9689a400b6196b3180005ad3bc20b066ecc50000cd0b5483f3bc02e465832e05e0ce0b445a4,
0x4ef04460e207199ae00071305a90f4dca32d1af87cacd600023802d48781c78f8d9aa0004701808d7c82d22405a8cc860a66a00011c0dca1969980cc482d0b519959a60004701af905a4480b51828728664669000065a2801c61808cb855316c0f999a2cd100020b42d48e03320fbd9a000035f2364cce16a2242091056664,
0x44f87983b300259c80003bb0010f1e27b6710000fa454f67080010585a9670000110c6c10e21de038ccdf000223838c6c0225b37800065c1c395447d86bc304372d9ba0003c41dd89eecdc0001dd84facdb0001114ed47663b613d0eeecda0001114ed47663bb89f8f4227c66c8000ed476627a1ddcf40cd800023810e8448,
0x470ed1c00022511348851c5b46c000885443a25070ed1400022511341101c5b44000044622510e887843e0e591111c0d0c0001808c0860a1cab4280008842fe044070ed080000f991e01700b5997d9f60001f30fa07e06563311990cb46601f105c59d40001f3182c71e1c53338fc08926623300f88b440b6196b3a400027e,
0x510ed3e00016a86683322d40b5c65c33019b16b9a7800019a0cc85ae32e1980cd8b5c33869d8000b547d13c48ccda740003bb3419a14d38697b444b5ad3300005b110883f19a15389e833269900002d88842a713d1058d3100038948986c00e3072da60000712872c88ed2f000072dc6c44769680005b2d2c00021d111e116,
0x5a9e0001f8a21087443c21f112872854f2232ebc38ad4e00005b07e28840e3353400016c1c618091be38e3bb95389e85aa2d43520000baf2229e2c9ead470000fc51081c527b153da8c0001f8913038a44a27b0b68f885a82a81f9105460b2d5351400084d2d51e64b505ae19bb5040003f14531110d744f716e1548b58336,
0x4a9e44619ab57000054f14013d8f327793c41dd9ab20002a796adaae000415a080b4c3316aa800105682c2d20cbdaa800040d168909a32d6a98000a9e3342d1b54800054f19a16a8eec82b41620690405a42d316b107e5a26a88000a9e77819a16a905682c40d2081a2cd50000153cef03342d520b10405a205b16b86585a6,
0x4aa4d720001f18fa07f316bb5c000027e1401d984f84ee004b5b800027e1401e20eec27c00213bdada0002a713d45b6d6900019902d46025d83898c1482d6b400000064f56b380007e28840e3953dacc0002d120a9034d17196b58c00082c68c969065ed61000153c6685ac2d7358000044c5df2e89780bd421d10f087c44a,
0x42d68e06c70001c4882a35f1125b140000e21f4cd784476c4800022c38e1c60e50f1288644b0e187143920883618000116442a0f5054896305b6140002da0e5953888ed83000072c88ad8200005b071860246f8e38a9c33727a35d800011644221d4c165a96ba0000a9c2da27b9f00f8c7e23e81fcdae60002a70b689ee2d6,
0x45007c13e29f7c9eada10001810fc211130120b0ed48941c7b67c00065e0e3999912ad9e00019791c07d3442221911c6660e336680008864470718896d9800005a8fa64f6416a215b2c0000b605c42d6d9500005c42d63ef6c980002e2b496df0fadb240000b8ad25b7c3ed6c880002e216b470b64000016c1f8b63c0003f1,
0x49ea2d616e1549b5c00030116ad10c3956d680009ea38e4431f4510ad703000e20fde8a21c30e51b5800027a8e38fa28856b818007103861ca2be9b5600027aa3808941c60e5b6a800016c0b88fb56ae779302071db520000b605a8fa64f630215389e838e2d536a00007d13c48ccdb460003bc93d0f3a0036d100000c47d3,
0x56ec4f616d1540b54334443b6fc00044d1f2b6f4000d393cc96b10983376db80011c238e30216a86684f56da80006643e632e0fa07e03ec5aa2dd87c838c30116adb68000469a4002e07f33e20fb5b660002d593d4fa05ae6d9000038c4440e596ad10cdb100020a887443c21f1110ff444a0e2b6c000078a0e31115b5e000,
0x48901c66e680007cc44d33385acaa2dcc00021e4f88d643040e4db960001f319707186022a8a07db940001f319707186022a8a0b1b920001f31134cce3ee42693d0aa23ec0b6b72000044d3339fcc7d816d2d7b718000b7622693d09ec2da2a83710000b762268fb90343ec1f53704000b7622693d85b45502d50cd1b80000,
0x4c0460a3020fbd05a88635d21d515e88f5d7a21513282b16d153dbc00003011828c0888643a9f00ef07661c8b7780006be22423cd1c039430520b507c6646ee00011e68e0416a0f82e06656ed8000a9c2da27b9f74aa4dda000112c396dd900020b43886be224b73c0006bc3f91e24898e462251121b9c00035e113038844a,
0x4a9cde80001548aa054816b9fc1bce0003011828c081162ff1820722de60000fa07cc3ee1f81958cb466232c19802e2de50000e5071838e3fd9e8470c38859237900005aa3f19e24666de30001810a9c65e19a16a87d038e27ab78800060230518108906be1f7a38105a16b4431ae90ea8af447871510a89927a0cc9bc2000,
0x4a9e4485d29111bdc0003f2112087443c22510f88881c56f680006685aa16b9fc4a9e82c19c0cd816c8206f600006685aa16b953c67033605b2080b5cdeb0000cd0fe23323e99f1d05833819b20806585af6f500007d03e61f81990cac6603311960cb41716f480009e84442a9154110854816b9129760ba221d10f889816c,
0x4fa276b199b7fc00038f27a38996ac60a41fad547d6dfe0000cd06703360e311286647d322202dd760dfb0000e3c9e860a0e385a8cca82d6fc800088a38f3bb37dc00088427a3898f8a82c6fb0000c0438c2a713d07cc65c40fb7d400028013f09f0ed400800193c5be80002228e3ca9edf300013d89e87a113eb7bc00038f,
0x4fe67773e8154dc2e0001f419786684f62d5181071c2da2a838580003323010e30cb84f42d40f98a9ce1500010f089844422310f887444a22438500002da16e0b485a82d67098000b547f32d4168909a339706000110882d222237888c1c7703800105a0b82d30cc5c060001c793d02d46644700f802da8d430538000005aa,
0x400038c2a7a37c71c4f644b34a9c42000443953c9ec8df6953880000e2627a16a11083323bb9539c3e00019913d11085a87131f15c3c0004430e3022c335442b5c0722e1d0000fa0cbc4f616d221505655070e00000b82da2a61528a907763e81f000bce1b00034e46702da1979e645a454a2a6018dc340003b50b68f327c5,
0x465ae2a00002dcaa62da2d696b865ae290001978cb83e81f31998a9c2da2a8198c7c2e28000111089443e21e10e973e7c02242339c4e0003330fc11c04f42d40cc979854e71300009e83e632e2218aa25a819938940004f616d0e38aa08df199b8900005a81c613d0eee6023e2a379c460000e313d07de54e33385ac89ae22,
0x5c900001f40f987e03e01f10f90cb2e470000fad1bedcb330b9080003e81f30fc07c03e21f7195dc7e00032f1970ccc6583320fbdc7a0001c79999c4ee390000e3ccb84483051af8ccc82c6e6b8cc0003e81f30fc11c03e01f10f9105816c33137302d4e310000e3c6641c722482dcd82e2c000180850038c66899707cc553,
0x43881c67370000fa47c027a8e3cf8c7db72f00005b47d23e01f18ecc76d3ed952997ecb32a40b59cb80000b68fb5ba81c72239f69cb400016d1f48f802d62a515205b805c72c000071e4f52a51549cae0001c793d45accbc72b00005b44f513e9535caa0003e31f44fba2d772a000071e54f7290000a9e8e00b637351be3ed,
0x4ef22dc3f30b580b854a74200005b47d116e1f6c5ac05d741800071e82d47005ac9eae820000e3cef254c3e91f445aee810000e3c9ea7d23e89f05d000001c78f98cb83f00b60fa91bedcb1f10f90cc8e7e0000e3d05a8e00b58fadcf60003bb93d0f4227b73c0000eee4f400209e5cee0001c7a0b51c016d738800071e8e0,
0x5ae060a08b3a7400038e3020e487201161c30e315f6e9b0000e387243901c30e50718afb74b000000677627b0b6dd220000018015d2000000293ddd1a0001c719787d060416d0e447265aa19a1f4dd180001c7224511288f440a1f510a77602e8b58222e8b0000e3c2d61c5744000071e82d47005ac7dae870000e3cfa27d2,
0x49e877627b9e007186021f6baa000038e44c8e30c06ea70000f98cb84f427b8e30fd23322a7154c5a42d43013a980007d165e15285aaea50001f6d98c54802e0b4dd480000b587148966670019dd89ecea30001af90544483320fb8c06ea20000b68fca54f750800071cdcb32e1af111e89944295442203ec3f18e48f14390,
0x510a38c1c90e4022c11175a0000eec77a415a0fd09a3323ea9f4cfc85a219c20b0b5eeb10000f98cb84f427b8e30c0483f1991548a9cead0001ae8eec4441f51980ef482b2a918187202dc3ea9f4d0585af75580007cc65c27a1dd8f163341400e30c0483f199154dd540003bb13dcfa205d75480016aab615afadb56d23e6,
0x4cc482a76800007cc65c2a70e30c044f42d5bb2c00038e447a215ae038c3bcb5e8fa68861c40e50226ec50001dd90868252d51f8c666ec10000f98cb84f43e80e30c042db7600000eec7783cc8b68f1c7d03f91fa4f8055375e0000fa205c65e15305aeeba0001dd8f323342d520ad06a84d199153c5ae5ae75b000071c88f,
0x512288f457a2647187823d0a0ad0aa7d33f21fed05a886305bb8c00038e442a24511e8991c61e08fa67e4443044822cee20001ddcb547e3199bb80000b7f3bb93d04fc27c5a40faddbe0000e28e387cc65c225221471860227b1f44eeceda0001978cb065a32e05c0cac6661f7bb4c00065e1f4372d6aa17032b0f80ccc3ec,
0x5ac0d706c83648a9cd8927b9e38c12eef0000fa16aa3e61f00fc0c085fc2ff1801ae0d922a718087d42db774800071c885448a23d13238c3c11f4cfc888630535c0c1038608b3b9800038e442a24511e8af44c8e30eec7823d09f4cfc87fb44318290e8d717728000c086023e9a218c148742ff1800c0c113772000071c885,
0x49ec7762a7a210cbc82b78300016aa3ea1f30fc0cbef05000153cc0a60a1c48cbde040000e22211c4844b7808000a9e33522611288744460e3bbf40001c435f20d1c5c44977e000038854f19a9130894baf77d80002d61c577c80007cc65c2a70e30c042db779800038a38e5aa8f987c044a1f8221471860227b1dd9de4000,
0x5e240003011810fe68a730517f8726f10000071071860232e13d110a3e62a89af07d86623f1a0ac896f0f0000e3071c7d23e21f00fc687444322587143940880e18c12f0e0001808c0855135e0fb0cc45ae30535c5e1a000442954505a6bc1f619890568862d7182de1800032e13d07cc55144316bde160000b5999c7183e8,
0x5e3e0000e20e30c04b5527b1ddd10adcb46fa0ade3c0003bb91309e827e41689f08944460e3bc740003e827b2214cbc82b2a7bc7000016b3338e30c04b5527b1dd9e360001c618096aa4f627a15387cc65e19a20acaa038e78c80007186023bb2214fe67c43cc229d10c60a6b80e18c12f130000e30eec8856b80e18724116,
0x48947d119abca400044c3bc912888c8410e3bca00002da2a40b70a942d6031bc9c0001c41c618087d04f63bba214cbc82a3320fb8d7c54e16d13d4896f260001ddcb5054e16d13d4fa0335792800038838c3010fa09ec777442997889882a3320fb8d7c54f791000071888519aa219ae06061c8bc8000054f4431821132393,
0x488af3600018085b46045d82e9178838f5ddaee4c143383e8b46466254a223bcd40007772d51f44666f3400005accce38c1f413d8eee8de225197905654f799000038844c35f15385b478a2250719e560000b5ad549ec28044299787cc44c1f815385b44f52250b585b883d2a4152838ef2a0000710eee8df2d415385b44f5,
0x49ea1c619abd2000016b3339ddca9c2da27a871c88e7d1302bd1800016b5aa9ddc7e03e61990fb85b44f50e3911cfa23342d5bd140005a83b51f4866af440001ddca9c2da2a813d4fa47c63e01f74fb67d179f8000eee2da27a9f48f807db3e88b585b8f3e00020dd0400b6198bce800082c41b82d865ef390001ddc38e4f4,
0x471c82b4428e28bfc5fc0890e4111e3927a8000071838e442844872088f1c90459e9e0001c60e387145fe2fe0e4072439408bbd3800077819a1dd87d454f2221ae8cc082d3030e4066cf4d0001dd910a6060890e45e980000e213dd05654f0e39af97864497a580002d66670e3912d784f4a0000710eeee2422516a0a9c2da,
0x40004f71f520aca9e1c744b198110a82c3033d640004f7415953d0585ae7ac00009ee8964429818722f5700005accce1c7225a239eaa0001c61808ef03341c71810eec7891f5153c38e8744432258cc08851c50e4905a60a7aa00007184f7415a21910a38a1c920b511e60b7a90000fa27d33f222191328851c9bd4400038c,
0x51be8860e33dac00038c27ba2142243904538e4822cf6900022142246083e80e4ded00001c61808cb84f71f515387cc66035d18187204443e91f00fa2f670000e30c0465c19a1e249e854e4428f98c1611244c8e4cfa2f650000e3071c60a1ca0e4872038a19bbd8400038c1c7221d10882d2ff1800c0c1122fe1820220f5d,
0x5efe0000e20b6905654e2260719ef20001c618089ee8854431828fa03924538e1822cf760000e30c0465c19a13d0a9c3e63050e5066c3877ba80002d66671c613dd10a8860e38e50720392225bdd000038c30113dd10a8863051f40722f710001808c088853051f44726f6f00013dc0b85a91989f48f805537b68000388778,
0x4a9e3f047023382daf8a00018089ee54f442a218c143917c480002d63e21f20fa0ef076a19a1e24f003ea1f7153cfc86be1f820b038e44919bbe1c00016b1c618096aa4f71990fb8a9e66035d1af87e082c0e39124c0c39019b3e18000776442b5c0c0c3917c28000f127d3226112110e1c77c180003882da2a711291c01c6,
0x466865e2260fc0b544f61f6071c894b562240fb9f340002a71de05b6f980000fa071c60419a1978b544f63edbe5c0001c43018e2d0567d035e0fb0cc4b9e224be540003e844299790564f63e8be5000016b1f3be4800078941523788944460e3be400003342d50cc8b502d719b18287286071c3be2c0003e21f20fa07d43ee,
0x466c338196168df4a0003018e2d05682c3e89f68fc68352d7be900004f73e88b5caa6fa2000153973cbb05d22f009ee05c223be8400005c3e31f005aefa000007111be82b0e33e780003e81c7181066865e2d513d8fc42da7ce00007d038e13f13d0a9c60419a1978b544f60e3af0c88af9b00005ad6aa38e13f13d0a9c604,
0x466c3385ab13d87d8cb616e0a01a522d51983481a200b77d780007d038e3020cd0cbc5aa27b1f45f5a0001990cd066c33841e16adf580000b58f887c83e83018e2c7e082b5cf2e916ac4f73301ae87d4444224bea800033219a20ad03482019b0ce065c0b67d4800105682c40d0cbdf4e00040d208016c3317d30000664334,
0x505633240d208065c33641a8ce1f700000b5999c718b557db80006643344150cd867082c40d208016cfb500020b10340b6196bed00003902a70cc8b503344150cd86706ba416207907883f27b9818cc03ea2221f4416efb30000e4066c6ba27b9818cc03ea2221f44b582d77d900002d6b5513f13d06643341f80fb8d7c449,
0x511e88643c22587143941c8bf480003e61c61970c0482b416206904081e41c1f41f9a00030118287228a20881fbc22cfc60001e509eafc40000e307143942ff0e38bf88960880e4070c3927e080002d666727b16a866865e3e8a3a5f780004478e3df7600027b20ad05855032f0b687d060b7dd00010565a83e88ce5f72000,
0x4c044484158fb8d7c4f7443373111e8851c50e4905aff7000199c89082b27b2ec175e43a21f1130cbc4442a7bfc80001c75d79115fe20001f30e30cb882b27b0cc8fa02da32f1ddd10a8864478e2913260b0890fa1fda0000e39ddc88afec00005accce38c3011125fae00019a1dd905454f05e206da2efd60000e309ee7d3,
0x47d81c732f181071c3e22238cd07d100f0000e30c0482a2a70b689ea7d1442a218728874451223c71489919ac028000602302221905839580480007187773e8a21510c38a19a9f4c22c3866b840180007d1442a21866a7d31c9c0140004f63e8997910a3e8416c00c0007783cc8b68ecc7d03e08170b523312a9bffc00038c,
0x60700000e39f408944485d7c0c80006046c1364866838e32f0fa09ec5aa304c0bc00033419920f0b5633881600003888ce70c38d838d02900016a0b545ae19cc09c00082a19a1dd8a9e82d40db45e0340003011e291448993f78458c1439180a80002d660227aa380fa46041c7c04800016b1f00fc06644f616d13d47d47d1,
0x4cbc82a1f4372d6aa1703310fb07c104a0000e3112c60582380002d64f646723806645a830116a8cbc38c46f99907dc8864421dda0880001f32e79760ba419916a0cb86023e88e31776bb9223c1000004f62d51978fa23341f4182866e38e81f00002d68f032fc0ec00083c19916ae0740000b5999e0720001c69f40b54339,
0x471077683880009ec27e27a0a00ef079c13e00160c80000b5871c7df0610001998cb865e0b81960cb43ef82f800071838e1ca0e4872088543a225911e38a2ff17f20b60001c793d4a987c516bc1540003343e88cc905833819b1f4c16c32e3e016be0a60000b5912609e0000b5912438f04e00005ac8924f682600002d63f0,
0x471c874443181110a38a3050b58ecc7773bc8b7070ccbf4478188723080000225071838e43a22191348966b80e4866a39430317f910b0790001998cb87d146f9960cb46641f6c1dc00060243c1810f8860a1c9c1c80006021c621d110c89645522147144f43f18b58fa47c402e8a004fc7c04478e51112891440a1f4c14386,
0x614c00030118110568851cac27400016b0e393da1300003332f311c03f01c6c25400016b0e3a0a8c0860a712c22c0005a81c60e38d788861c50fb07245aa3311688b485a66859de470c38819c0e4488c54f84380002d61c71f40fb07270850000f98cb86024150e30fa238e44b221472860b1c30e20b5708400018087187d1,
0x47283901c90e2910a3eb85f80002d61c7225a0acfa23ed85f000071877643a0e4910a1162fe35c216c0000b5871c89660a3e88e461680000b5871c89682b305c2cc00066632e1978cc01703320fb616000027b9fcc6670ad00005ac38e60b3e8237e1580003eb153e1500001c60e390e888644b17f87248851c50e4072888f,
0x47da17186c0000cbf0d60000fa61aa0000b5c3500001cb223c34c0008941c61de071c8861c90e50714117867000071838e3bb1d990e88964150e510588851c50e48c170cb000225071838e4430e507203921c5045e1840001f30fc07dc3e81f60f807d4b55860800112838c1c722187283901c90e282270c000005ac38e44b,
0x510c89444b0e2871c7891ca0e4822710700023807e0dcc1f00f907de16c8828000c084f61c71f4505b0fe00023807e0dcc1f00f91b948df41519887d877933020b21f400046936f87d617187a0001b948df3e819887db0f30002218c0888527b0e4ca9f0e8000071cc04dcc30520b61ca0004781e24cc03eb87180011a4dbe,
0x49ec6671f693d22620000e3912e25c0003bc0cd0b540bc416953da2d127000071c7e06663c48fb02db125000071cccc3ed41685b62460000e38fc0ccc4f42a720b22440000e38fb4a9f11c000071c7e06661f61de42db119000071cc0866627b0cc8b5038e1f69da85b416d88b80007cc3f03330fb07c03ee1f20e4e218000,
0x4d7482c1ca111111e8851c920a8c163881c516be2d40002a79e646687893b620b0c16d282d602e0c0f169000153ccc03ee27b8fa8d7482c35f111089088f442b75505716800015385b44f542416a866b13b00023807186022a713d1059139000071c9ec6671f68e282da38e89980011c04f616d05b4fc4604416c4c80001c7,
0x510c82b2d7a214c1488f448b5ca2fc0002a793dd10c3382d78e50c143901c935c8714afc8be0000a9e4f7416a2190568853058e4911f17a000153c7d84f6443198838a44b8ba8000a9e6671f613d90584498b98000fc8776225112038b16f000199c2da1c5225a1d62d80002a793dcc165ae19b181e2d60002a799809ee3ea,
0x4cc01711f7462c0003e63300fc0cc866232b19687c41718c500007cc3e03321988cb43f03300f882e318900019611c03e38c40000cac8ce1f0c61c0001c40e546180004f53020cd0a9c38e2d546140007d327b20b510b1840001f4c9e85aa0b61810a9c4f61c7460c00016c0b8460800044a0e591111c04468c08000a9e4f7,
0x632a0001f60fb87d43f01f10f987c03e48ca00006643e632e0fb07e03e430116ac718b545bb464c0006bc224112838844c8c9000089466636046440001cb2263894d811900001128888448223113231e00032e1998cac65a32c1980cc86628c700010544442250714ff518d00019687ca8d48c600007cc6621f81958cb4658,
0x4cac6641f7c6800004440e596ad10d19f0001b0089688e8cf0000cb83e633315385b45501f0998e33a0003330fc63380002241f908881c5225466c0002da2a813d90568858cd00009ec5aa16d0e34aa11990000e385b45aa2a813d86686048cc000067044a3e991106643345d80cd816f1970001120c046be33220b4c148e0,
0x5b246042fe17f8c00d702a70f80c043ea16dc6a400065832d1970cac6660b80fbe3500001f30fc07c03e21f2196634e0001f30fc07c43ee1f0195e34c00032e1998cb06641f7c6940003e61f10fc07c83e01f519863480003c511163460004169989b94660470199465b1a20001968cb86663320fbe3420003331968cb065c,
0x46686048d98000b5438e27b1f6c6686048d900009ec7d1415a2163620002a78fa87e03e24700fb82da8ce1f246c000054e16d113038882b8d7800038844a19a96a0a9c2da27ab890eef1ad0001af85b454e226071089478a8d60000a9e4f6415a2163560001c61808a9cb5519a0f98aa038e27a13d90571aa0002d547cc3f0,
0x4cc91bc00013d8b547d119a0e38c143378dd8000c08d821c70cd0b544f66c918263740000e2386119ce368dc8000fa24f6416a2163700001f30e30cb882b27b0cc8fa02da1c5221510c1123bb982d11e8998db80010584f616d154105660b8db0000b544f61c71f446686048da800038882b46fc6d000038e3f116a85b44f6,
0x514e8744430e5072481e41a2130c171d3000153c9ee82c224c7480007e43bb112110ee270e2c74000054f27ba0b510c88f442a245132874305c73400054f27ba0b48921cb8e58000b480b640f0cbe390000301181106a88f1cac70c00078044798182243918e080007cc3ee1f60fa87e03e05aac6f400066632e19807da170,
0x644400041593d87187d13ed8cc8b5e3381960e3a440000416b460b4432d90f800038a4f65d811164360003021f4910c60a1c9c85c00054f90a000115e11043d0e2e41200033307151091df000153ccce1c5416c76800054f33385b63b00002a79dd8f4282c442a2bd0e88861ca0e4905460b8ea8000a9e7803d0a0b111e8af,
0x646400071285b4cce44b443c8b80008853e81dd871839408817f0c006082ff181822522d000071505682d1f7221488c4441c619987283e791480011e616d1f70f98cbb22700020ac9ec6041c71f40b5e38c1f31808cb9226000071505616d27b20b47df2250001f48fa27db3bb8e3c9eb2240001f48fa27db2d713d467032d,
0x400066632e05c0cc83ed91e800038a82b27a1dd87186021f31970fc644991d80007dc6661f319707c41703320e4e47400030119706684f41f30e5071860a1c3c8dc0008853bb0e307283921c435c0c003901c348d80003341c713d07186021ca0f98cb860a1c90e20bfb23300020ad05a8853e91f40eec38c1ca044110c60b,
0x45ab259000071505616d27b20b47cc60519b0e246644f5223c9440001c50b68fb96aa3f01f31de47c04475d8c9400001c541585b49ec82d1c70f98c0924f000071505616d27b20b4eed24e00007150564f64168e30c0444a32e1dd871c604926000038a82b0b693d905a885925800110a7da1c6180911e60a1c90e18223248,
0x64dc00047985b505838c30113d07cd26d0000cd06647761970cb0670aa193100009ea2da3e80b585a82dc92f8000eee77913e9f48fa02d592f00009ea55016d1f48fb67fb3e8c9740001c50b6ad547e03e627a95405b43e01f7111e4b80002a81ddca987d116ec96c0004f516d1f44fb67d216a0b585b925a0001f44ff67d2,
0x42da7d1416cad00001c5415cac80001c56e5180e55e00046f85b07dc3e21f21f41b972ad00013dcfa055294f00009eedba6f537b1bc67d0331ca6c0007783e9154c5bb29800013dcfa405c2a94a3c0008f30b693d071833230116a07cd27c00007149ee38c1991808fa67d1223c9e800066632b1960cb4dbe6f61970cc82db,
0x465e548225cb0c00038c1c71de514e8861ca22587243860883648bfc5fc089cb0400038c4429e2911e8991c9044822d2bd0000714c0438c0b69f45058777442999c66b2bb000221466a8af1ca0e2e5720000e293d8c0438c0b69f44eed2b80000714c0438c3e8a0b1bd83ee44221d11027d23020cd656e0000e293d8c0438c,
0x10000714c0438c0b69f450588853339e285b85ab]

def bankw : List Nat := bankw_0

noncomputable def bank : List (List Nat) := decodeF (unpack 13 bankw)

def pick (b : Nat) (ys : List (List Nat)) : List (List Nat) :=
  match ys with
  | [] => []
  | y :: zs => Bool.rec (pick (Nat.shiftRight b 1) zs) (y :: pick (Nat.shiftRight b 1) zs) (Nat.beq (Nat.land b 1) 1)

noncomputable def c_B1 : List (List Nat) := pick 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff bank

noncomputable def c_B2 : List (List Nat) := pick 0x3fffffffffffffffbffdffffbfffffbffffffffffffffffffffffffffcffffffffffffffffefffcffffffffff7ffff1ffffffffffeffffffffffffffffffffffffbffffff7fffdfffffffffefffffffbffffffffffffffffffbffffffffebfd7efcfefffffffff8ffffffffffff07fffffffdfffffefffffffffffffffffffffffffbfffff7fff7eeffdffbfffbffffffdfffffffffffffffffffffffffffffbf7ffffff7ffff7ffffffff7bfbfffbeffffffffff3fdfefbfff9ffffff77fffffeffffdffffff5fffffffffffffffef7fdfffffffffdfffdffffdfffeffffffffffffffffffffffff7ffffff7fff7fffffbbffffffffff7fff7effffffffffffbfebfffeffffffffffffffff7feffffffffffffbfffffffefd7fdfffff5fffffffeffefffffffdffffffffbfffff7febfffffffffffffdbfff9bfffdfffffffcffffff5fff bank

noncomputable def c_B3 : List (List Nat) := pick 0x7fffffffffffffffffffffffffcfb7ffffffffeeffbffdffffb5fedf3fdfbffffffffffffffffffffffcfff0fc1ffc237fffefffcffffffffff7bfbf1ff17fbffff2fff7ffffdfdefdfffdbfbbdfbffffff6eb7db73fdffff6fffffffb9dffbfffffffffffffbffffffffebfd7efcfefffffff7d8bdfffffffff706e8ff6dc1fffdfeffbfeffffbeff7ffff7ff3fbfbfffff7f1f5ecff5ff9fffbfff7ff9ffffffffffbffff8ff7ffffbffffd3f7ffffff77fff67ebdfef37ad3efdbe7dffffffff23dfefbfdf9ffffff77fffffeffffdffffff5fffffffffffffffef7f8fffffffffdfffdfffbdfffeffffeffeffffffffffff7ff77ffffff7fed7fbffbbbefffffffef7fef3effdf6ffbf6ca9fe9bedeaabfffffffff3f2f0fe7fbfefefdfff9fbf71ffafd7fdfffff5bffffdfeffefff7fffdffffbeffafffff7febff7ffafbfffffdaffe1b77fdfffa3d7cebe9fb5bdf bank

noncomputable def c_B4 : List (List Nat) := pick 0x3fffffffffffffffffafd7bfffffffffffdffffff7ffcfb5effbf7d66cff84fdfffa31769f2fdd0fbebffffffffffffffffffcfff0fc1ffc237fffefffcfffeffffff7bfbf1fc17fbbfff2fff7ffffdfdefdfffdbfbbdfbfeefff6e25da73fdf9176fffffff99d3fbfdfffffffffffbfdffffbfebfd7efcfefffffff7d8bdfffffffff706e8ff6dc1fffdfeffbfeffffbeff7ffbf7ff3fbfbfffdb7f1f5ecff5fb9fffbfff2ff9fffbbfffffbfefe0fe7ffffbffffd3f7ffbfff737ff67ebdfe333a92a3d9e7dedfbff7f23dfefbfdf9ffffff77ffffd65fffdffffff5fffffffffffffdfef5f8fffffffffdfffdfffb5dffefbffef6eeeffffff6fe77ff77fffdfb6fed7fbff9bb8f7fb67fef7def3effdf6ffbf6ca9fe9bedeaabfffffdfff3f2f0fe7fbfefeedff79fbf71ffafd7fdfffdf1bffffdfeefeeff7f7fdffff3a7faffffa3b2bff7ff8f3fefffdaffe1b77fd99f23d78e3a97b5b5f bank

noncomputable def c_B5 : List (List Nat) := pick 0xfffffffffffffffdfbbffafffffffbffadd7bfbfffffffffdfffffe77fc7b1effbf7566cff84fd7efa31769f2fdd0fbebffffffffffffffffffcbfd0fc1ffc233f7fefffcfffefffff77bfbf1fc17fbbfff2fff7ffffdfdefdfffdbfbbdfbfeefff6e25da73fdf9076fffffff19d3f9fdff7ffffffff9fdffffbfebfd7efcfebffffff7d8bdfffffffef706e8ff6dc1ffedfeefbfeffffbefd7ffbf7ff3dbfbfffdb7f1f5ecff5fb9fbfbfff2ff9fffbbfffffbfefe0fe7ffffbffffd3f7ffbfff317ff67ebdee333a92a3d9e7dedf8ff7f23dfefafdf9ffffff77ffffd65fffdffffff57fffffffeffffdfef5f8fefffffffdffdd7ffb5dffefbffef6eeefffff86fe77ff77fffdfb4bed7fbff9bb8f7fb67fef3def3effdf6ffbf6ca9fe9bedeaaaff9ffdffb3f2f0fe7fbfefeedff79fbf71ffafd7f9fffdf1befd7dbcefeeff7b7fdffff3a7faffffa3b2bfe7ff8f3fefffdaffe1b77fd99f23d78e3a97b5b5f bank

noncomputable def c_B6 : List (List Nat) := pick 0xffffffffffffffffffffff3dd7fefff7ffbffdfaaffaffffbe7b7fadd79fafffffffdedbffdee77e87b0affbd6566cfd84fd7efa3176972fdd0fbebfffffffffe77faffffcbdd0fc1fcc233f7defffcfffeffdff7717bf1fc15fbbfff2fff7fbbfdfdefdbffdbfbadfbfeefef6e21da637df9076ffdbfbf19d3f9fdfd7ffffffff9fdfffdbfebfd7efcfebffffff7d8bdfffffefef706e8f761c1ffed7eefbfeffffb4fd7afbb7ff3dbfa7ffdb2f1e5ecdf5fb9eb7bdff2ff9f6fbbfffff2fa7e0f67ffefbff7f93f7fabbf5316fe67cbdea333292a3d9e7dedf8ff7f21dfefafdf9ffffff77ffffd65fffdffffff47fffffebebfff5fef5e0feffbffffdffdd7ffa5dffef9bfe76ecefffff867e77ff75fffd7b0b4d7bbff9ab8f7fb637ef2def3ededf6eb9f64a9fe9bedeaaaff8bfdffb3f2f0fe7fbfafeecff79fbf71ffafd7d9fffdf186dc74bcafee9f784b5ffff1a77afff7a332bde37f8f3fe68fdaefc1b71f989f00d78e3a97b5b5f bank

noncomputable def c_B7 : List (List Nat) := pick 0x7fffffff7ef3a7feefcddfff7f97ed3dd7fceff7efbffdbaabf8bffeae737fadd79fa7e7ffffdedbf7cee73e87b08febd6566cfd84fd6efa3176970edd0ab8bfffffffffe77faffffcbdd0fc1ecc233f7defffc7ffeffdfe7717bf1ec15bbafff0fff7fbbddfdefdbffdbfbadfbfeefef6e21d8627df9076ffdbfbf1993f9fdfd19fffffff8bdfffdbfebbd7efcfebfdff7f7d8bdfffbfefeb706e8f761c1bfed7ae6bbefcffb0ed72db17ff3dbfa7ffdb2f1e5ecd45fb9eb735ef2ff9f6fbafee7f2fa7e0f67deefbff7e93f7f2b3f5316fe25c9dea333292a3d9e7dedf8ff5b21dfefafdf9ffffe777fdffd65fffdffffbf47fbfe3abeb9f75fef5e0deffbffffdfb1d7ffa5cffe79bfe76acefffff867e77ff75ff787b0b0d6bbff9ab8f7fb623eb2dee3ededf6eb9d64a9fe8bedeaaa7f8bfd7ba3f2f0fa7fbfaeee4ff69fbf71ffafd7d9fffdf186dc74bca1ee8b784b1bfff0a77afff7a322b5e17f8f3de68fdaefc1b71f989f00878e3a97b5b5f bank

noncomputable def c_B8 : List (List Nat) := pick 0xfffffff8bffe7ff7ef3a7fe6fcddfff7f93ed3597bceff7efbfbdba8b38befeaa737fadd79fa3e7ffffded9b1cee73e87b08febd6566cfd807d6efa3176970edd08b8b797a7ffebe77eafeffcbdd0fc1ecc233f7de1e7c7ffefddfe7717bf1ec15ab2fff0fff7dbaddfde6dbfedbfbade3feefef6e21d8627df9076fedbfaf0093f9fdfd11fffffff81dfffdbfeba57eacfeb7dff7d7d8bdfffbfef4b706e8f741c1bfed7266b8cf8fbb0ec72cb15fc3c1ca7dbdb2f1e5ecd45fb9cb635ef2779f6fbafee7f2fa5e0f67deefbdf7e91f7d2b3f5312fe21c9dea333292a3d9a21edf87f5b219fe8addd9fffda777fdfdd65fffd7fffaf47fbfe3abeb9f75fef5e0dec7b7fffdf81d7ffa5cffe79bf606aceffffb067477ff71de787b090d63bff92b8f5bb623eb2dee3ededf6eb9d64a9fe8bedeaaa7f8bfc7ba3f0f0fa7fbfaeae4ff69ebf71fe8d97d9fdedf186dc749c81ae8b784b1bfff0877afbf7a322b5e1778f3de68fd2efc1b71f989f00878e3a97b4b5f bank

noncomputable def c_B9 : List (List Nat) := pick 0x7fffffff2668de70b5de7fb6ef3a7fe6bcddfbf3f93ed3597bcabf7efbfbdba8b38bef8a2737ea8d79fa3e7fffede18214ec73e87b08fcbd6566cfc803d6eda3176970e8d08b8b797a78fe3e77eafebfcbdd0fc1ccc233f75e1e6c7ffefdddc7717bf1ec140b2fdd0fbf55a8dcfde6dbf6dbf98de3feefee6e21d8627df9072fedbfaf0013f9fc7d01ffffeff01dfffdbfeba57eacfeb7dff7d7d8bd7ffbfee4b706e8f741c1bfec7266b8cf8f9b0e430cb14f83c1ca7c1db2f0c0ecd44d81cb635ee2779f6fbafee7f2ea5e0f67deefbdf7e91f7d2b3f5312fe21c9dea313292a2d1a21e9f87f59019fe8addd9fffda777fde5d41fb7c7fefaf47fbde3abe99f75fed5c0dec7b7fffdf81d7ffa5cffc71bf606aceffff9067077ff71de487b090d63bff92b8d5bb603eb2dee3ededd6eb9d6429fe8badeaaa3f837c7b82f0b0fa5fb2ae2447f69ebf71dc8d97d9fdedf186dc149c812c80784b1bffe0077afbf7a322b5e1378f3de68fd2efc1b71f989f00878e1a9724b1f bank

noncomputable def c_B10 : List (List Nat) := pick 0x3ffffffffffffffffffffa40bb0252260d670a50e7a04eb385e84148ddba1e83ec1503bc03a747b7bdba8b383e48823156a0d19b0387ff62c6002146c73e04b00e43c6000cfc80296e5210368700880838b797a78fe3e77e2feafc9dd0fc1c04233d75e1e6c7bfefcddc7717bf1ec140b2cd909b91188c4e526d3b6dbf98da3de69ee6e21c8427df9072fcdbfa80003d9fc7d017677eff01dfffdbfeba57e84feb7ceb7d7d8bd7ffbfee4b706e0e741c1bfec7246b8cf8f9106430c304f83c1c87c1db2f0c0acc40981c8635ae2779f6fba7ee582e24e0f67deefbdc7c9177d2b3d5312fe21c9dea3132928251a21e9f85859019f20addd9fdfda776fc44541fb7c7fafaf47fbde3abe99f65fed5c0de07b7fffdf81d7ffa54ffc71bb6060ceffff9067067ff51de487b090d63bff92b855bb603eb2dee3edecc2ab9d6029fe0ba5e8aa3a827c5b82b0a0fa5fa2a82047e60ebf715c8d95d9fdedf186dc049c01208078031aff600722fbf7a302b441058f3de68fd2efc0b71e989f00878e1a9224b1f bank

noncomputable def c_B11 : List (List Nat) := pick 0x7ffffffc03eefddf6fdffffff021800ba0250260d220a50a6a00ea3046840009d380e836415000002800495bd1a08383c4882115680d01b0387ff62c6002146c20800b0040346000cfc00296e52002687008808388415a38e43e71e070afc8dd0fc1c04013c0401c4c7b1ef4ddc7707371ec100b0cd909b91188c4e526d3b6dbf98da3de69ea2e21004278b9072bcd39a80003d9fc7d0176676ff01dfafdbfc3a07800fcb7ceb3d000bd1ffbfee4b006e0e341c1bf6c7246b8c78f9104420c304f82c1c87c0cb2f0c0acc00981c8225a62179f6b3a7c6182204e0d67d68795c749177d233d5312fe20c9dea1130828241200a9d850510186200dd99fdf9a766f844541fb787faeaf47fbda3abe99a657e55c0de07b7fffd90097ff854eec519b60604effff1027067fb515e487b090d42b391298452b603a22de63a5c8c2a11d6028f80b8568a83a807c4b82b0a0d21f80202007640ebf21408595d9fde1c1865c049800208078030afa400422fbf783023041058f3da08e12abc0b70e989f00878e0a120411f bank

noncomputable def c_B12 : List (List Nat) := pick 0x3ffffff81a900d4026e79cb6f4effbff0010003802500005200850a280048300204000081806020015000002800010ad120830080880111480d0030385ff62c6002142c000000004030600040000290252002683000000288404238e00a118010ac08c10dc140401140401c441110f4dd877033700c100b08d909b91188c4e526d3b6dbf98da3de69ea2621004060b80329c939a8000051cc5d0176666ee000faf5bc03007800f0b7cea3d000bc1ff3fe043006e0e041c1bd047244b8c78f9104420c004f82c1c87c0ca270c0a400018180221a02079f41184c2100000408405086140241116c231d4300260048cc0113082820120021d850510006200dd99fdb8a766d044541f0307faeab07f9da123e89a656c45c04807b7c7c980097ff814640509360600c4ba50005001d9515e4869090d02b3812980503602a02da432588c0a110200830098528883a807c4a02b020d21f00202007400cbf2040819159fda1c1021c0408000080300208ca000420bbf10102100000033120881020c0960a88090001020a120411f bank

def c_S0_0 : List Nat := [
0x40012a55161f29450000306a8acf92a280000e5d4547c8514000022aa293e9a89000124b5141f1d4480002d8a89cf8ca240000ced44c7c55120000176a253e928800011f15121f114400002aaa88cf86a200000b7d4447c251000000c2a213e8a4400011975101f0522000027ca87cf809100000a0d43c7bf488000000ea1d,
0x54787a851880012c8a3b3d3a8c400092951d1e9946200049e28e4f4aa3100025114707a451880012b0a373d1a8c400096251b1e8946200049c28d4fa0a300001b154687cf518000089ea333e728c00001c95191ef946000076d28c4faaa2c0004bfd4607cd5160000cd2a2f3e628b00003f35171f2d4580000b7a8b4fa8a28,
0x54620004aba92cf6ea3100025694947b6518800127ea493daa8c40009375241ed14620004a5a91cf66a31000253148c7b2518800125aa453d8a8c400094f5221ec14620004ae290cf5ea3100024d14847ae5188001292a413d6a8c40009275201eb14620004a828fcf56a3100024bd47c7aa5188001284a3d3d4a8c400093b,
0x545a00047019602d43e352a8010dba88b0cca8b40008ce32b05a87c2a54363a7dc87c00046f997d4a674743a88c146aa30000237cd8644d52900450e887343921c50f4a3451828b00006b03591ad0d6c6b83612944f7aa31000251d4a07bc51880012bea4f3dda8c40009525271ee94620004982934f72a3100024c94987b8,
0x54ba0033362210220a290002218bfc1101c4a970006664441841945200043a17f022038752d803c76c3b81dd28ac0006044159f44eee5fc2ff1800c04d7052d192d3ea3b40002214c0aa5936327d82f600046f8fa54b06cd42305f545800046f9ddccc23eb52b8010de688d0de28b40008d432d05a87caa560021b991181a7,
0x54ca0022fe2200146a2500020b0b480b6197a9900045f743f827144a00040d168816c32d531803867a33f5138000b547d13bb9688b485a62d434594c45de4f98cec00082b2d5a984cd897f089000110c38d53019293e80eb000221471ea5f328a0901daa280002214eee6071c8a97800667b442849545200043d180022038b,
0x40b82d353615ed3e22e90001f44aa2a6b2fe25f414a0004160ccd4d401042a214d45ea2c0001978cac65832d1970ccc6641f7a9a509a010366a1302fea5351628bc0008df3e89958cb065a32e1998cc83ed53417753e408a00020ac66aa672f22024118a2400020aceee5ad19ba99800460744082bd44a000410169816c331,
0x4cbc60419a16a85b44421c70fa0d7055027b29cd4a2870437a1b90da86c43d28c145800036129c8af49f00218000fa22db53896752f605c0001f485b2a702c09fd408aa200001f44eee55316ea9bc0025a943f01954420003e315300b82d75370004b3a87d02d28840007d22a501705aaa6d00096590f80545108000f80548,
0x4fba7dc488a44143e00027a0cc8b5065c1f30e30d6c60222015385b0a79373a6088b600047019754f06e64c086a40008e01f3a9dccda9801eb800110c60353b001803e02129f150943c0001401d9cef227e13e000d4ea00d17c8cd06623302ca97654460002a81e70f827f72a701754e800c3f11f84fc07df4d5a44143e000,
0x40005502a71ddc5b2a7e456801cfe07e63f22441444a200000b685b027d2a915254fa007456a2b915e7f2511244144000016d0b609ea27d2a915354f807b00397310fc87d43e0004afc5b618a8c946482eb18b8c9d444a210001ddc5b42d83b51e64f8a7f33e8154d4f63a246224a53a4a200000b6c67033353d00312267de,
0x4b56a842a2a5e85940003bc13d550652d4f78afc00077727baa080880072c021f90fa001536288944200016c1dd85b47d03e01520a9454c02f01715025cc1d081ed18c00743f21f5440a220000b61a7233816d0cbcf3254c2a50b480c6a8000095f10f803f2bf2884000cbd2a41f405a6a7f17580352307eb3f51fa5446a20,
0x5176a865428cfc66e98f542001d23e92048c0ba0fe67ef4c7255544aa27510289144ca220000cd8a9e77819a20b5a2ca87007203d01880b513a8900005a82d51688b5c33954302391780874aa801d23e92048c0ba0fe67ef510288800054f2d70cbd50a8bc00426d867e9bc4dda0386c033b510289944800019b1f446642d7,
0x4aa25ae19c16955188b800420290087fc3fc9fdd4060074daa6d12347f44d80c01440a2651228880005512d7168d51600907b83d94540001c70e207187fb1ca0e187147a15922a280005632a114bc06202100928740007793bb1e204f2a89003245922aa1e0000a004fc27c27aaa200045fe2fc8d8401c88145e9fe8148008,
0x511e17c51680011be7760b619807d6a900019998cc2a2900004595d4d6043aaa3c00c02e00f1568a80a1e00009f85007663b509f000aa8e4570bac00c9124a6245922a2be174a7f000e9b54da2468fe89b0180244143ca225100000aa24f554680211728053fe9fe94068b8003a6d536891a3fa26c0600a265102891444000,
0x47d855135e18207245ae54b0014f0274444b8a50452a32523a8d40007d035e1f8c88ea95007a0a904e825515a8a00006023021828bfc6081c9aa50006696359902c84e95e4b028a400011643ca29866660b5498f4951e8da084257144800008b21d46663941c5aa480086c644805f945a00046f9f40cc416c1f6aa440086c6,
0x4000116443a298c1633554d16453e00520001f545b6a99007a0cd062a2b514000022c6023021820bfc5fc3000e555300033269a081da12f4a6154004e00648b24552242be3f10b412f4a2950f244000011644221cc9ea39154baa1901a877545a81552a5c003a001d36a9b448d1fd136030018f27c54d6a245102888000662,
0x4c146082ff0e4553ea8a07e03e01e80f332d99500008ae4480e3071c8553d09fec226a9e0019938cc43ba1e928a400011644221d503482b305aa746c68c34e88d7c01092f401a03525892319d201d440a265120000b522db54e000cd646690b0045139c9cd514800022c8874530e449eea9b0019acccd44271eea7653b0a29,
0x401a0640318c845fa06f18b1698b8859b2da96d92a29554e8a751440a225118000fa00623e99f1cf8a7cf02eaa8c0240062971f7cfb27d715da52143c910000000ceec4ef55100250268264102055454a28000045871c38c1c30e50bfeaa10060b805bea1f00013d09e44f6644aa8001e824410a8ad45000008b1810c045fc,
0x4024a8250ea87d2200003bb9e809e82795538000a6c52d1600af143a0003bb9e800104f15530bac01a57e3f40004b007e73f301052aa9f1511a8814420003e81ddc0b82d75529f58018532454a2a002400654429f51608aa1780bb10f80012be80fd2a2a82488287d43ca210001f40eee7a11400b680b82dc169aa90fea007,
0x5b963f04422aad54e0065442a914fa8b045522c555295143e0004afa03f50f24414420003e80b680b82dc1699ddd55400029e14d4a5801d00c805000caa8553a72d2a094a17b0bc064e2ec1798c9143aa1e0001524eee5535548000a78535296007003001350e8000eee7a03c189ed55000029b14b45822bd0062a98fac532,
0x4000e27443b894896ab053ca9d94c080304482292a49584c1a61144800027a0cd4f8a1c632e0f9910caaf000157cac838d1cf80bc0669b74dca87400027919a8010b5aaae3a227e044ca35000110d55aa73533a9854b2a5f0000b68aa04f632f0fa0d7088522120ad5580053a2226445a8792229345464a35514000038ce25,
0x411208a4c1a61144800019a87187cc65c1c618089e87c555a2a51056a28000181022c60230517f8726ab354c20c905c82d41628a000060408b180872aab20058a304508933bf9d1c00a25a3ad09504a49833ae2ab5466a4651aa8c94780003bba0b0fcae272261ac8894bb1558934445c8993a38014eb425d3ae28d5464a3c,
0x5c4e44c3bc9f908941c555b1ac82c00031cf9a5801c4091c32ad153ea9740f8025566aa146ea3711b6ab254d25b92d02a514389cc45c8a63c71deced47474bb25c800a4d43ad2ac04ba800400a0090069b74dc28394209ba0531d71452a2751428a9448a4a522a90146aa3253928f0000335713912d10eab553ca5612a4803,
0x414c802400a6e555aa3351b28d5464a3c513a8914e400019ab89d1be4f52252ae422a66b004800d056832336a8a9452a280000e387186093bca219ae63861c40e2822cab818c003523c91b3f59fa8fd2042511a8800005503b58b6556e00b12b8a2c46222b1128890eb477c3a41d1130675c556a8cd478a4651b28d400082a,
0x422eabb0778024ca2888001a3751b88db34f1020cda3dd20910247b88324ec283870800e1c320010069ba05320090029b851528a5448a28513800066a38c3e99f10fa27e4443221513260955d002c46222b1129d20e8800512c895ceba253558a7614ce9833ae294898e4d44a62a0c6c69b61c7803870894e4dc20010069ba,
0x5586005519000038c1ca0e22b08008a2d00005b02e016a560800d45200008b0448220ac000128940000bc05b02e157e00151080000c405c02f2af8000a1d000002000800255e800cd3a66c0a7845d4520003e99f9110c89908b0e4d57800907983b4230111087a224cae651337a76141ca2a0000cd4718777443221515e608,
0x559400c50f80009ec4f427713c09e4ac9005a8cd55a000226112888844621e110087c43a2242b20014a2e0000fb87e03e81f10f907cc3e01f50fb158e00951500007283901c70e4871838a1c30e2158c00851300006583321980ce06683361972b1400ea220000b685a42d816e0b585a8ac4003287800027e14009e84f027c,
0x51c4e2956993754e4000475b8c15a44dc53900011d4e31568935d4e4000484393d5a04d453900011bee24567934d4e400046f389559c0105178000cb86563301960cbc65a3321988cccacd007a8ac00060830017f0c085fe3011818c14acc007289c0005a42d316a8b505a22d716b159600d5118000a945502a41538a98552,
0x51b4e2157014014e4000477b8d15be4ff53900011dce3556f13ed4e4000466b8495ba4fa5390001198e1356e13e14e400047b38f55b64f553900011aae1a56d13c94e4000474b8b95b24f153900011d0e2f56c13b94e4000470b8995ae4ed53900011c0e2756b138d4e4000467b8515aa4e2539000119ce1556a13794e4000,
0x5202e46576948d4e4000480391d5d852053900011cae2a575947d4e400046eb8895d451d53900011e2e3657494714e400047838dd5d051553900011e6e3857394514e400047938e55cc50d53900011a6e1857294314e400046938655c850753900011eae3a57194194e400047a38ed5c45035390001204e4957094054e4000,
0x438eafa3a4a8d8000e4e0e2abe4e90a360002f6038aaf83a3a8d4000baf0e5abdce8ca350002eb9c481c757b1d1546a00071207155ea74451a800175c1c557a14ad4e4000476b8c95e652a539000120ae4a57914a54e400047c38fd5e252853900011ace1d578149d4e400046c387d5de52553900011fae4257714914e4000,
0x4000b9f0e3ac18eaaa3a0000715c2ab9f5829d514720005d9872d60875351c8001764e280e3ac0cea4a390002ec838ab023a8a8e0000bbb0e5ac04ea0a380002ee9c601c75801d3d47000071807155fe74e51c00017741c557f1d3546e0005e7872d5fa74c51b800179c1c557e1d2d46c0005ec872d5f674a51b00017b0e4e,
0x562676251f000038ae1b5d2ac48ec2a3d0002ee4396b113b028f4000e2e5dc071d62075f51e8001c5c1c55879d7947a0005dc071561c75d51e00017601cb5869d71478000713871d61875b51e00017621c75859d694780007138715762b0a3aca8ec000bdb0e5ac24eb0a3a0002e78396b083aba8e8000e150e3ac1ceaca3a,
0x54840005d5071563e76e520800177c1cb58f1db548200071a871d63a76c520800177e1c758e1dad4820000e2b8d577eb1b3b52900000b9c0e5ac68ed2a40000384c38eb193b428fc000e3c5e3071d63076751f8001c781c558b9d9947e0005e3071562c76551f00017481cb58a9d9147c00070d871d62876351f000174a1c7,
0x565877b52280017441cb5959de948a00070c871d65477952280017461c75949de148a0000e2b865746b283bba910000bc40e5ac9ceeca4400038ec38eb263baa910000bc50e3ac94ee8a440000715c76bc55921dcd4860007242f4838eb233b9290c000bd20e2ac88ee2a4200038817541c75909dc1484000710071564076f,
0x438ae2b5daace0f0ea480002eb0396b373c32920000e230e3acd8f0aa480002eb438eb353c229200001c5711aeb566878352380017801cb5999e0948e00071b871d66478152380017821c75989e0148e0000e2b8dd782b303bfa918000bc30e5acbcefca4600038e17841c75971df548c00071c071565a77c52300017841c5,
0x4f28a4c00038797501c75a21e4d49800070f071568679252600017501c55a11e45496000721871d682790525800179a1c75a01e3d4960000e2b90d79ab3f3c72928000bd10e5acf8f1aa4a00039197a01c759e9e31494000723071567878b52500017a01c559d9e29492000715871d674789524800176a1c759c9e21492000,
0x4000bbc0e5ad44f40a5000038cc38eb503cfa940000bbd0e3ad3cf3ca4f0002f50396b4e3cea93c000e4b0e3ad34f38a4f0002f5438eb4c3cda93c0001c5725af5569679a52700017921cb5a51e6549c00071f071569279852700017901c55a41e5d49a00070e2e9838eb473cb2934000e1c0e2ad18f2aa4d0002e9838ab45,
0x56bc7e248800009ea2815ae9f852200002798a056b87e048800009e22815ad9f7922000027989fd6b47dd48800009e227f5ac9f7122000027789fd6b07db48800004fa008279ad5cfb491000013c44fab563eca4400004ef13ead54fb091000009ec0104f15aa1f5d22000027789ed6a67d648800004f24ef0042d48f42a50,
0x400054f16dada8fdca2000015345b6b693f6a88000054b16dada0fd8a2000015245b6b673f5a88000054d16cad98fd4a20000152c5b2b653f4a88000054916cad90fd0a2000001885ae54d5b19f9d4400002a58b5d6c47e65100000a922d75b09f95440000031152c5aab603f2288000054916aad7cfc6a2000001885a6549,
0x4ff6a24000169c6620bc5bb1fe94480002d28cc56ea7f95120000b463315ba1fe14480002d28cbc178b733fba8900005a3197adc8feca24000168c17832d5b89fd5440000031154c5bab703fa288000055116eadbcfe6a20000153c5bab6e3f9288000054d16eadb4fe2a20000152c5bab6c3f8288000054916eadacfdea20,
0x54480002d58cdd7068075120000b523375c120194480002d38cdd7028055120000b4a3375c020114480002d18cdd6fe8035120000b523355bf20094480002d38cd56fa8015120000b4a3355be20014480002d18cd56f67ff5120000b5233305e2de8ffca24000169c666b793fea8900005a5199ade0ff8a24000168c666b77,
0x502ca280000458c0238b5c7a0554500002ff8e2d71c8145140000bfa38b5c6a04d45000008b0e24bfeb8c40928a00005fd1c4ae2d022a280000458bfa3875c5204144800005e16bc672b89407a8900005ad19cae2101ca2400016ac672b87406a8900005a919cae19014a24000168c672b85404a8900000bc2d68cdd708808,
0x54500003028e457388225140000c063915cda0854500003008e457348205140000bfe3915cca07d4500002fe8e4573081e5140000c0638f5cba0754500003008e3d72c81c5140000bfe38f5caa06d4500002fe8e3d72881a514000022c38d301ae4d032a28000180471ab9240c28a00005ff1c6ae4502ea2800017f471ab90,
0x47c26575d4a0c94500003048e557508315140000c0e3955d3a0c14500003028e5574c82f5140000c063955d2a0b94500003008e5574882c5140000bfa3955d1a0ad4500003048458726ba241528a00006071c9ae85052a280001814726ba041428a00006031c9ae7d04ca2800017fc726b9e41228a00001161c8981d73a823,
0x545800032f85c07d2bb541fa8b000065b1f4aed107ca2c00019647d2bb341ea8b00006571f4aec9078a2c000196c7cebb141da8b00006591f3aec1074a2c000195c7cebaf41ca8b00003e50b8196d75c8385160000cb23e55d6a0dd45800032b8f9575883651600007c66590b82ead06aa2c000195c7c6baa41a28b0000170,
0x42e03ed331af09098a2c00019847dabc1425a8b000065f1f6af01094a2c00019747dabbf424a8b000065b1f6aef9090a2c00019647dabbd423a8b00006571f6aef108ca2c0000fac2e06615dda11545800032f8fad7748445160000cba3eb5dca10d45800032d8fad7708425160000cb23eb5dba10545800032b8fad76c840,
0x47e2bcf42ca8b000065d1f8af390b0a2c000196c7e2bcd42ba8b00006591f8af310aca2c000195c7e2bcb42aa8b00006650b80fbd7948545160000cc63ef5e4a14d4580003308fbd7908525160000cbe3ef5e3a14545800032e8fbd78c8505160000cb63ef5e2a13d45800032c8fbd78884e5160000cae3ef5e1a135458000,
0x50cca300001af4892bdb432a8c00006bb224af690c8a300001ad4892bd9431a8c00006b3224af610c4a300000728d7a4475eba18546000035d911d7ac8605180000d724455eaa17d46000035b91157a885e51600002e03f1333af4d0baa2c00019947e2bd242e28b00006631f8af450b6a2c00019847e2bd042d28b000065f,
0x40006c1226afa10e6a300001afc89abe743928c00006bd226af990e2a300001aec89abe5437a8c00006b7226af910dca300001ad489abe3436a8c00006b3226af890d8a300001ac489abe1435a8c000044b0e51b057c086a5180000d7e44b5efa1a546000035e912d7bc8685180000d7644b5eea19d4600000e51afc892bdc,
0x4aa42dc13d93dca9a2d55f822ad2200002a90b704f64f72a58b557de8aa48800005a62dc13d95497dc8795140000d8044a1f819997da878512000072860a2241af87dc6645f621dd44000022316b872460835e0ce07d86625f5a1d92200002221980b5855216e0cd8c0c6ba1f50e417d487553928c00001ca226afa50e8a30,
0x54400002d70ce0aa65ad1698cb416ebf845b28800005ae2a9817cb5a2d319c0cb57ee8b55100000b5c3382a98b4c65a5a75fb22d14400002d70ce0aa62d319696957ea8b35100000b5c3382a98b4cb4632d5fa22c922000016b8b705025525f9a2b922000013e8b705aa5525f922b522000013e8b705a65525f8a2b1220000,
0x544000016d8ce0b5c32d600a3014400002d70ce05b232f60022fd4400002d70ce05b232d5ffa2f94400002d70ce0b522d7198954d7fc8bd5100000b5c33816b953cb4e3315fea2f144000016b96b867032f5fe22ed44000016b96b867032d5fda2e94400001978ce0b565ae16a954d7f48b851000005aa3382d70cb57f28b7,
0x400032f1ca182870ec0a465289000060a1ca16bcc1232d0888e1d8128c95120000c1439430396bc65a38760423214480003050e50b5e32d3008e1d80e8c751000006623382d70b7580c8c65100000b5c3381978b7580a8c551000006705ae1968b758088c3510000066233816d96b98068c251000005b63382d70cbd8048c1,
0x51a6a2400018287285ad1988e2cc02c12469289000060a1ca0e2cb52331300b0451a2a240000e50c143311c4b0411a0a240000cc4c143941c3b03d19ea2400018287286071c496bc65ec0e467289000060a1ca18147125af197b03519aa2400018287286051c48cbcb5ac0c466289000060a1ca17fcb56389197b02d196a24,
0x466a3943050e258368db51200007283353050e1d8348da512000072860a1998e2d8328d9512000072860a1998e258308d8512000066660a1ca0e1d82e8d75120000c143941c5981c6625af60b23594480003050e50b5e3313018e2d82a8d55120000c143943038e2c6620b92d6b0511a8a2400018287285ad198980c716c13,
0x400060a1ca16bc7226090888cdd8488e45120000722394305181cb5e337611a38d4480003050e5071e33761123894480001c68e50c14337610a3854480003050e5066e38b61023814480003050e5071233760fa37d4480003050e5066e38760f237944800019a8e5071a60a60ea37544800019a8e50c1438b60e2371448000,
0x4ccc3f00b5982c70e6651f0b0b51daa2800019987e060b1c3998c7c2c2c47628a00006661f8182c70e6611f0b0ad1d6a240000e4472860a19cb0a91d4a24000182872838f19cb0a51d2a240000e3472860a19cb0a11d0a2400018287283391c5b09d1cea2400018287283391c4b0991cca2400018287283391c3b0951caa24,
0x586e8f75140000ccc3f01f18e3d86c8f65140000ccc3f01f08e3d86a8f55140000ccc3f01f28e358688f45140000ccc3f01f18e358668f35140000ccc3f01f08e358648f25140000ccc3f03058e2ccc63e5618a3c54500001f80e2cccc3e361823c14500001f80e2cccc3e1617a3bd4500001c48fc0ccc3e161723b9450000,
0x5200a2800019987e016b3328e447d660b61fa3fd4500003330fc0cc63911f5982d87c8fe5140000ccc3f01c88facc1666161ea3f54500003330fc07d239161e23f14500003330e447e03e761da3ed4500001c88fc0ccc3e561d23e94500001c88fc0ccc3e361ca3e54500001c88fc0ccc3e161c23e14500003330fc07ca38f,
0x58929095140000ccc3f01ca8f858909085140000c163f01c999942d63ed333311d20ea28000182c7e03931f6998ccccc4648328a00003931f80faccccc45482a8a00006661f80fa4726c4448228a00006661f80f9c726c43481a8a00006661c98fc07cac4248128a00006661c98fc07c6c41480a8a00006661c98fc07c2c40,
0x555a00016d15409ec65e35c0fa110a82b628a9494e400046f91358a0a735568000cbc5501c718105b44f61f416a8d70334627a43d4500001f68fc0ccc39562724394500001f58fc0ccc395626a4354500003330fc07d239562624314500003330fc07ce395625a42d4500003330fc072a3e562524294500003330fc072a3e3,
0x4ef01c61f33158c9eac01dc99298380e9533800066a88508b0e50716c5533b2b007cc65260d04681e4601056a7c8000335457a23c22c3941c3b150c94a5c0742b198a4aa15072ac94eca100000cd47187d34432214c101161c80e2870cc53560192ccd83b908baa51420a6753b000066a7d34432214c101162ff0e4d8a4aac,
0x58b2ad758629e18aca7962ba5612a43865658d855061153362b00c96b7b5be2df56fc9b64dc02241149ba05329d80003351c61ad822c8862200e45ae088562c30ec88c1b149e86a40008861c8a2147cec5761d2b1c8c49444a1af3978cbbf5dc916d55ea155418e195963614db2ded6fc9ba0532df56f89b80000cd510c391,
0x472260b62e2b3587ca575db2b1d8b444321e10ed42aa17533b0e1872c3a0000cd47223e632e1ddd1be60b3330fc07dc16c6e5b16c882a915342ef087643c00019711be6660b6372ccc83ed62d29e52b09521c32b2c6c2a835bdadf16fab7e4db26e011208a4dd02994c0a7612aac2c9c8a7856bac300003354430f9838e778,
0x5564a104b7000022c88419a8e40c14c5e5612bd113022b5f63171632add37e072552e8915e92ac94208a24b7060cd9a4cf533ab3c0003f10b8a37c66a4f51c8b175132ac255cacf15aeaec3749cc03622093351ac47ba427268ab3d3b09d90b0254158064d076a531632add37e072552e183366a2880003f10b8a37c66a4f5,
0x57a2bcd5e7af317a0bcb5e7133d4ceacf0000fc51be33527ab18559028c114088d12689944a226165eaf70001130d646b42201b00d7c7773f2872d8c01b154d1ba4412ad73982ae55d822d59e2bd18bcc5d0c19b35144bd3566af497a2bcd5e7af317a0bcb5e700007e28df19a93d438ac5f559ab19542c1c60db0692d0a0e,
0x4b507c56312b182100e708384d4d0e3781fc1848c9a2785602b2151e66212787403467013702b7c4ce25912b894d5aa24658eac71626b0b583ac19584c6062f8e3c6c63d2565b178708c5d541a539298c50263932128a96826882e16f6b7c5beadf936c9b84dca8393740a62fa27c813eab250822892dc183366af4d59abd2,
0x47e2c66627a7913c038c4dca94d4b0b6a1748ba00006b8695237ca9e4f6443b1940e4ac42df24612f892048fadb96d431b174318c71639000011009e88847130cc8b5e7773f2b1914fc91a53ca5a12dc4e453ba9e15ae00022013d1108e261991ddcb5054e631a9e52b09524b425b89c8a7753c2b5c00044027a2211c4c332,
0x42d46603310f807c4b576352b141560880439804bba00019a0cc866c338415a0d416ec6956c1bb56201b7131000038e4490b6b7507de834634054cd4aac64faa70d384ba65d02e7082ac4f1c626e54a6a585b50ba45d00001c61ae1a548df2a793d912c38e633af4cdd2acd0d8af497a2bd05e6af31796a780002380cbc886,
0x572ab9408f044c1d62461298955616267589afa5610b0653b9b755aab070d3a7103b470f572aca83786f356d2c507103894dca9a97a66e937329d88c66e756bac312aa95814d2cd4a3c1f8391928cb8a3224be1c915d4b36000071c89016d69520b0cce54f46f8e3d8d6ac7448223d5826e60d786a14ee0004700fa10583f0,
0x5372a6a2381bd14c0463373ab5d6181a236eab5560e1c1379ab69628ba8000071c2dad2a416199cfa638e1f7912d1085a62d798282246096b8b611aceafc6362b154caa64531b1a436e6ed56c2c403821a20c00990672ac75640cfc3582575f58f65852c22365ab308d4ab222290247ba6714e083bcca0a5f4fa26fd37ab96,
0x44622230000718876c6f564224912689456125196644d926c2bd498c51626d132d7cabdd5ed2f595045391629580064ac34d7a6b93582cb489a7bc5b200022213dcd76c6e55f977510408b0001dd8b5882b05c0cdd8daac5532a9914c66240f51c615ccc246152cb958c28f24c84941ce69e33d19315801173378440710389,
0x4d92ac16392b35794bc95e2af117869834c2229d2e497662827ac4bcb0d5f4800038c44d27a19805b054e1f7b1cd4f29614ae25bd2d41a12479b68e1a9834c225c92ecc501282c20512b2b5f4800038c44d27a0b60a9c3ef33385ad8e4ac257dabd0466225000071887ec715612bed5e8232112000038c43d6382b095f0af7,
0x52d448f386ab04d9444663b2df811208a63aaf9114e9724bb3140512b2b5f4800066a440226999ca9c4f463ba9e52dc9685bf0224114c755f225c92ecc500000cd488044d2a713d1108c765658e1070cab74a92ded6f8b7d5bf26e14069ba053000066a2d963a97d53e6358000206cb56c7453ca5b92d09624ae91183026ca,
0x4dc66da50128558ea5f44f9027d2e4c501282c204bcb0d13a2c697d200019a9520a9405c2268fc0ecccac16e0b5995416b63daaf8b3087d02a8000a9405c6561f045aac7a55f16e10fc06f2db0000f8acb02a60b5d8f2ac45f8afc96d8b6256529f54f8a02501b1d558691648aa7f92242be0000cd4a9c4f52a931e14f296f,
0x4d92ac163d8c398f25505378b9c04ea7b1758bed5869124bd254129894b48b24545a02be63baf4d3b69fe50128558ea9581d0ab2c7089b85bdadf93740a65be2df536e31418a96d862e8955f2229d2e4c5011e2bec522b2f5f4800066a7c53b5154c89a66763e2af8b5e87c0352b118f41c80cfab1c34c19d0d0866c3346fb,
0x52b000046f11007186023bb93d0f8a5a86402b2051828112608cc46489244aacbd656b0857d931899200040d1130ed47e57121128396c7f566af497a2bd05e72f35798bcb0001978ccc3f163f2b357a4bd15e82f35798bcb5f6b1f12ec8996282fa57d0a170000cd4f8a76a2a991358faac70f5861830a17f0be85dce2c6d0,
0x550452c5a98000eee9ec27a09ec010c8529627b802c0003bb8a05908abd2a094b003e0135472b0c00076a3bb9d984fc27813e0a01906abd2a094d4a5802000c80500007773b31e804fac8255e94f0a6a52c00e8064028ac35540000eee27e3d009e0500783640ab2c70e33d493a499246b795bc2ddd4f29724bb132559c952,
0x573640f1d9a9e57a8bd5123a9dd4f0ad74a925613a69d600011149ec4f45cfa3cccbc3e871316a0f8a3323020e3905444835f0e31912bed63f0000cbc44a3601999910ac95ad2d656b000027b13d04fec875612be169823415914dcaecc8501d8061586a8800a80495eec84113800088abaf13e27b190c2bd2982b2557ab54,
0x559caf5585095ca8a2c85648b68ace29f59d80cd6a4ac25830924a80abd299aa9c02e53200f2b0d90e914541004d90cc84113abdd2b09d34eb000088abaf13e16a0f8a3326452245582bec38a9b9c940499231928591062b064ab153e69bc4dd8e4d89e6a1610307184e14b276093958c3b953b26012e096d49da4e974ab9f,
0x4768c4f529a96124c95d4cc022811200035c13d91be33316d154071cc8c5658e1c6b292749324896f2b785bbb228a80abd299aa9c02e53200f2b0d90e914541004d90cc84113800088abaf13e16a0f8ac8b627a7753b2427566102879e93949ba4d1260b925c8ae401d4c8926788ad8a2a5f52cb18d7aa2475732cb54a6a58,
0x511a0001f40f98cc46603320f807e065a1f105c591c6e656086c1122bec20583c537e0eb6461b1c88844564408b49a2c514ea8e894f4acb04693a849835953129a92bc95d4ae24a524c9234912de56f0b77044aa094a6a585672bd5584b0657bab5c0006b85d79ddceceb9f71316a0666c8d60c2b187749c34e12e99740b9c,
0x4d70baf3bb93d0f0e440712a3391dc77971323c0b507c419916a90562da2a832407baacc0d80fd958e6850bc91ec35c1ac3659c00dccac1647295495645925991898cc4094e0a7d13c29e04dfa6f572cb955ca04cc226a5352c29dcd8e0003c3a37d1dc7794701f10c046676e51f4ccc46603320f8071ec8f563a24111e891,
0x47cc65c2d40cc90562d83021538fc660264929e54eca6048d0ba05d200035b13d08803e632e16a0664551443324558271f64712894aa6a525591642a64b3231319958c9f54f2a7913869c25d32e81738415627b23d4a86c7222110088443a2cf11152f895517fb2218c622d268a5b92d0c51541294d4b0ace53bab5d4ce000,
0x45b0a7753c2b5d916c8d585095ca8a2c85648b68ace29f59d80cd6a4ac25832bdc49254055e94cd54e0172990079586c8748a2a08026c86642089d7aa000222aebc4f85a82d520ac5b4c940c1b238d9aa58000237c7cc88532d1980cc43e21f019902e2c9356610607743cf49b24c5260b925c8ae414f200035b13d0ece440,
0x43026cd447a235582a91373a9514aa71525c12dc96c4b525a118c9326a125db2202966b81272b192629804b6a4ed274ba55cfae6c85040f1d9b2489d8c912e697000f8074631ab105d0a6b506a82d3e29b54da24696de31e174b2417a82475732cb55aab0556fac6c4ea551014294d4b0ace57a95ac5b6036574acc0524562,
0x4640329631ab29366042538a8314149f05b52da56d0b6703a8174086c945ea091d5ccb2d56aac154a6a585672bd4ac42d82b58b6c06ca7753c2b5d91ab0a12b9514590ac916d159c53eb3b019ad49584b0657b8924a80abd299aa9c02e53200f2b0d90e914541004d90cc84113af540004455d789f0b505aa415b25558e183,
0x4a9c2d81f81999798c9853f24680007772a70b6592ebed15493b0d70a764c010a0000e261f8199979860364b2b1c306181366a23d11aac152a2a454aa6e738a92e096e48023e111c8c649935092ec90647d224b2202964ec35c1a3cd126551272b19262a764c025b527693a5d2ae7d73642820790007f43bc1d9b248b805ce,
0x4c0c66740db2715ea9f92650000d72c9b0cfab1c8a6bc964ca234dc0a555609b182ee0001f322151c03f05aa0fa9b7465832d05b07d0660467237d9341a122aab1d92689044680007cc8851f80f807d4dba32d0fa0cc08df0b88f8968a66264cafb45524ec35ba9812fe16353cb2594eea782722b580008e02d40cc89e8440,
0x55826c644886017d8427267a7758a2c4f49b83ad5646514b424cd2720ea4e927554a6a58567326c00038d3f91121c4a16c3320cd09ecc9e56409284a00002202338f8044422510e887843e2242e7d93ac4f4eaa74884aacc60e8f4d8e8b905c8ae49260937075aac8ca293349c83a887c4464b4271891e96a64d80009ec38d,
0x52d09694cc269d4c00eb0751a3827497f650294d4b0ace4e927559360001c685b1c4a4483f913d99441ab563917435ec6a374a2400003e61f40fc105816a6e60f807c43e40b899891c0ca1213b0753b293755919452d093349c83a800038d19ab2819341834b4269d4b00001c6a3391c08df6dd1968cb016c3300fa96a8c9f,
0x5722b92498a4cd26e96849c83a94a6c9b0000e34cca3e846f8fb4c1016c0b8329158ebc85e080007cc3e81f80f807c43e41f51985946481447875158e1cf3831c055c2adf28113f5910ab056bb284904618308224095c0bb05bab05868c3361912c48c0ac536391193e69dd4ee26f1376b875c18df0886bd2627b2798a2933,
0x400038d27b982909a5ae2d61698b44ca8068ab14c7487f4cc3281842c2855919452d093349c83a800038d3052134b4433005eb29d59639b19f0cf067233831a9779402a8200016a09ee7d0415a13416eca65612c2d13225d5f6948967896c530000071a3f0333391994a4234e72b318a23ba538a9ac886a91363af09582b90,
0x54c0caa0000e34eec7c041621f8d82cab5612d095eeb0b15688b84ba968530000071a87e225b2a8bc8b710432b156e8b724cc3281842c281dd24c55646514b424cd2720ea0000e350565a3654afd57dcac46022fe57f6ac55b9b29d6eaacb4ca2661332ca04fda8055869ae4c826b05969af610b0a15646514b424cd2720ea,
0x561caf45612fa5958c7163831bd3540001c6a0aceec7a13e81f0106844a330199038ccad5f631cd7ceac812508d4458b0857dabdd3229944caa6a95646514b424cd2720ea1dd24c58dec70638800071a82b3d09f008946603320718396cac64ea26112cb0856131c58e0c6f5a1ab549d2b0c26594989c04ec269259d2d09aa,
0x57dc07f039817c6d236156232a1808bf95fd8e848303d12128ee0ac053456600c803054a211ab0d358a8250a27ed3de9ce4e6a6bd35c2d91668b2c58616a5c82e4572493049b24dd2fe9904ca26a94c0c281dd24c55646514b424cd2720ea05102ad4c66346548e70c720d00000e3505684d19682e49eecae5640988452227,
0x40008852251b00cbecb130127cc6d000041a96ad960ac95aa2b0c0482cd16d15a406a0335511524a945652b226413220001c69dd8f02799001b2bd5b06eb5882b044c01b7448ab20dcebec5f48a484cead7129937c49ab081232cc5626b0c585ac1d60ccad23010fc8c644664432ad9546bc2181748b42abe2e11814bfcbf7,
0x40006be3021120c046641f7182996aa695e22f0c00065e3331970cb46641f7b2d1838ac61dca4ed274ba55cfae6c7660001c60e3866a82a301b2cd132ac26442d015ea4ec64c2b395ac48f0c1a9613d09c60bdb13c1d6ca053026a93329984caa65132296a4b424cc1d4c9b00013d8cbc2da2d5154071acb25f6911979e43e,
0x4cc43e365d2b1d76ebad566b2e18fc93f65b922000065e32e1999b7e3ee3320fa0cc06621f00f89972ac75db2eb00003f01f30fb87d03ec1f00f88caecb8566aef577800032f1970ccc65a3321980cc43ed65bab3588cbbd5de2b1d88ac42620b1018fc48849f8000cbc60b32e1999b7e3ee3320fa0cc039365b2229564bec,
0x589ea794dda4b158ac2560f303d814c1a60bb0b138493a5633121880c3861ab0c985ec2e63f326d976cbc0001978cb86661f3198c5b054e16d15407d03e165eac313084e40001add978b0b4c1895400044165d934445c89957bab09682b3c5772bb159e7343981b31756acd5d508283fc178000197889665c3331968cc8660,
0xab0961489812dafb0a1250b34c90295983d93372b00cd24eb58627354121115c6ae3910a0001f71f14c144f71ca0e2cc0481e33220b4c006c1713b2f950494c]

def c_S0 : List Nat := c_S0_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  autoCheckFirst_sound F c_K 13 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := [
0x559028544bacad7bebe7284b1bd8e0c7165d8000d7e81e35e0718396cc165f32209d4bdf65f98998220c32fe923558a97e4b2a4bd25838b1afa9e527ebc94a925609162be15fb06584ec2065db2f000065e32e1999b7e66319a18287184f71ca0e2cc04cc05962b0961628d44c096d7d80001f71828728664416a0f8d7ccbf,
0x41a60d10000ce06643361960cc1584cc731d03517080002d6a134f323376632afcc0a87f055800106a5a269002d865acc52ff829d7080002d69de1058337662030d58a6265bd0e2d5963616610d780003342d520fcef00b91960cb81783382d11690b5cd19661ab2d708b8200016a81785a22d216b8b4c3376611420502896,
0x599aabe2cc21f80ac0002a632b00b87c116bb33112cac856131c04b4b0b12a0949994bdf5f393989d2cbb00020b0d7e1c43bc9119996ac81338919626b065ee2b084aeb0d129af7d7cecbb0001afc3887792232ec1994ac45fcafed7f0c045c40000b5a55316c02dc65a2da2d733249d025844bac34000e26223872d990ac5,
0x59a20302af2b0d22497a48b24545ae2be53c8c7063692c049023d976cbc0000cb450038c3011970aa62d81f333459a06e656086c112200041685a91c06641f7b33d58273810aa24497cbec35d8ee93eaba62170ed00006be46c999c2d444841220accc8605667313d3cc9e24dd822810cc9b0000cb49ec55016d19787d0879,
0x4cb46be1f2b35491e48761b29558cc9e04fb80011c016a43c0e3c7c6cd45d332d59a2ccf0002380c046be41691202d4664305334d4aa44b5639135142890447a22d11a5f2560aafcdce45a2f01184888bd253b90e810c0952fc82893ec000470372865a66033120b42d46656692fb199e0004701af905a4480b51828728664,
0x44500002229da8ecc77713f1e844f8cd8641b20954ec84643aa0800076a3b313d0eee7a066bab204ac25e1272c35610ac2638b1c18decbb00023810e84483bc11183881c666b136847e89656408f199089844cac055f6ac257aab395a4c7163831bcd966d536813cd628ac156d22354ac18f0c305e597600071305a90f4dca,
0x527a93a07a83c92349d7535aa345d02e90b0a7542bacbb65e0000cb83872a88fb0d786086e5b370064ac32b026b13de9ae16c8b2d290cda0001e20eec4f766dad5d5925314d7ad596aa0144a60000eec27d66d2af4a9a537296009403201466c335d90ea820001114ed47663b613d0eeecd9299aaf402e532641b21951cc84,
0x4000a5e5201f100be27e3e99dd8aa6788140001088ece255e953ca620260098000eec0043c789ed9c259e4be0bfc0007d22a7b380bfa97e1af80010585a966f93a84b489856409584b8cc8586ab098e2c70637afa09d6cbb0002218d821c43bc07199bcb0e56109911320004470718d8044b66ea9e525238b1d10e4152c441,
0x55eeaf4529a96159caf565db26c0002d95d8911038aba26b9339958ac005ffa6358ea00016c8cd86603382d73395800ac519fa6f1376b875c18ced2a298d63a80005b25ab6722b0c03e0332a095a139600013f09f0f30766004b38d57a56c2a3aa2406e021561b38465830c2ea96b455626f5a12c59584b2b5858a0c4b2cda,
0x54b0ace57ab2ed93600016c9de17621c55d1339d57e62043f82fc6b8ac51b230359cac69613304183e3de11589884b4286564097158c9e44e1a70974cba05ce313d37a98d4ca31d40869ce6712a399b4ab717e245d39632748e8c81238aca5b32d91234b6564ba478084a704c2a5ed2a4081034b3904a42546382c2d61cbe9,
0x48c49e01eea6f48cc46a33884793e80001f3182c71e1c53338fc08926623300f88b440b6196b3a050c40b5642b304b84094f026fd72ac4f1ec8f607ac3d467326598ea0434e7338951ccda55b8bf122e9cb193a47464091c5652d996c891a5b2b25d23c04253826152f695204081a59c825212a09598e0b0b5f4abdd5e8a53,
0x559cce75852bd52a299f538325c64eaca5b32478084b6448d2d9523a9e14f12865436a5f3388478cf01264fa09713c000016c8e3d05abb13bc07159d4c8e44580007cc3e81f81958cc466432d19807c4171674ab04e00c8e23dab7d4a868558dab547f2278582984c49aabf531a1fc16c13350c90e8d8e44552fab395ea461,
0x59bcac267509599c4a8e66d2adc5f89174e58c9d23a32048e2b296ccb6448d2d9592e91e02129c130a97b4a902040d29e150d99842149f412909504b89e06382c2d97600016c8e3d05a83f5d89de19d6ac70ed05f035c70f3659b99582ce966ab33d9a84ac23311848846c721d12cc8d4462222ab958ccc8859413a95ae4d1,
0x53c067108f27d04a625b5f4ac359d64134e00f755984094dfa54932cb955ca2704226b961ecb3b137acbb0000b6471ee27676ab256a82c9561950d512986190247139caa255eb38d51c9cb193a47530acda55b8bf1594b665b224696ca91764ba47808400016c9de59d8ac1396a29c54c6e45643358966462147322167cb2f,
0x464e91d1902471594b665b224696cac9748f01094e09854bd82040d2a5f129896d7d2b0d675904d3803dd566102537e9524cb2e557289c1089ae587b2cec4deb2ec0002d91c787159dc2275642bd19baac2638b1bc9d6b0c6712a399b4ab717e245d39632748e8c81238aca5b32d91234b6564ba478084a704c2a5ec102069,
0x5238aca5b32d91234b6564ba478084a704c2a5ec1020694f128654be67108f27d04a625b5f4b1995aeced4f0286c48cb0656aac1c4ceb1356d2c51584cee586b3ac8269c01eeab308129bf4a9265972ab944e0844d72c3d967626f597600016c8e3cf0017022533bd590231116889c44aaf857a338951ccda55b8bf122e9cb,
0x523c04250ca97d8ccad7676a781436ad5583ab69628ae55952b099dcb0d675904d3803dd566102537e9524cb2e557289c1089ae587b2cec4de80005b238f0b8237c2dacf056385f035c6cb37329594a8ac1667b3508cc46136390e88d4462222b22159c4f057b2c4044e25f564267d9c4a8e66d2adc5f89174e58c9d23a320,
0x59dcb0d675904d3803dd566102537e9524cb2e557289c1089ae587b2cec4de95240465d519615b006eabd671aa3939632748ea6159b4c9755b8bf122eaca5b32478084b6448d2d9410297b0000b6471e2790b833c488aacd365aeec2f8ac70de11b089e1da230917c8b21b00d7069cde66f436f1c3cdce6e64cfa6854e0c97,
0x55aab0756fac755cab2a56133b961aceb209a7007baacc204a6fd2a49965caae513821135cb0f659d89bd0000b6471e1716792f2958eacd10992f03664640be05e42f043f22290f087673539b1bacdd86c6363ab059e0aef56c2b39688b1057b0ab44c822d677a67d342a1952f99c423c6ba0b5a7d18ccad7676a781436ac2,
0x53c2a1952f902d5cab2a56133b961aceb209a7007baacc204a6fd2a49965caae513821135cb0f659d89bd67930d586cc376332b5d9da9e050d80005b238f33319959e6c8813c9488d0aaec2478fe4e6048e0e7881d122ac70cd077c3561a80d31c04dc0712374a67c2669e14f127d14324264df102d8ccad7676a781436b1c,
0x576ebb64d0a9c192e3275652d9923c0425b224696ca91d4f0a86d4bead7676ab099dcb0d675904d3803dd566102537e9524cb2e557289c1089ae587b2cec4deb3c99e600016c8e3cccc3eb67a322045a52257b2bb159c729548080958e1ae372ab04912710230af2891c99f5382add92e3275652d9923c0425b224696ca91d,
0x444ec88564338951ccda55b8bf122e9cb193a47464091c5652d996c891a5b2b25d23c04253826152f6081034a86d4be25312dafa448cb06133ac4d584cee586b3ac8269c01eeab308129bf4a9265972ab944e0844d72c3d967626f597600016c8e3cccc44a67ab22045a52257b2bb159c7295482b04dce45f566aeec404bb8,
0x44c822d67ab28d9e8cf361bb0d986a99f4d0a8654be67108f1af42da9f46332b5d9da9e050dab099dcb0d675904d3803dd566102537e9524cb2e557289c1089ae587b2cec4de975c65e56e01c2b0d9e2cf255eb38d51c9cb193a47530acda64baadc5f89175652d9923c0425b224696ca0824bd80005b238f33333d95ec4d1,
0x561a253675904c7baacc2048f65382a5f4e026fd37ab965caae502269966712a399b4ab717e245d39632748e8c81238aca5b32d91234b6564ba478084a704c2a5ed2a4081034b3b197600016c8e3d9f0ac1363b3c19e444567b297c0002d91c7a37d9eeacd23210f09804bf3761b1ce74ac16782bc15b0ace5a3ac415ec2af,
0x49360001f323c02e016b32fb3e826cac6344221510688856019a88f64625669170dfc9c45da2ecc396c4f4ca26858ea0434e70c9d594b6648f01096c891a5b2a4759c8cec67c044022ea7064d80005b28ee41d35c8bf86003020448c0cafc0b59958cc466432f33e559022d113abd959ccf71338919626b0656133b97d225b,
0x51a482c0b8b3f589e9f74fb31d40869ce193ab296cc91e0212d91234b6548eb3919f0c9b0000b64c0816a67e33e49164604e32711764c4f67d254933ec75021a73864eaca5b32478084b6448d2d9523ace467c326c0002d947723c105883a6b917f0c0060408918195f81700b5b3ec3dcac738eaed53929c85e7af1d780bba,
0x4ce066a2312b3491646022e2719388bb45d9aec989ecfa67db3f076a64e1da0ec88083ba2058f752a499f4d0b1d4086c974e70c9d594b6648f01096c891a5b2a4759c8cec67c326c0002d944223b91e082c40f20ad074170305b3f958e1820cd077c35e1ab0d506a034c6cc3701c48dd29524cfb3b00002d946f221119c8e0,
0x59f0a941ea8f714e099633500005b260a6b9181110e89444d2258bf8d0109a2b18d10885441ab00cdc11067fae9d598994187ab296cc91e0212d91234b6548cb3e15283d51ee29c132c66a0000b64c14d72302221d1288962fe1801a006a60a9ab0158c67008a044421e99467633e00002d91c9221d12c1101ca2bf59feac0,
0x5730b8d5c58ec1a0266a25112148f6462566922c8c045c38e9c1cdfc9c64e22ed1766bb20f78754396c4f67d2a519f89524ca265933e9a163a810d39c3275652d9923c0425b224696ca91d67233b19f03d51ee29c193600016ca2111dc8f447820b02e060a6b91811a041325631a2110611056033fcd26ba45cd1005a00994,
0x423010f34b19a52a49944cb33e00002d94161828c085fc300181910e879088b4115deb4439b0ab158264038fa98c1b64be2510d7158ac881b23034a36ce5352b099820c1f0a9ab18d76a1c4faa70d384ba65d02e7085c4154c6a6514e0c7567c2ba566424d58300005b244a0e391242e060a302b40cd521525602b18c9cba3,
0x52a4081034b3919d8cf857aab3d936cbb0000b65c4844a4422ebda10ac0326a20c1ce00044217f0220387683ab1822e110442a220ce0d054ca29c19f000016c9828c085fc300181910e8a20880e5070cd062152b30d70aa1560265132c5cf4bd81f99f000016c9828c085fc30018191441101ca0e1822cd055662a84812670,
0x491646022e1cc538c9c45da2ecd76420b6278f647ac3d467d34099f8d0367f33f44f022b143096d590aee574ab955c6adf56bab5448cb415992ca9652b2658eac71618b0b583ac1958422f113abdc44a2244cb267d342c75021a7399c4a8e66d2adc5f89174e58c9d23a32048e2b296ccb6448d2d9592e91e02129c130a97b,
0x59cac26608307c81822c4528a152a295259580005b2bae0e5b590728389224b4309d425a44c2b204bcad6586b2ec00044622510e887843e0e591111c0d0b627a7ad3d0c75021a73864eaca5b32478084b6448d2d9523ace467c326c0002d93022385a1488a5590000c046043050e55a1288a5593419a0ed0425d923c8c4acd,
0x47283896872b04da28a711e2b21a186e42249188ca6c88079b37958c9f54f2270d384ba65d02e7080c3bd68527ada162485842bed584c716382bd84469946712a399b4ab717e245d39632748e8c81238aca5b32d91234b6564ba478084a704c2a5ed2a4081034b3b19f0af565d80005b2e242252eb9a1aabf30f178470c33f,
0x5a2099467633e00002d930220b110e89444d22591443941c40e18724d111ee99b9a0ab9d5601a20268b9a5cc2b19a1ecff4ca0c3d594b6648f01096c891a5b2a4659f000016c981105888744a226912c8a21ca0e2070c392088344158069234404f426400044a226822038b687b3fc1de64a08803a12a200016ca21510e896,
0x5238aca5b32d91234b6564ba478084a704c2a5ed2a4081034b3919f0af5567b2ed93600016cb890894d15688b4394b2d130000b6510a82c443a2511348964510e48728d145601a18cd2651098043c1ce000442a21d128387689ab00d6e69533805a028c1174a929c0b9e97b03f00005b288743ca288726d125630450222669,
0x4084b6448d2d9523ace467c326c0002d9302221910a66768b19441e2ab268a34489764a224291ec91e4623989c74e0e6fe115896d38c9c410587bc3aa1cb564313d5dcae9571ab7c48cc88658b3f1682b325932c75616b062692965584d08117889d5ee225112343532cc75021a7399c4a8e66d2adc5f89174e58c9d23a320,
0x4cce66f4ca33e00002d91ca22190e83921c8045da3218362605eda2ed1611689755ecb0b5612299564ba64cb2bd5a2a00016cb89072ad18624ab1d3929c85e7af1d780bba627a67d8ea0434e70c9d594b6648f01096c891a5b2a4759c8cf85d3326c0002d91ca99987d0d17627a71087c46222331d40869ce193ab296cc91e,
0x56ca91d67233e15ead1564d80005b2e243332219a3a64a52e03a1542ac668db4644c8b1056c30f18886eb0c186d02f699467c346049eb0667e2965a3422d57b0a0164a27958e2b0961a25c57ab4540002d9712199910c3e968e296cce2b8a08d00010e888f08b0e1da3664a68783a400089444d2214716d1a563041c22210f,
0x59c8cf8021b1d539c3275652d9923c0425b22d9523aa58567347d234c9b0000b64896d2068b296445aaf65612c35a3a25c68f34555ea00016cb891a3e8992762b095acb0b68509753c8af568a80005b2e24443b478e60cfa4f6271d89ed1c67e296445aae957b2cc9584b0d12e267d8ea0434e70c9d594b6648f01096c891a,
0x55aab3258a2c3160e99f2511a942a6ac64e1270d328ba65d02e7082a9f522c917c8c49e453812a89564ac259a794d8e44564434809a2a59627a94d9c8cf8021b1d539c3275652d9923c0425b22d9523aa5848d2b39a3ec9b0000b6438ed215988a5d9ba6721f193454b26a50a9ab193849c34ca2e99740b9c20aa7d589ea53,
0x5594b6648f01096c8b6548ea96159cd1f48d326c0002d94700fbda46461650b3a511a88b4cf917d4e04aa25592b09669e56332954d8e44522c9189910d20268a9653c8c4f529b3919f004363aa73864eaca5b32478084b645b2a4754b0ace68fa46993600016ca3802e2d22230b2859d2ac138fa9594aac6652a2ba55b4ad7,
0x561ead837686dca4260131a2afd0fe0d005597f46b8ac51b230359cac26608307c7741800d826359c4a8e66d2adc5f89174e58c81238c9753826152f695204081a59d83b43310f3558c9c24e1a65174cba05ce11a8ce49f51f1b484dcc6cb5769cb5582d223639114966c8869013454b29e5627a94d9c8cf8021b1d539c327,
0x5584b0f56c1bb4366ac769185f02f21ae3659b99582d2252ab19933ece2547336956e2fc48ba72c64091c53826152f695204081a4996c9723519c93ea3e322c91893c86c7222b221a404d152cb13d4a6ce467c010d8ea9ce193ab296cc91e0212d916ca91d52c246959cd1f637b1c18e2d2164d80005b28e069222619acac2,
0x49584b34f29b1c88ac8869013454b2c4f529b3919f004363aa73864eaca5b32478084b645b2a4754b091a567347da4ac9b0000b647e03e20b634995826e844586988c49e425512cd3ca6c7222b221a404d152cb13d4a6ce467c010d8ea9ce193ab296cc91e0212d916ca91d52c246959cd1f692326c0002d91f0b495a16896,
0x523a32048e2b296ccb6448d2d954e09854bda548102069265b25d23c0426282b39a3ed20637b1c18e2d2165d80005b26be0e5b49d57e62a2f08e5467ece5613304183e3f845091108f249f563b3a511a8905482b052a29534cfb25c7ea47a34204c49446a50a9ab193849c34ca2e99740b9c20aa7d48be4624f229c09544ab,
0x46c8c0d672b099820c1f1ef254d31ace2547336956e2fc48ba72c64091c64ba9c130a97b4a902040d2c501ec2b193849c34ca2e99740b9c627a94d9c8cf8021b1d539c3275652d9923c0425b22d9523aa58567347d234d20637b1c18e2d2156bb491976c9b0000b65c6e82d6942b211308966712a399b4ab717e245d396327,
0x539698566d325d56e2fc48bb3b08c49e425f1aec85c47533f04a8944c8869013454b26a50a9ab193849c34ca2e99740b9c20aa7d589ea5367233e0086c754e70c9d594b6648f01096c8b6548ea96159cd1f48d34855aed24692b26c0002d91f80f89a52ac812d889d614af4561349ca3062e55f97e50fe0c80510d7158a395,
0x4084cbb64d80005b2d2b5609b2d11817822c91893c86c7222b221a404d152cb13d4a6ce467c010d8ea9ce193ab296cc91e0212d916ca91d52c246959cd1f64d80005b23e369500dd58656c6708cb06185d52d6884c38673837cabbd5b6b4358bab0958ed270d793a5a50ae90d586a0e3e6e869301a410297b4cfaaf59c6a8e,
0x5c4a1cb222b4b4a2e897149accc0001cb71b111da58ac868622595eeac259e2bb0e602095e9b4a5a54c7163831bda42c88690134558ca594f2a70d384ba65d02e7080cc4f62829614a64cb567347d9f0ce46712a3939c9cb66d0c805f832764bab2923c04355bb1d54e09944c2a5ed2a491d48e246922eb665b2ad90102069,
0x4b5ad32061989958a97e497a4b170cb821c5a9e53029824b425b9a56cbb65e00002d888441f8cd0a9c4f419934c54f2cdf53526053049684b734ad976cbc00005b110854e27a20b1a604cf1162261590d2e696a2655eec6f63831c59760007129130d801c60e5b4bc99a8971152bdc000e250e5911da5c4cb11422595ee000,
0x451ab2c1382c594c2a67115abd12aad2b64d80002d83f144207148884493e81dd9a6aaca5b6adb16d6bea447af4d8fcbcf5e800007e244435d153866c5ac2a80e40c0c55269a2b00cd46b31ec908c000116453221cef0799303b4cc06eac32b6338557aa8e671a72c7523711ac8e1474094866d0000eecd0668534e1a5ed11,
0x507e5aa19a1f40eee55369b2a04bac5ca1928c545ca32f1938c5c5d4d3469995bd5369ef4e7a73939a2de627a75475635b1d12b2da64a7a321190cc1a08b046a4ad2fa929493a4896f2b785bb83781b80b4044b4c58ccad7585096da6094c45122384127305762cf13c69e70f69c695ccb2d5e9b1f979ebda1562d0855cb45,
0x4112d31546a755a6ed3654134d52aa1ed38d2b9965abd363f2f3c51ab2c530a99c456af400005b07e28840e291108927d069c2b296d2b685b3b13d11cbd363f2f3d3c69e7530a99d9360001f8a26105654e27b1548aa0d37046a9e8112d314a70c5d364c4f1748bad11cbd363f2f3d3c69e74aaaa099360000b60fc5108898,
0x4e34ae6596a99d4d688e5e9b1f979ea61115abd19360001f887148884493e88b70b507d316b9f90aa4aa169e2a1970ad3a00016a86683322d40b5c65c33019b16b9a76bfb562800066833216b8cb86603362d70ce1a74acb1ca0cfd256928491ade56f0b770448000b547d13c48ccda72acb1d10cf5256929491ade56f0b77,
0x438a44422493dc6642dc2a90cb016c33868c9690b4c5ac19b34f97d4d3354da28911ebd363f2f3d7a09cd4e700007e28a62221ae89ee2dc2a916b066c88769e8cf17d4d3354db1995aeb0a12d97f557e6241b20e3c67ed3b0459790110087451223d7a02093982bb1678bda146acb139a9ce69cb36d504c4f538a79d3c61ed,
0x4bfa0cc636b4f867833919c0e606c833f4510824e60aec59e34e59b6a82627a9c53ce9e30f69c695ccb2d533a9ad11cbd363f2f3d4c222b57a326c0003f11c607147284442249f445b87e23e99f3c22255219602d86705af69fa20558aabf53217f44b6b0a56bb199a7a2093982bb1678bd363f2f3d7b4a67115abd00003f1,
0x53582cb4d78b0d3dec4f538a79d4c2a67115abd14d688e4f187b4e34ae65968634da4ad057ca2897a6c7e5e7b26da560001f88e3038a3942221124fa254f2a93505596cc65c0ae016fe00042696a8f325a82d70cdda80ac60ac055cd546a3088843c3f21f5334aa6ce4a7216332ba95d2ad759a2cc161429b14b096cc6262c,
0x55649e70f69c695ccb2d56134bc9a2c505679b303048a25e9b1f979e96e64db2ec00016c1f8a21038c4462223508bc433c55fab2d102bfd5baadd1a76d40542b4fc11c5dd04334f0544b3b4e734e59b6a824ad263d9c05c519116f80e4ac4490247d6dc31b5602a78b0a97c1768658daead157f88e15f053400c2b0d35c913,
0x514488e1049cc15d8b3c4f1a79c3da71a5732cb57a6c7e5e7b26c0003f122607148944f616d1f10b505503f220a8c165aa6a2313d4cea614472f4d8fcbcf4f1a79d6d42e9174326c0003f144c13d8a9e82b6a18ba9a822e8698b4e457ccdb5410afd89ea71535b4e14cea6114688ad59088e4b431bd8e0c7159608b55e89e3,
0x4eee54e27a16a8b50d47018157990c97a48a0b5c000baf2229e2c9ead465422e0da88cb5115933da865be0392b105d298f4c725f12b0955490247d6dcb6a18d8ba1122bd24b72b3d8a06cc0c108b55e89e70f69c695ccb2d5e9b1f979ed2b0000fc51081c527b153da8aab61b0ab5d596c661c32a693709b65beadf16f6c4f,
0x4674d474ee2761a60d466a2aa085142276a122417a288e448af492d0af45960824e60aec59e278d5649e70f69c695ccb2d56134bc9a2c505679b303048a25e9b1f979e96e64d80002d83f1442071888cd484eab230744a7a565823467aa62494a48d6f2b785bb82254f29814c12a09936d2b65db2f000016c1c618091be38e,
0x43746ef56c2c3c4127305762cf13c6ab24f387b4e34ae6596a2892dc23657c29ad4e22296a42bd1584d2f268b14159e6cc0c12f4d8fcbcf64d80002d83f14420718a9c5a96a49ac55801613272fac7d84271dd1334b4e3631f732fca20a6b4f8a7553a8309532b4c589e5dd562a48c672a9c4b3258925e92c495ae1970435f,
0x55f0a6b53888a5a90af456134bc9a2c505679b30304bd363f2f3da92c9b695b2ed9780000b60fc51081c62a70cc9a94a8a08e039c2bc6533399930d62ac029a19380303c11f3909c774ac34d632fca209ef4d7a6b85962c3698b13cc085e84918ced9be98c4c5a5f92cc9625bf0d9c68233a44722457a49680c69b495a0af9,
0x58a0acf36606097a6c7e5e7b26c00016c1f8a21038c54e6a5aa281e81490af194cd3e6b15602a788283c1213979996a090115933d58aa614f9a77d3ba9bc4ddae1d70634262794d857ec614bd0b0857ca794c0a60911c8915e925a031a6d25682be432c6d7568abfc4127305762cf13c6ab24f387b4e34ae6596a2892dc236,
0x58a06cc0c12f4d8fcbcf17fa5559760001f8a21087443c21f112872854f2232ebc38ad4d0392b10b7c97c490247d6dc31b6a5a9c45162296a42cb15e8ac2697b1409a2acf36606097a6c7e5e7b4ac00016c1f8a21038cd4c66da989918d39493248d6f2b785bbb529a929e30f69c695ccb2d535a9c4452d4857a2b09a5e4d1,
0x1564350444e3015412735a8a968]

def c_S1 : List Nat := c_S1_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  autoCheckSeg_sound c_B1 13 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := [
0x45d05be0392b1124091f5b72da92f831b6958000a9e3342d51dd905682c40d2080b485a62d620fcb44d5069daff5702d4e5432a154c633f2ef0cdd2aa98e4c7ab1124091f5b72da9a560002a79de06685aa415a0b103482068b353d596cc45c02b154ca98e542aa1931e0002a79de06685aa4162080b440b62d70cb0b4cd4e,
0x40003f1712913038e54f5d793ddaaa5dd532822000082b4101698662d542eea99010e000415a0b0b4832f6a998d14c60d00002068b4484d196b549a743455c2adfd6e8b721a0263958892048fadb96d45854be0bb5a560002a78cd0b46d510472b14bc8a63532a9918daabf312182071e36f565a63931ea6e2bd24792aa2e7,
0x52aa98e562248123eb6e5b534ac00054f2d5b558c74b8906aab15aa8d536a90a8967aaec3980825a7ac6d3040dbd596d5119e0ce4670d4f13589344b622b564089c99630154128053fe9cd5e9b1f848cb06129899d62625d6332b5d618bcf17fa56d31c98f12cb381616a6e562248123eb6e5b515e923c9551738ba1976d2b,
0x4a62b53019004d586a8966d261d3100002a78a009ec7993bc9e20eecd581412b2070822b565a99d370b7c5bdb13c71e38a632b55511cbd363f2b3d8a0b291232c184a6267589a7813c825d6332b5d618bcf4c78ba45d02596702c2cb7c072562248123eb6e5b525f0636d5665db26da560001f8a37c38e54f5d7b55d508b83,
0x4c566123228a584f02b45640a086c239f1c22b2c70c9ff4ff27c93709b74db2df56f8b7b071832c1709584c3a62131ed5665d8000898bbe5d12f017a843a21e10f889454f2230cd5ab6abd2a914b0052014561aab93fc00013f0cd4b5a7863bb89e8008d5a2a4321404401300013d0ef277713db5645b4ac92b2ad5157a561,
0x524091f5b725f0636d514e6a7393a0c4f4f227818ccad758635585d22e85b522397a6c7e5e7896d61624d58309ad626c9b69580007e238c301071ca9e334224a0a8b5ad5d086afad51e3b81e90ee51448905e9b1f979ebd10000fc50ea7c03e89118d7882a40d0ce0b5c60b6ae2b0c0780282b99545ab4d596ac0e506ec3ae,
0x5596d5e5432a1531c98f562248123eb6e5b53559aa2d2b000153c6685ac2d7357da74b805ba80006642d719a16b865c3382d2b57951e1081e82b197d6ab3550b03d820d5c54d8824e60aec59e8a88c680d26a734ed7f6a851c78e7071ccc41d02e21120bd10d19b815aab0755922892a89554c7263c4b24e867016f80e4ac4,
0x421610d084041da0ea8f3310ec07a43b94b4000022c88443a8e387287c03b320a903460b6b20f4151ea9f085ae6158cab3550b079840c1f559000022c38c30121d471c6043e01d9866e60a6b1977d4c6086000168905481a68b8cb5ac460653282bc0008206869698662d612fda9901460004163464b4832f6b034ed7fab81,
0x467ed5f6ae8a184d624d12d88b159029229fb36d5049ef163b13daa2d5b6abb5594dc25956215e85d22e767026392b09554aa248123e91e5b72da85d088e4b43140d9818258e2ca5662b4c1232c184a6267589868cdc0ad5583a7804bab0b55927918ccad758622897a6c7e5e7a5b9976c9b69580007e28840e3953dacaac6,
0x57a4acf3660609616b314f0078ce24ae55952ac93c8c6656bac31144bd363f2f3d2dcd656a6326c00016c1f885a910833630535a462eaca4d92da56d0b674a72a3400054e27a8b6dad0cd3275096d5ae00033205a8c04bb0713182905ad67296253122800000193d5acc6225c4830958ad636b23589ac2d6019c8ce06c836f,
0x589eccd12b8afdad0c61546aa0d2962be69829a911cc503660609662246583094c4ceb130d19b815aab074f009756161e33892b95654ab24f231995aeb0c4512f4d8fcbcf4b73595a98cbb64d80002d83f14420cd8c1682c6b50a58c56bec064933d58aa614f9a6f170e393627b335ad02bf630aa3457cd30535359d11c891,
0x5594bef5f82d7d3faac34d7244d3582cb4d78000a9c4f72a90b705aad6e561807d0f654100009f850076613e13b8012d6d2b180c557aac35512d4c00027e1401e20eec27c00213bdad8c4f15fb5a151a2be4472f4d8fcbcf4ec27719360001f88e38c0854e41693d5ad629656418ac4960c96b22b158e8a614f9a6f170e393,
0x4b52d7356201d80e80782e017215025c11928bf85ca3201938c045d4d716b7a73539ccdb54134ac00054e16d13dcf807c63f11f40fe6d725652db56d8b6b6b827f400054e16d13dc5ac5526b8ab11adcbee561a6b92269ac165a6bda560002a70b689ee2d62a90b71ae0abe2e416a4b0007a03281040007c63e81fcc5aed6f,
0x52d088e5e9b1f979ec9b00005b07e216a44235d81160896a3a9e53029825c12e0da56cbb65e00002d838c301237c71c54e19b93d1aeaa9d4aea5714f2d736b5b5a9ad29814c122892d096e0d19b815aab075e9b1f93c09e46332b5d618bcf6b2b531a56cbb65e00002d83f10b5221066cd7454ea5892c200008b22110ea60b,
0x471ce2436013d50545aa6bc893c346ac837008ac4ce25912b894d5aa24657b2c4d616b075832f4d8fcbcf65d80007e2e243bca0a8fa644c0e3b5e0114c4f0462e0d11cbd363f2f3d4b2a5f4a62a35ad098815f8af99360001f8a2149ea3376bbb13c57ed68630aa3457cd755c1b5d1aca9e44f031995aeb0c6a61b3030496e,
0x44d2258115229071eac863f88e512c8a744cad2966eb2b58aac355f6af756131c58e0c6f57a9331a56cbb00005c5c486c03bb9da85b4d2b19c206865e8550e335e98fe89956135e18fa38f1b18e195965f41c231e13e49b94dc26d96fab7c5bd827d89e88e5e9b1f979eaf54a72631506a8d6b4262057e2be64d80007e2604,
0x452c26756b895c4a6ad51232bd9664b31589ac31616b0758335e8c565e6064824158a9b663a27cd3789bb5c38e4c7183601a135e5aeec515590afdad6d68546aa0d3269914c5262129c94c4a58af914488e448af4d8fcbcf5e929654be4d256732ed9360001f8a2151bc4f56bd820cbb0ac455f2aa9546bfc6028ac0532283,
0x556496d4512965af81a33702b5560ed7b649a22d796bd15e92f4179a88c5e626057a6c7e5e7b5d9936cbb695b2f000016c1f885a85b43340e39da8a9c3326bea9e4674d564930ced3029824b3a5b5a56cbb65e00002d84f443a96adaf810f56319b821aac0125842c2101073352b2151e3d21ee8974346bec6331b8045e519,
0x47e216a1c723789e8b9e5d8389975e43e43aa1e512e3943b50ccdafca82113b13d5909d6125851821aac60970510d0669a084041d5803f45479a58c1e3d220582d5ace25b562b37d2fc9654b0a4bd258b865c10dd14f2982447297c48cb06129899d62622f57b2b384bac6656bac316161c937e2b756321e33892b95654967,
0x5664ab24b6a2894b2d7c0d19b815aab076bdb24d116bcb5e8af497a0bcd4462f31302bd363f2f3daeccbb64d80002d83f10b50b686681c73b535fc44eac8640092c28c10d56305482886a834d041d580a8f34b10647a440b6b3896d256a92535257d2bc95c044af49144bd363f09184a622f12eb1995aebcf4b3a5b5976000,
0x5aecd2b65db2f19360000b60fc42d42da19a071db0063a5c4835558ad521512cf55d8730104b4f58da5fd1b2357daa8d5319e0ce4670d4f11589ac49a25b564145844e30166daa0939ac4f12c8ba5aa2ce04adadb85fe2e86beb5f911ca5f1232c184a626758988bd5ecace12eb1995aeb0c585878ce24ae559507d4e42ae9,
0x5b04ac301a0048acc52f55ea9d59b49494e508a05402481408959146af75842c35656b3e000072c88ad8153cb37d4d425b56408a45d0a6b174b13c5049cf6bfb5f12da96712e868d8cc6e0117899d5ae25356a89195ecb29589ac31616b07583260911ca5952fab39af6c93445af2d7a2bd25e82f35118bcc4c0af4d8fcbcf,
0x4c16d844ae29e54eca600d92584dd424c685ab21b049814c12c2114ebd363f2f3db02d2b65db2f000016c1f893d05b443a21e10f839644a2a7360d6e0ac4565012060830302881245e25842d1964cb1258a55f2a8d3a826111b891047a29914189a44b022a4522bdd5f6afd5822c35622b15595acdda5600016d072ca9c447,
0x5b028a744cacf9666b2f593ac79622b0857bab098e2c70637b60114488e52ca97d5ea4d256735ed92688b5e5af457a4bd05e6a2317989815e9b1f979ed7665db26da560000b60fc42d42da19a36182acac63532971580aa1000045871c38c1ca1e2510c8961c30e287241106c2ab00d4e64b20d0ee4000116442a0f5054896,
0x4d7ed875660ed4824421210192cd3c6b06c2b611542abc68d346c4101ec0ec87d83a21a40dc9cbce3270b3911c08dc26ee576ab9d5c4ae856f2b515b21b22909440a0851927e137c9de6ea1518a384c622c13f0a544ee24c44c16f99b6a82685ab200e4c4f55909295882e96ab338132e9954be255124091f5b70c6c5d0d83,
0x53e49d84dc26d96fcb7d5be2dec14c09f0452609144890448a9654beaf52692b39af6c93445af2d7a2bd25e82f35118bcc4c0af4d8fcbcf695b2ed9780000b60fc510a3356c52bd958422b44c2bd4000e244151af8892d89585ab084b28970000710fa66bc223b621584cc86bc13a5996be757a80007e2e2441620a8fa6779,
0x58e2c70637a6095ea4d256735ed92688b5e5af457a4bd05e6a2317989815e9b1f979eb6a54e16513e00576c33629aecd2b65db2f000016c1f885a838cd8b685b605132ac2638b1c18de6ea58386c95aac523702fac3463dc1eab5707babec6c4b621b0e3615658e1811c4ce67025612aa95455929e59665f44dd0225940a67,
0x54d425b53cab212da96712e868d8cc6e011488bc4cead712b894d5aa24657b2c4d618b0b583ac19b1630156526cd538a714d82da96d2b685b38175b0cd8a6bdab39926d764c0a60979abd05e8af49116bcb4462f4d8fcbcf5e634ad976cbc00005b07e216a6c629e54eca604ae06c84986ea564342c494d81453a265610ac2,
0x5b1e9816c700002d81710b5b6508ba88f0d59b94dd2d8f00005c42d63eb6c991851221af3729ba5b1e0000b885ac7ded92245223c3ba0000b8ad25b7c3eb6c892311201df00005c5692dbe1f6b640dc66ea00005c42d68e16c79b8cdd4d8d6c62f4d8fcbcf00005b07e2d8e372918cdd2c665e9b1f979e0001f885ad1c0d8d,
0x511c1c6225b65c7f2acc23c0fdc8ee6850e689e4e02ac85f4ab7c4ce25b12c895c4a6b081232c75638b13585ac188c045f44832ec0001711f69f4cef266530118116165fc2ff18002226060e3b65989ea5f52ca7d93ee9d14ea27613b8c9b00005a8fa64f6416a215b2a45f44806b558ed936c922308b26e50d506a034c6e9,
0x5584d8857a9345910d97638b1c18de4e856b0000cbc8e03e9a21110c88e3330719b32d0b6c0b621584af5268b221b2ec7163831bdb2c46220399c53e89e04dfae5972ab94099847989e9d14ea13a15ac6ea4e6a7613b846022f86b512094e4c9b26c0001711f419787dab573bc99951084f530236617c0b0d66e8970000886,
0x5b2acb24ee27608c09814c127d93eed9437527453a845f0d6a24139ad2b65db2f19360000b605c47dab573bc9995b36ac85f48a5c4ce25b12c895c4a6b081232cc5626b0b5833664d4a1532312b18ce49bd4faa7913869c25d32e817384151f18f619649dc4ea274539acbb00019791c07d36e69de505a884302b669a16d81,
0x577c8a056b1ba93a29d44e6b66c48c25312b8965616267589afa5610b060df9bd95b4b140ef9c495cab2a0fb9c955d4b364aa067cdc0ad5583a9d88c445f0d6a241a56cbb64d80002d81711f6ad5cef26040e3844510c82d6ce29e52ca95e246a551b2019f3891b815caad55952c1db32462338a7d13c011e6cc313d2dcd9a,
0x4ed47993c51e10aa6d9f5660fdc80e3dd342a6fd37ab965caae502660003021f842226024161da912838f6cf32204f24fe58e2c7400065e0e3999912ad9d562014c0a20502c9866154aabe36caa8d29e94c569a9a1a62b03567257848aaf6209902ccbc22d4e026fc206ac8627b59c4b6d954ee27613049f64fbb651778bbd,
0x5a729260001f44f123336d12a805925722a1a73400077927a1e74006da15622fc56c0b6c5b12b294faa7c6cf95e4abc03e0182b0d22497a4a8253929691648a8b905ae2be4e8a7512a8d2b0000188fa62803e09f14fbe4f56d00210bb6ac455f31e58f459518d0c9466c31717dadc063832769580000c42da3e09f14fbe766,
0x53a29d44e6a551b402213a1abcd6a01df3892b9565419f3702b5560e9ca0d6a2819360000b605c47dab573bc981038e1116d2a78189ed9c19db37d6fc33a4fb27ddb289d14ea06b539ac9b00005b02e23ed5ab9de4c081c708896a5b48a79498a4e4c9664a6312605304d2b65db2f000016c7131f14a9c4f40888cc8b50da3,
0x5b1cd944482280dd41ad4e52735a56cbb00005b02e23ed5ab9de4c081c76d429e5966a675bf313d9649814c127d93ee9d14ea3699a56cbb65e326c00016c0b51f4c9ec6042a713d071c5aa6d3b13c114926044a7d93ee9d14ea326c00016a3e993d8c0838e199b6993c0d9c62782294d4926044b68db489f64fbb6515ac6ea,
0x5322a8332580009ea38e4431f4510ad703000e20fde8a21c30e51b568855632b001de0ed327a53132264b00013d471c7d1442b5c0c003881c30e515f4daa685b609b02d684c431bd8e0c7100013d51c044a0e3072db52c9822b0ce9af833b6d3b6993e8da56d0114d2a82210ef867ce867123702bcd5caad55a82d01654b07,
0x5b04a046ab34ad976cbc00007188881cb2d5a219b60ac85f488d8456af757c2bd197600041510e887843e2221fe88941c56d7acb158428a6c08000f141c6222b6b9588bf25f8b5a1310ac348b244857cb5d48ab4ac0004f516b0b70aa4dad33784615649dc5088000c045ab4430e55b58ac60b40454d6e66c56019441d2daa,
0x5552dad5fe3015408ac54de26d86c0b834dda49970e94c6958000b564f53e816b9b62a7f5620bad7f4aa96d6aff180a3640d685fd58e1fe0be86bc3501a63961b24dd0ac14a61b914f24625e9a5d92e4c884538a998a0be8685ab204b8a7653031bd8e0c7159f285943033a19dab153789b61b02e0d3769265c389693b8b0d,
0x4b5e3e61f419787e03ec5aa2da07c43e41c71810b543342d4b6d589e2bf6b42a353102be4f427ad9360004708e38c085aa19a13d5b6817d4a62b1d4f220719d35593ba33b0bb87f9a56cbb65e00006643e632e0fa07e03ec5aa2dd87c838c30116adb66ac13861cb03be205000234d2001703f99f107dadb253fab105d6bfa,
0x5b6e9e30001110d7488444c22985b87993b51e2ceec5522d619807d433643cb6e158c884442ab01a0e6b32109a5880a404211901d74eba15f525a000044435d221114c38e16e1e64ed45522d619807d433643c8e41b6eabf31b22081a863800034e4f325ac4260cddb6c9d00f3b13d58ea6b0c08cf953896219d05dd936000,
0x43d6207563880c95a36118096f95049d04e7a73939a0726278d915882e967025f124091f5b72da86362ff17429e5b6adb44dc0e0473639c4f585dc9661fe4f1a79db6696e4b427a1252c9b695b2ed9780002d7b4e48886ba470a34c7cc65c3338fc07d816d5aa37b16ecb6844222607c8d0a6dcab00ca06a034a83b029c144,
0x4db46e30ff08004020005bb0fc11c28cf1f60fa90343e40b5b6ed8fac786da25394f29581c30e09b72db34f3a78d2dc9680d2926888c6e238b1cb0e5a7173651b25252be54b925d98a09e8695b2ed9780002d7b4e488844d470a34d20090a479199c7e03ec0b6b6e818cac5313a20110287f55f98783c2711247b6e1b6c638,
0x44028a7685a2517c68935f122497c28975f336059108994e3afa0522b2f5f4b26c000b7622693d85b45502d50cd1b7ec4f4f227804029c764d80016ec4f616d1540b54334443b6f94f2a9c5b5259d2dad2b65db2f00003e632e21d49e833216db6f55826da368066c30c8a711e2bec4a0b085f4800089a3e56de2b1c3421a6,
0x541c9f24eca6e136eb7e5beadf16f609f6df88012ecc50644226538ebe85832c217d2cbb0002dd889a4f427b0b68aa038c2d53704d92177560ab1db761fe10008058a0dbc685a2517c68935f122497c28975f336044a0b085e9b2211329c75f4229d7d20005bb11347dc81a1f60fa9b80c4f4f3a78c9347175609b908c4dbe,
0x52ce93749984241d4dc2100a2617cec8844cafa538ebe864d80016ec44d27a13d85b45506e1afb07724605d28ecc8c6a791038ce9b60d56530a7753b892619db7044008985f3b6052ecc50644226538ebe85832c217d2d2b65db2f0000b7622693d09ec2da2a80e31b8439f565880c70cab4659b70040a95b2fa081d8eea67,
0x42dadc7358ab002c288954b2754d6600035e15447d8662453364cb5c6086e30e89b74d0b44cafa1128be3449af89124be144baf99b022515848a256562915978a9967cbd3453afa400044d3339fcc7d816d2d7b7155826ca36d91188ac9684b380011bc170333a33c71adc45f6109c40e443559277488cc51333a4e5964968,
0x45d2d2b65db2f00003e632e0e30c0455140fb7254f2cdf5352a345d02e9695b2ed9780001f319707186022a8a0b1b90a7966fa9a87bc3db6e3371484ecb54b712c49664962231cb4e2e6ca5f322617ce976148acbc54cb3e6e209416108a75f4b1413a89d54eba8345d02e9695b2ed9780001f31134cce3ee42693d0aa23ec,
0x552cdca1ed902c7bccb5246b725b90c7222f06b45d0a8d4eb27553a82e944c2f9d2ecb066e2229d8a06e32479c34512b2b4f21188dc8d0b44cafa1128be3449af89124be144baf99b0296d22b1b6c4a0b085f4b4ad976cbc0000f9889a6670b59545b9669a560051911269600021e4f88d643040e4db94a794b2a57951a2e8,
0x4fe460a199b7414f2a936b9a5a12dcd2b65db2f000011644221d50f28a61f31970a9c4f4305b73d616ac212da26000082d0e21af8892dce5640a84524267129891967ab31589ac2d60cdcc59e32ec0006bc3f91e24898e462251121b9aac844bb605584c7163831bd97600035e113038844a2240719b98a791afa4a46c63a2,
0x53a49d5695b2ed978c9b0000459108875443a1cd0f28a619a0fa0cbc3e632e1fc8722dd4334b41d71410f00004591088871c3b74d58066132a041c1e600008b22b90ea3896e92b00cc265408403d000011645721d4716dd15632acd536aa1627b065830c1749327815649e44e9275593600008b221d14c38c3010cd07d065e,
0x52a8c740868f48cc26625601ac95661614b7000022c88443aa1e514c38e30223846683e632e17f8fe63936eb2b00d6666a2138f753ba9dc6da373d566ac66ea256d3d09eb550b74d2d09e055927912dc00008b22110ea887439a1e514c8e119a0f98cb838a1c41fc9baa33a53c8cedba0c4f6e7aa6d52e9684b727813c895b,
0x484aa9f6ebaa6d52eb985633759baaaa16e9b749ba29764b927ad3d0ab2567aad55ac9e44f025b92d04d12760a9450e27312e093847622e453226567cb2b58d2c35610afb57bb4ad976cbc64d80008961cb6ec313c5d2d5617436f5b9ea9364d800022c88443aa1e514c38e3020cd07d065e1f319709e84f6305b75db9edb4,
0x559caf553ba9e1a56cbb65e0000d7c4480e2a3807186021ca18291a44f42a70cc9bb87140f533457d800035f11211e68e01ca182905a83e332376d582715373925c8c2000479a38105a83e0b81995bb4b6356516416c4b61026b5c53fa0002a70b689ee7dd2a937654f233a4930ced89e9d64e9a5508123d034b19895806b3,
0x5bba9540001808c1460433020b510c6ba43aa23d13238e2a79de0ed47763f211107d47663c00459bbc3d054faa3ccde10b08a2e657300003011828c0888643a9f00ef07661c8b77558ed906c88604e246cd446a23111648722d1161bb448d230af49bb6626061ab159be97e4b2a58925e92c5c32e096fc38b53cab9965aa58,
0x4b7ca824f7a73d39a9af4d70b345962c716181c989e5855620ba531e9874be248123eb6e18d8bb45d0d095e3af213b09dc0d506c14c0a5f64db4ac00060230518107de82d4431ae90ea8af447aebd10a8994158b68a9eddf08d2b18cec10852e2b0151e6622028f9079c4075f50cf150ed6355e34253b0a605b733806022ff,
0x40005aa3f19e24666de26278afdad0a8d15f326c0006042a719786685aa1f40e389eade10f0a594e18a796ee377db7ad095e329dd4c0af40c01b1959caf5695b2ed9780003011828c0844835f0fbd1c082d0b5a218d74875457a23c38a88544c93d0664de054503d02940e732b9a88ca2dde29a0060a9453f0d5b2555869ac,
0x48885522a82210a902d72252ec174443a21f11302d854e6f3ad8d59458b4ab812d6c40002a91540a902d73f8379953eb980001808c1460408b17f8c103916f2ab1d11e890446a2311160001f40f987dc3f032b1968cc465833005c5bc8a8a07a000072838c1c71fecf423861c42c91bc6acb1ca0e592569285bcade16ee089,
0x40003342d50b5cfe254f4160ce066c0b641037ad4cabfd69daa1531c98f0000cd0b542d72a78ce066c0b641016b9bd4ac56b0b58068e3461b78d9069600019a1fc46647d33e3a0b06703364100cb0b5ede964722311160001f40f987e066432b1980cc465832d05c5bd028456416e44b6b636982b280deb62129b2ec0004f4,
0x48ac8a7396322054cdc35f42b2193a22a59f2c215eeac26f6281d416a1b33084292a89554c416f80e4ac4490247d6dca0a4be0c6c4ca26613619e024c9f4638ac4d976d2b0000e3ca9e4485d29111bdaac85f48a2d5eeb2c57a32ec0007e422410e887844a21f111038adec55fa1fcbfade91b237a931cce06a896a52f8065,
0x592ac865f4b60537a9e04f0a78940ca07507a86543666108519e024c9f455927042266505cba55d30e9884c7263d9c0d5150703bc1d64094ac26fd4dc2e717415e92aa91e2df01c958892048fadb941497c18d889044a22d52f889da560002228e3ca9ebaf13e37bd6aeac929bad596aa01900013d89e87a113eb7b8db6ac1,
0x5bde2276c0a81d3100002228e3ca9ebaf6f82fadbd21ae61130a5aa4c6a1ee92c08aa46e230b23d9a8ad755b1514590ac916d11bc96646222b2950acec88363910888043a56aab7c53e50f268ab39556b0558daced65aaf56a6ab08506b2912489d45045402a89568462abd11a94cd54e03301680a003c0175a92b0ca64013,
0x48b244f22292688c44566440a405149e04f1278d432a1b3308428cf01264fa26819c0a6e1738ba158892048fadb941457a4aaa478450d6556aac1d5aeada58a2b389a2af652f93a87baacc1ec895d616b975cb10252b09bf4e0844d72ab944deac31584af46f83605a560002228e3ca9e78a6f8ab0960caf812488d1904dee,
0x52ca95e695b2ed9780003010e30a9c4f41f3197103edf4016ab0cab2b54169800050027e13e1da8010003278b7cc05aac32acad505a6ac916b1571be2abd6b6b5b151c2921410925662b29583336958422857a37c13109876c0a81940e0002228e3ca9edf256387002f86f3365ab0599ecd452a3355bd06c724992448c245f,
0x5bea409566102dbe86c7222918991029014515705acac96f9aaf5adad6c54729e14ee3d9268ab3852428256b895c492af6598aca5618b0b5832b095e822766d2531290d815ca2e5572c9bd4dfa7813c6a06503a86c1d4ab24e0844cca00eb52fae5dbe40002228e3ceecdf6631337d4d4cbb00022109e8e263e2a0b1beaa79,
0x572e650075a97d3821131232b5560e253585899d626ada58a2b7d63aae55952fa5610b0653ba9e18cca1b4f033513c4ad758632ec00038f27a182838e16a332a0b5bf0ac76c8878491adf40e6a5607ee4095cba6fd4320ea075a9dd4f0c6650da78000038f27a23807c46651f00f902e2d805b2ad24c12df7230b3449d425b,
0x41d6a5f4e0844da56cbb65e000071e4f40b519911c03e00b6a350c141c76fc8654be06d755fab44c22b001a88ddc484beb56413a04b258f67025f12ac2f46fa073d1421e15e4ab1c398da812b8fd87b2acc6fb9c48e026e9342ab05b3aa5652a1b9c8c445a22c11844b61335ca2e5937aa1907519641fc9f4614aac9566b95,
0x4382acd5638e3c67e5be22e86b17d60725370f648be1ae2740964b90ac4173ab31aa2ce04be256d2ae955490a48123eb6e18d8ba0812a79227b7d59bea6a36f1b75acead5585ac1d728b964dea6fd414a0e507a8641d467108f27d14eea7856b31994369e066a2788dcc45937386f0de646c37a30a5844ab2559ae5572e650,
0x541ea1907529dd4f0ad6633286c378c296112ac938211332803ad4beb97637b1c18e2d9733884793e89e0695b2ed9780001c793d11c03e21f02d5969460a0e320b1bf6c6913108ad61caf45642b097d2259586b1bd8e0c7165d800066833819b07188943323e9911016ebb06fd31acd92c680c09805ac40ab6f4b7ac8d41a2,
0x54beb970000e3c9e8e265ab182907eb551f5b7f59865f81a00ce12fc961497a4b125435f1a08ce98c8c62507283d4becbb0000e3c9e8e2619c20fceee7783e29f94664dfc6e637b04bc25a6fd37ac382ac72df06b00e43d90d713a1588acc6f933812f8957490247d6dc31b204a9e5beacdf5352e5172ab964dea6fd414a0e,
0x55649c108999401d6a5f5cba9dd4f0ad6633286d3c0cd44f11b983786f3695b2ed9780001c793d02d46644700f802da8d430537fd59638519fa4ad24e9235bcade16ee08900016a8fa276b199b7f959638719ea4ad24e9235bcade16ee0896fe1048812acc1ec86b02f8b945caae5937a9bf4e0283d852ab24e0844cca00eb,
0x830cc4cac54bf24bd25838b53cb7f880eacc1edb38035c17e563b7f4d96aab5672bd5b9ccbf669b33c9d4dfb6fcb089852b945caae5937a9bf507283d4320ea]

def c_S2 : List Nat := c_S2_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → EntriesSat a c_B3 :=
  autoCheckSeg_sound c_B2 13 c_S2 c_B3 (by decide +kernel)

def c_S3_0 : List Nat := [
0x523eb6e50525f0636d2b0000e3c66454f416a0fc67077841d1e510788484202140658e0355f97e51020a400020b41705a6198b80957e63f2fc836414e0004169de0f2884805c0cddc02cc25628df474e0e1064985072461c31f1918c58613316a83daa2a0e2e825f06500001c78cc8a9e33841d20f10908404280cb0172e00,
0x4d226b63528fe4e622b51400aa452e68525cabb9910d9d566ad31682b40598ac9488aaab2689b1d59e13309f05542c81734fa286d28418252fb54541c5d04be0ca07ba9bd209a70176cbb75dc000071e3325aa9990a9e60b19c0facef06600b5a37dc086241c7aafd50a880562b808672338543b805c00a0e2df01c9588920,
0x445a26712d894c48caf6589ac2d60cace65d800110882d222237888c1c77032b2045a2531232fa55ecb0b5832c544cecd66f6b739b10af55673811582bbb0d61ba54be66108527d1be44e867013a87ba9bd56b32ec00038f1992d54cc88e02a7982c6703eb0b62d59c0aabf30997e50fe0b6051380c87040321610684186c0,
0x5b2ec7163831bd6189e033884793e80001c7a0b48887e40e5389dc14acd222917c8c26c7372ab054ae6cd7032b5c4b2b0c585b821436a5f4a12ed976ebb80be000071eb554169f4c8881ca1f5ad5c2d8e095609b1cd9aaab5672bd558418200022116aa1ca0b60719c1028e6f6acbd62adf20000e3d07e54f0e5b81d59022f,
0x4cce16d424b834356ac737485fc2eeac170428652aa9a066a1b1d556d45503a97d59caf556127895aee0a703904d3805be0392b1124091f5b728292f831b6f90f755983d95cbae588129584dfa704226b955ca26f5a560001c7953cef01c61f70f902d8e0c5c498e950c0d500016a8fe65a82d12134672e0b12dac29bd8ac2,
0x5584b0b703896c82640b1eeab307b2b945caae5972e9bd4e027813c49e3503a865436a5f4e0844cce211e33c04993e89574c726819c0d5150737c81de95507590252b09bf2e80ca0b7c072562248123eb6e50525f0636bdb695800071e54f2249118cc43383bc3838e66aee25dacfcd6c2a821605913e80001c79124c161c5,
0x5aa2a0e077a5541d64094ac26fcb7c072562248123eb6e50525f0636d2b0000e3ca9e7791f820fc88c6bc3310ce07c43e41f02d59c1ece8562a201104abf70118f9c1a36130f0d1c68cbbb1d38d9070c34b563afac3661ae3749bb4dcce0c66a92459a8ccf2351268d8e4446ccab61556ace115ab5da8ab0f57aabd1c14bdc,
0x54beb974aba56d31c98f4d03381aa2a0e6f903bc1d64094ac26fd4dc57a48f25545ce2e82df01c958892048fadb941497c18db1bd8e0c716cb99c423c9f44f034ac00038f2a79de438c1ca7082b1510287f6112afc7ba6246b017f468e3460d80e3c6c834b563afac3581ae4dea8655649c108999414beb974aba639340ce0,
0x471e54f3bc8719c22ac5440a1fd57ed602fe8d1c68c3641a5afac3806f356d2c484d6deb634b0887bae0a56b9b99c1e1b30bc85e0dda6cb560b7a092245d22c91a89344627059108d8e43a644111054450f1458a355b0262555934559c22b6f63515676b2d5962c3d61caf557a2b0937a9e3503a83d432a1b5592704226650,
0x4c0438c32e13d0b503e62a73851590cbb00010f089844422310f887444a224384d588d2b0000b685b82d216a0b59c24de8560b638e2e49122e917c8b26db22a913c93446222b32215a8ae7275937ca20ad71262261a16ded115381d62ab0857bb841b2ec7163831bd3c09e350ca86ccc210a33884793e89554d03381be4000,
0x510a82b2a8386d502d2b00001705b454c2a51520eec7d03e00179c34a806958001a7233816d0cbcf322d22a515300c6e1953eb4ac0002da13e9548a92e1853e34ac0002da2a909f49ea54d70ba9eda560003b50b68f327c53f99ddcfa055370b313d9360001f419786684f62d5181071c2da2a838554f2cbc65db4ac000332,
0x47184f43bb9808f8a8de71131c9a560000e313d07de54e33385ac89ae21633b26c00038c2a7a37c71c4f644b34a9c40c6564d800110e54f27b237da54e1f631b2ec000e2627a16a11083323bb9539c3cc6265d80006644f444216a1c4c7c570eb161978cbb000221871811619aa215ae039170e31459360001f419789ec2da,
0x465ae29664b4ac0000b72a98b68b5a5ae196b8a197ad2b0001978cb83e81f31998a9c2da2a8198c7c2e2764eb2ec00044422510f887843a5cf9f008908ce7133261976d2b00019987e08e027a16a0664bcc2a73895922cbc65d80009e83e632e2218aa25a81993891918c9b00013d85b438e2a8237c666e2364032ec0005a8,
0x58d2b106c4ab6159c6ec363ab05bd049724891748b244f235111493446222b27813c6a193308428ce211e4fa2639340d655ee2c2160cdeb61109ad626c291eea6f55649c108999401d6a5f5cb896d616e114abb84924091f5b7282941ea0e0000e3ca9e7790b61124cc483e333b8a99a0d2b000180850038c66899707cc553,
0x550a0d26f498d1aa498e4c7b381aa2a6e2bd24792aa2e717437ad844c291eea6f55649c108999401d6a5f5cba55dc2492048fadb9414a0f507000071e54f40d20b104084d71609898d2b106c493c09a2a0e33884793e8bdc5842c19852c221ee896d6169bd5592704226650075a97d72e0001c78cc838e44905b9b05c56262,
0x51be667717b8a88bee2d231322054a2a271638adbd6c226148f744d625b126a6f53c09e1507283d436ab24e0844cca00eb52fae5d2ae98e670384924091f5b7282960cb0b589b84400038f2a79de42d844971734ed50a0c31c7988cc48a0e507a63931e5be039384924091f5b728292f831b0000e3ca9e33605ba0fdc5ad3b,
0x4a9e33805b8cd91d28df41605b0cc4dcc718ab059420001f40f987e08e01f00f887c882c0b61989b9816a7182b05bfea546f41b1c92e49122e917c8b244f22292688c44564f0278d43266108527d13109a067035954bead5583ab5d618ada58a38447b2acc209a70172eb96204a56137e9c1089ae557289bd0000e3ca9e83e,
0x572ab944dea97c00038f2a791206700b719b20b1c66bec65a11808b4a1b5592704226650075a97d72e0001c7997089060a35f1999058dcd71931a48d244356691908786ec363b8c08ba459507286543698e4d026895aeb0c61ab0d986ee2f6b2b8447b2acc209b8b5380b975cb10252b09bf4e0844d72ab944dea97c00038f,
0x558e46c0d606b8dc048637a1b98dba71071891748be45971928654369a04d133815aab0756bac315b4b14572aca97bead85880990ce211e4fa30d586cc37717ab395ec22d709894d616246583099c4d4a6e2bd24792aae12490247d6dca0a1738ba17d2b156f6b7c9acae111ecab30826e2d4e02e5d72c4094ac26fd382113,
0x5c2492048fadb941497c18db0d586cc3763f286c8b20001c7953cccc16d331373105ae366612e0070ce2d30f0d78c005fa2fca83d2b0d51507000071e54f416a07d07e0b771a86c17d86e62752b5c4b6b0c585b8447b2acc5ca2e5572c9bd5592704226650075a97d72e4094ac26fc00038f2a785b505a66430538d1794acd,
0x4ccce2771c2f2959aac723606b035c44f3701bd0dcc6de36eab695aead558a2c3160e45d7088f655983dd71b1165728b955cb2e5d37aa194e0844d3409a267010252b09bf61ab0d986ec7e50d800071e54f33305b4cc4dcc71bab35776bb8563b2e03601ae3749b995aee0a703904dc684614e028653409a267037c8b7c072,
0x5be4253585afa5610b066ccab5dc709e052f99c423c9f4670286c00038f2a79999b9882c71db0a5c1c3dd717096d37aab24e0844cca00eb5cbb8e44b2b0b6ccab5dc709e052f99c423c9f450db38000038f2a79998cc444971d38dc8be6e76702b5dc700001c7953cccc16d71cb221b2e4eb586278143667108f27d000038f,
0x4bfa3471a30d90696beb0e01bc88dcacd22eb7ac8c843c1ecb8ccdd86c75663089852e301eeae5172ab964dea83d432ab24e0844cca0b974aba6393409a26a8a8381de0eb204a56137ea6e2bd24792aae12490247d6dca0a1738ba186ac3661bb1f89d0e3956d2c508b2ad8588099159caf6116b84dc7445f123099d626259,
0x40003e81f30fc07c03e21f7195dc7c6e90d5aeec8baac7566a9a14329554d030d586cc3763f2b395ec22d709b8e88be246133ac4c4b2df2129ac2d7d2b0858336655aee384f0297cce211e4fa3381c7846171d9165344a1b0000e3ca9e6666e61968cace3d534af1578600032f1970ccc6583320fbdc78ac5440a1fd57ed60,
0x52b6a0f71a904d38040b4df90b0d6c2a970989184ceb1312cb7c84a6be95842c1968016465a93a972e25b585b6655aee384f0297cce211e4fa338138211365a26888b4e3f50d800071e54f3331990cb03ec4169989c80ac75df2ee1c7ae3e71e1185c7645950ca681344c3561b30dd8fca1b0000e3ca9e6666e638fd970bbc,
0x5c709e052f99c423c9f46702b1d9689a222d38fd340c3761aa86586cc7e50d800071e54f3331990cb03ec416b90887ea570000fad1bedcb330b90558a88043fa20957ee0231f0d1c68c33c1d38cfc696a575f5ab352ae98e077a5541d64094ac17412f8328274116158e9a061bb0d5432c3663f3819c164264df354541c98f,
0x57bee32709b8b87b2acc1eeae5172ab965cba6f53821134d137c88129584dfb8e448c25312cac2c4ceb135f4ac2160cd9956bb8e13c0a5f33884793e8ce050db8fc00038f2a79999058e43704b8142faa907209109c80e0b21332d5c0c25b2752e5d37ca0f4e0844d2aa95b4c7263daa2a0e6f938e5610b0612cac2db32ad7,
0x42fe9556700000a9e8e00b637351be3ed723ab1d788bbd5db80007d03e61f80f807c43e432cb919946cb92212edc90e43b72232d14329554d0268986ac3661bb1f943645a71f800071e54f3331991c8aa68721255534445822d38fdc0ce436f90965616d9956bb8e13c067108f27d1436ce052f800071e54f3331990cb0e44,
0x4ccce4a23b07308f07011fcaa41582df80be9b95c12b085832b7d63aac77243914d0ad9d099a621c8ee06721b7c84b2b0b6cca780ce211e4fa33814bee3f71cab5dc709a061bb0d5432c3663f286c00038f2a799996aee491fc873dbf0701372af28360adf58e800071e4f4470071db00dcd41699947dee485609b94d9a1ae,
0x484cacc1ec86b1c92ac7724391dc8a6b6154b84dc0c25b721b8fd7d268513389644a6b0812338e5b3ab40589ac2d60cd992742b5dc70c3761b30d58fc1330b22e5172ab965cba6f537c9c04f0283d432a1b52fa70422667108f27d12ae95b4c4263931e9a0670354541cdf2077a5541d64094ac26fcba097c194000071e54f,
0x48706c015ab84c48c267589894d7d2b085832d302e69f4705909937cd51507263d2b6a0f71a902d9a26c7222ab5d5649c108999401d6b9723091893c025b2752c3137ee2f7030965616ce06f9297dc940001c7953c7d682d0e3ad59c96ac544021fd104abf70118f86c23471a30e9c6c834b5f5922dc6a48e70590b082640b,
0x5c949e0670000071e54f0e3393511eac122e9b98356e4b363b8195ae2595862c2d9c0df2231278088ae4a52f800071e54f1f5a0b438ee4c43faafdc0663e1060e9ce64beb56086b035c6e94c703bd2aa4094ac17412f832822f93a15dcb411fc9a144f2b1c0999068d4a29759885548586b6154ad002c84033488a0164a13e,
0x537a9c1089b7c88129584df91893c0445725297c48c25312cac2d9c0ad7586099d626be95842c19c9a0001c7953c7d6e4e7070a2dbd8b2c561381dc164132132b307b2e116cbb1c58e0c6f5ca2e5572cb974dea6f9380a0f4e0844cce211e4fa256d31ed5150737c88129584df96f80e4e12490247d6dca0a4be0c6c8be462,
0x4cf01262279158cc210a4fa11648be49124d278daca24656aac1c4a6259585b3815aeb0c133ac4d5b4b145f4ac2160ce4d614b089564650075a97c8ba3d95660f7572eb96204a56137e9c1089ae557289bd23139293c00001c7953d058448727abd845aace7099b1dc5cac1373223c35845d1ecab307bae4c5ca2e5572cb97,
0x5844c291eeae5172ab964dea83941ea195592704226650075ae5d2ae9884d03381c2492048fadb94144094ac26fc9349e3259b9293c2b06589b5954bead5583ab5d618ada58a3935c9c0001c7953d058e50560b7fd4a86d46f42b448dcb006f58909c66e13507283d4329574c42681be4e12490247d6dca0a22719641fc46f,
0x5c4c3f035f05c02d43e57291b9835cac1563b239946ccf66ab3514a86c770313a88c2e507272b5c4b2ad56b2ac31616b0772692448be44f22292688c445672537c99c09a04f027893c6a1952f998421467809327d000038f2a7b944e281ea563b7fdc5a4b00de06b834e1996f5b8b0de66e636e9c5c4d624d717393c7b2acc,
0x45b805c72bab29c30a0b728b951906915503244857c94e4a5a5314140001c793d4a9455272b2db1594dad1758b95416e5172a320d22aa064890af929c94b4a6282800038f27a8b59978e55175b85c5ce94c0000b689ea27d2a6b9516c6a6e2c815e809a0410001f18fa27dd16bb94d9aa4455d730dd4be67809327d000038f,
0x5ba81c72239f69cb2e1202f8100b4257a72ba9bd552e561733955ca61b60c99bb4dacad8568ac4160017e1320908d96e1370328294be65907f19c423c9f4123094c4b6267589afa5610b060e01bcd5b4b144a6095d506b0b0000e3d05a16d1f69f49b94dd66ea1f0038e4f52233961c24a6d53600005b47d23e00b58a94548,
0x5cba5a85370195cb6aa91850c09caca832a680952f4e54641a45540c91215f253929694c505000071e7d23e013d4f8c7db2a539700b059972baaf9cb459e0000b68fa47c03e31d98eda7db2a532fd96654816b396dc2405f02d0198b4259c2d400005b47d23e31db4fb6cbf6598b580bae5a56c1bb56201b613000002da3ed,
0x5c364f4730102dbfedf437ab97437eb974df83a81d6e5153ba9e035c6e60000e3d1c016d33205a87c03ed6e01f00fb67c672fb975cb2e580e037d0de640b56d359d628b0b5cba6fc1d40eb728a9dd4f0ad62309b9c35c6e60000e3d05a8e00b685a87dadca6eb3750f801c772f39556c42e672e0000fa47c027a8e3cf8c7db,
0x598eac56aa283941e0001c79f1c6645a83caa13509082b4100ce066c0b61961699cc2d545628ce525e92c19d3851bfc17e36589ad59c22b5892bd55e8dce203b2d5598c22614902dbe8b945caae5937ea0e50783a95649c108999401d6a5f5cbb9454eea782752b583604613738f6c35c6e64de800071e82d47005b47dadca,
0x4ed47793b6a07d0403377322dc4bc8ce804339898d2a0e53bb1994369e021326f8456af41312c3800038f4700f88cc06623339f1c6645a83ca8714c164494242080670336731835958a63f4402afcc103521b60d4dcc2a0e0000e3cf8e3322d41e5509a848415a08067033605b0cb1cc4acb1b78e94c1063e5b9aafcc74b72,
0x4d962681352b3881654d5892bd55e8acc012ab097d256a203b20d224da9541a63131497a4a7253129691516e0af9cc0ada3798701728b955cb2e5d37ea06507a7042261a75e11ba47b61ae37326f488aa5f637b1c18e2d9733884793e89e00000e3d05a8e00b68fb4cc06670e31f1dccaabf3039800c3a0b0054030400082d,
0x471e8e00e3072dcced0b6c13605584b0f56c1bb436ce5f732b65d8e2c70637b979414e51222a97c89c65907f11a8ce211e237ab35946bbe5e12b1dca44ea56b1ba48c2459373b8f834e1b037331994369e053ba8654f067809327d000038f416a3802da16a1f00fa8f80e665c4979150c08e5c2b98dcc826b115b8342fce13,
0x5ca2a7822c9184dcee5237493a95ace3e0d386c0dccc6650da7814eea190000e3d05a8e00b685a87c03ea734a1f1c24abe63d3968b3ca6f5548bec6143022a6b95804a2e6641a449caaa834bd253929894b48a8af940ca0a0000e3cfa47c13e31f44fb62d627ab9a1a16d826c0a829ca2c6f63831c5b2e67108f27d13c0000,
0x54360ea33884793e8ab24e0844cca00eb52fae5dca2a7753c13a95ac1b03731184dce0001c7a0b51c016d0b50fadcd440b6ffb7d1cd0e530db064c2fc6ed36b1b2d5b0ad15672c3d5feaf5561399cdea1bf732ac1d5aa6dd0d039988de46a227111559abc20d72ef9946ac75cba6fd4be0ea07599641fc67108f19e024c9f4,
0x4dcc461373b9ac00038f416a3802da3ea46f39b9584e670000e3d1c01c40e339b5cd2e6a735800071e82d47005b42d4e6c5612c3dccead85839bb55aa46a36eb0d436619933884793e8c6650da78000038f47005b47c2e6b365ab3888aaf56ccb739bfab0b1edb2d597ed67566102dbe83d954186b1728b955cb26f537e9e0,
0x42fcac70bc91148786c6363b9b94bea7822c9184dcee3e735869c3606e6633286d3c0a7750cb9b000038f416a3802da3ea737ab1c2fe1bc1149bcdc2622f116ab684ce25712989195ecb14589ac2d60ce6d541b7d0816bec6e72bd4d92ace4dfa8641d4ab24e0844cca00eb52fae5dca2a7753c31994369e02752b5834e1b0,
0x5728b955cb26f537e0ea5592704226650075ae5dca2a7753c37389d4ad61232c184a6b0b133ac4c45aa5f117abd9cdaaf5567000071e82d47005ac7d68de3bb39c559caf53633739bfacb565f902dbe8a830d639bdcd84610d81b9cdcc9bf0752ac938211332803ad4beb97728a9dd4f04ea56b000071e82d47005b5ce0a68,
0x42d63eb46f1991ce66ec56c11a9620acd1301109cba22912589a9c12e1312b86b1506a1b33884793e8a785db2edd770bbb6ca39c1b9c4ea56b0919610b06129ac2c4ceb13116a97c45eaf6736abd559c6c80beb9c400038f416a3802d63eb46f19909eae725f611843c26e50ef06b080e3d95660f6c4b240b709b7d044e94c,
0x56eee1e507a97dca20001c7b898eee4f43e296a1ceaa8370f06b12c495d37291108c2e7336405f5ce2a5f728ab5800038f416a3802d63eb46f39d07b6acc704901c4ae1de0d58784360cb5205b7d1ce4b945caae5972e9bd4df83a81d69c1089b9454eea7873837389d4ad6585ac2160ce6d57aab382fae710000e3d05a8e0,
0x55b4b143822b8164227b34504e03226d3568ac00484c882229344cb20fe4fa2aacd8eacf73a31994369e052f800071e82d47005ac7d666573cab0dbdce77640a81990ea070000e3ceee78327a09e1cf053764280600260003bb93d0f4227b73baaf4a66532553805c0240003bb93d000827973b2b2c70e33d493a48d6f2b78,
0x4ca00eb52fae5dca2a7753c31994369e02752b59b28e700000e3d05a8e00b58fadcf4ac91670b216a454e2a294c9cec01273c06f8de446e532ab14c2c92319ca4bd25837919d39d4812acc61130a4816df41ecaa0c3586e523f1185728b955cb26f537ea0750703a95649c108999401d6b97728a9dd4f0ad65482eedb28e70,
0x4cb83f00b605ac7d46645ab8f88cb48df73db9a1cbae532369bc837c54d7048094358c834892a0d2f494e4a5a45457cdf4205afb089844123432d159ae793761b515b0ad11142c4160022d13209095b425b5843221628b0b58311155564d15481b18d8eacf73a2eed770bb75db26fd40c0ea32c83f8ce211e4fa2ac9382113,
0x5cfcac765a3169432a1b21e30d488aa5f0000e3c7cc65c1f805b07d48df6e58f887c866473e91a99106ec2782b6162026072e892c4d425970988bc45a26712b894c48caf6589ac2d60ce6d6e72bd559ca1b52f99c423c9f42752b595060001c7a0b51c016b27aa379cf8ac765a316888a6c750ca86d4be1a60d4000071e3e6,
0x5cf40001c7a0b51c016b27aba04b3c30255f2b28af487e5b12d84082a0b728800071e7792a61f48fa22d77400bed998aca2bd2d896c204173f282dca2e54641a45540c91215f253929694c505000071e4f53e91f44f82e7f43e384957cc7a2ca96794deaa917d8c09cac2e672aa82929694c541800071e4f53e91f44f822d6,
0x4fcc2d602e1529d06e12020017caf45a10000b68fa22dc3ed8b580bae82709017c0b45a12ce395d4deaa918139585cce5574039fc36c6eb0bf06b95b0ac7372ac4179446113239f586a17964405e088aaab2689b18d8eacf73e3951906912541a53929894b48a8af940ca0a50ca97cce211e4fa29dd4f0c6650da781b28e70,
0x525e92c4958d7c674d3170a37f880e3d90d82b3035a3db5ca2e5572c9bd4f1a82941ca0f50d99641fc67108f27d09d4ad66ca39c1852c22205b7d1d02e5153ba9e01d49bf5592704226650075a97d72e0001c7a0b51c016b1f69f44fa4e845650c486045b42cf2d7957c58101fb8494daa0a505b94400038f3e89f48ef22dc,
0x5cf646137286b89d0e840bf05e14bea7753c2b598cca1b4f039c1cf4e815df000071e82d47005ac7dab55742b8480c087c2d2aaf8b3c2e517f0b99d06e8272986d83266eb3698758380ad85689c1cde4b105802b8d5b42641212c9962848464439b48dc61b289acb54cac0605eab98934ac52ee8d8c672dda24bb2fd2fc962,
0x511e88143ea214eec05d16b0445d1452c298ba200000030028025d1252f299000000a0094f6ba2088ac88363934559c22d57aabd1436a5f0000e3c2d61c5743b364504268124b7d9c0c22957b2ca5626b06736abd559c17f3633a154bee810000e3d05a8e00b58fb5d0ccd914109a0492df67032ca5626b066c439b55eaace,
0x4a5eaa266d2521acce8c000000c00a7767470b8caf0ac92bbad5007ad66744ba3000000300293b84f6e8d2a2273535a00000293ddd189cd08a385422e9d40000e38cbc3e83020b687223932d50cd0fa6e8b0223a08af4a9909003b820aac655903b02d811a08124d4cba3fe3251af4ce265e32f9964d16a590000e39122889,
0x53aa9d65358ba05d20001f31970d7889944293d0eec5510880fb0cc476b3c58e45d22b54561ab2406655b16a1590aae5581930c5d5949b34fd26c9362b6a5b4ada16ce05d6b325e5d1ecda551000000677627b0b6dd20b52561ab2402801315e8af0a5852d642321dd1ce8c744b598000003002ba3d592b5c5adab0dd1a012,
0x5722b900001810fc682b3b5980871ae941f299d99b811a2d10c193e20006e59970d7888f2a88fb02263877499b955ae46355819b43603de6e42acd5800ea35a83b82c2b9f5cf24f4d8e9423632b393aaa6b00005adc4a44b4539810cce5510880fbc726e9270a24a46743a219f2a5876e64f5601a8828c0ea0a705141d8b9b,
0x527a441535800071cdcb32e1af111e89944293d0aa21101f61f8d0563923b58e4022ce9770a24a46743a219f2a5876e64f74aba51564a594eaa9ac5d02e90000e387cc65c35e22149e85511f61988fc682b1c91dac7201160898e18c04e9656303a41d00001c70e487203861ca0e315f6e9556610608103ba49b24d1262b92,
0x42000ec5cda7554d62e817480007cc65c35e224510a4f43bb15442203ec3310e48f0639174cab181e814a07883a81ce6573511945d2ee912aeb7cc5aa93d6b325e5d1ecda4fe11054d602f43daa8800038e6e59970d7888f44ca21515e0033bb15442203ec3f1a0ac724279278ba60296ac6350ae4d276ba5207ba59d26ac0,
0x5b9665c35e223d1328852a884407d87e31c91e28720d703050459d3864206eb1b57d434f1d50d4152c3b71daaf757bcb6f53596345ea5d3195a7c400044b3bb11107d46602a88fb0cc482b4128e48ee05523c18e41ae2e9b5593a552720001c7181072439008b0e18718afb74d385125233a1d10cf952c3b7327ab00cba0ea,
0x4d44d0974e0ee87663b074dba64ab853a16b0b11592e9817795b0a6603700d805d27abde52cb59887eaa217711054d65c003a38496de9b54da3a4063c9f10000e39b9665c225a24511e899442a2bc0067762220fa89ec5510880fb10568251c909e5d3aacc2081060d429365c92e44298e9a327ba4d580a591d80ecc00038e,
0x56582a459d8abd68a23a57c296445abd3366b5992f2e8f66d089d5e817c36310fcd8eace57aaa89d200000b587148966670019dd89ec55174f990c1bec6d5f50d3c75635054b0edc76abdd5ef2dbd4d658d17a975865c9f1000112ceec4441f51980aa23ec33120ad0463923b71548f063906b8ba7958c0f40a52219106657,
0x4294886441995cd44d0974e0ee87663b074f3a64ab853a29a0b585882c1564ad5061856e298b38407001c00c004d586e9d749086042a1802e0160d58e07402391042fce8a70929ad3f89f14daa6d16de31e1858bb9d0ea5839aabbd6867395782d1927a1780bca5083086ce5682be57bc24257f091560426458709ed63e28f,
0x596493770a32d5d42ea00f42b1c300443115a589c46e1b74fba41d0ea5352c1c515ccb2d49e9b1c2f01794a10610d9cad057caf7d4b222d57a2f4cd9ad660be1b1959caf500005ac38a44b333800ceec4f67512fb0772ba51d98000d7c82a22419907dc60375081c9c245be4be248123eb6e18d80005b47e52a7ba815140f4,
0x852cd42ac64c024ed274ba55cfae6c81e0001c7226471860375338497fcc065628dcd25eb865c10dc1c52e144fda7fd3582cb18ea7400003e632e13d09ee38c3f48cc8a9c5531690b50c04ea555f15fd0fa0402bd8000fa2cbc2a50b55d48abe2d221f00be0003edb318a9005c169ba8d3ba427]

def c_S3 : List Nat := c_S3_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg3 : ∀ a, EntriesSat a c_B3 → EntriesSat a c_B4 :=
  autoCheckSeg_sound c_B3 13 c_S3 c_B4 (by decide +kernel)

def c_S4_0 : List Nat := [
0x4b5eeaa061989958a97e497ae1970438b70a38a45d031d17500007cc65c27a1dd8f163341400e30c0483f199154dd52d7148f01045d457a2bda7ec00077627b9f440baea8752ba91d462fe2bd8b9460e3011753765d40da20f4070c36c1930bf250939a9fb66d80016aab615afadb56d23e627a1dd89ee7801c618087daea7,
0x5c1614f55e38485ced51750338131e95b4aca55d24091f5b70ba17ba28f596089d5e817c21f9b1c3006c65672bd436e6eb56c2c3c40c7295762cf17420000b587148966673bb1e645b43342d51de87de33202e15487261161c8153dd56c6d5f517f46a83641aa8000d747762220fa8cc077a4159548c0c39016e1f54fa682c,
0x559caf552c88b55e8ce000005ac38a44b3339dd8f322da19a16a8ef43ef3e88cc80b85522a78e4dd5acc33110d406803384bf24bd25a92c5c30d7c69834119d37d1c28dd94e6a7ed3fea010000f98cb84f427b8e30c0483f1991548a9ceac6f5b1a5a80eaa0e09bc95b4b120d811c04da6e533dab015ae12934e918d560a6e,
0x4ef46021f78cc8a9e7e416b8e45d62cc7440a1fcc74c6d55f97f4c483541a98e3c6c83550001dd8ef482b41fa1346647d53e99f90b4433841616bdd60a9f1ee0f78cdaeae0d82e617320000b5b89489660433398087de7d31c8845822682d7579b955ae46355800002d6e25225999d6ae8877573aacca2e8b077ba1d4a6a58,
0x48964f43bb0e307de3323e98e48720116416a2191c01137592afcc5a8815feb1a4728d3b6a0357d50aeb075787d0e3aae95980a5c9446a65601a88c941560a703b051eb2c52c88b55e81803632b395ea1b7375ab6161e1ea38a2b9965a959670382daa2206394abb167898f4ad80002d61c5225999ceec7993c58cd0b54789,
0x5d6446275706c15eaac075988b55e82645873a1c00016b0e2912ccce4f43bb0e307de3323e98e48720116416bad1d3411a32519c54b20001c7223d10a38c1c90e4022c111759ab3076ab8f3278f3158ce9a332b46dbc03dc1ef0f5422066d3362f757be26458708e95f0ab252c88b55e8ea6147acb1d0e25b12e00002d61c5,
0x527a6c74a108b55e823a57c27393a09fb4ffa8059b69ac165ba9851eb2c7438600d8cace57a86dcdd6ad858787a8e28ae65968818e52aec59e00002d61c5225999c9e877627b9de8f4238c1f79f45d6cabf2f122057fa0886348cf1a76d406afaa15c16d514c7a56c0007763cc8cd0b5482b41aa13466454f16b96b9d6a6e4,
0x5c343aa1adab2cb826421ca24adbc497d49424896f2b785bb837011232517f0b95d5232c1900c9c6022ea0000f98cb84f43bb1de0f3278b16d0cd0b547891401dc071860241fa094fa055375baa281e814a078839ccae6a2328bad1d60eb5758bab5c165857093545d40ce04c7a5f12b6959490247d6dc2ed7563aa5d50da2,
0x5256de65b0a4a124ab795bc2ddc112d717563add2aaeb610a87a958eea77533a1d4b06d3568abfcdd6ad85879bdd5b6b1738a2b9965a735577ad0d27a6c70bc05e52841843672b415f228f5962f4cd9a17c3632b395ea9cd4e727413f69fd4ffa8059b69ac16580002d61c5225999c9e877627b9de8f007703d08e31d705d3,
0x40007763bc1e645b478e3e81fc8fd27c02a9baecb40b7002f3849d72ea47518c945fc2e51838c9c6022ea6ec86b836c1935638600774acc1dc3aa02f01790be273539c9fb0000fa16aab615af8f987c06041f81dd89ee7802fe17f8c00d702a71808c0cb563e8bae957c57f43f01040007d102e32f0a982d775cab2c696394,
0x526c932498a4c1724b915c804b01d4eb829a3384030ac32b6952935853d66da7f53f69ce4e6a6b85ba2cd1658b18586ea20be33694b06d3568abfcdd6ad8587a4f4d8e1780bc8610d9cad057c89c562ca59116abd17a66cd3632b395ead664bcba3c00016b0e2912ccce0033bb3af1c345ac2e50c945fc2e51860c9c6022ea,
0x5c28ea00f432d558eea10c0110c456962711b86d4e2a6b529a96127a1780bca5097bea59116a5302f80005d78e391bedcb5aaada47c044b1f813d8eec7d175f2b0c02801373b14b1908ebc4bcba3dacc0000b58714896667001baf5bccb616b8baec7883d11f810955983ba0c02b1c2fceba757105cd0093953026552fe937,
0x4300ac70bf3af93deebd38a2b9965ae8757a05e127a6c70be0610d9cad057ca9617a66cd0bc9b1959caf500005ac38a44b3339dd8718ec16992b2cc8460d1cb24ad2fa929494249d244b795bc2ddc1b80b40448000eec84341296a8fc633376002354f408970a2a712aa0001f319709e87d01c618085b6ebf4ee909d964937,
0x5290e8752c1c515ccb2d49e9b1c2f01790c21b395a0af952c88b55e8bd33669b1959caf54f727bdd7a0000b587148966673bb3b08186626562a5f925e92c5c30e2dc48ec06ba9b98dc84622e03ab80e81b070937213e29b54da2dbc63ce1b75fba994a6942147acb045a94c4aa8710deeadb58b87a842a735577ad0d4c2a67,
0x527a1780bc8610d9cad057caf7851eb2c5e99b352c43b81dcb2d5d421803632f7c456a592219b1dc36a71116abd14d69ef75ea94d4b0ace57a80002d61c5225999cfa254f761aaf551cce31e7908c810acc212b2884b41b0373ab5dd5c463558097477493953024dd2689314982e49722b900753b04300ac70bf3af82f8cda,
0x53deebd5298610d9cad057ca9617a66cd0bc9b1959caf538a2b9965a0000b587148966673e88e30aa65ab762ab182340e908a845ccec64f336000071c88f442b5c07187796bd1f4d10c3881ca044dd88eae0d62af06c2889565afac70c08e563a6e136cb7d5be2dec11449514587a1c2aea06ab33812b0e8738a9c515ccb2d,
0x5b54883328ab01d88dac52e3ab835c59e55f21f1c244211eaafe87cc4271eeab1536c33f54232c13ba9dc4de26ed70eb831b00cec4c8b0e1d8192c772cb552c8c09506aa9537bb08b7631c0f42b1c3cc55e0182b0d22c91215f27b922a2d74bd3851d86942711ba1d2c4ea122188ad7be17849e9b1c300e1b53888b55e8a6b,
0x53e49d84dc26d96fab7c5bd82b5bc226458708e95f0ec23258ee0772cb552ca539506ac70f31578060ac348b244857c9ee48a8b5d2f4e14761a509c46e874b13a8488622b5ef9c515ccb2d0bc24f4d8e18070da9c445aaf4535a7bdd7aa530c21b395a0af952c2f4cd9a1793632b395ea0000b587148966673e88e30b54ec6,
0x4d8e6c65672bd57bea59116abd13deebd00005ac38a44b3339f45d90c056d6ab1536c33f762aa113789bb5c3ae0c6c033b763385127a942711ba1d2c4ea12219b1c45618070da9c445aaf4535a7bdd7aa5352c1b1959caf55efbb0c00016b0e2912ccce7d11c63b1dd88ac05592971576eae0d70d8c7cc3d556598047ba384,
0x47cc65c2a70e30c044f42d5bb28186626562a48d2fc92f4962e1871633a6a3b5d4dcc6e42313ab8360dc870da99d4c21ea0c0294d4b07145732cb445aaf44f7baf5d8495575fbb21d4c28f5963a1d2846c649e9b1d59caf500005ac38a44b3338e309e83ef764a77484ecb249bbb1d96aea10c0110c456e1b538a9ad4a6a58,
0x4674d4776535d4dcc6e42310971d5c1ac2a28b215922da5a9159ca64e760198049586e776f7080830eac7764bafd90ea5352c1ca55d8b3c49e85e02f29420c21b395a0af95ef2f7d4b222d57a2f4cd9a9ee4f7baf5d849550bf1b18882ec8363ab395eaea6147acb1d0e0000b587148966671c613d1d96e1419d2498676000,
0x4000e255aa98109ec38d3032ec56ac16c1f7bb343ccac72af0600060e1b561a449ad0a8d4bd245922a2d715f05e02f200032f0fa16aab691f30f8110a3f014013d8a9c3ec27abb31112ac054b1a78cda3ec2098f787dc6262d3b2d54ca0c34f88c244b6461562b1a5c2a60419f248c672cdf4bf258925e92c5c32df8716367,
0x56a45452b394c9cec0330092b0dceedee0d6080830eac77669b9d5aeeae231aac04ba3b653024c5d96c8776605f92aaec876127bd3dcebd5e9a94d4b07145732cb4e52aec59e24f4d8e1780bc9b34d8cace57a8610d9cad057ca96445aaf400005ac38a44b333bb3884aca256609687741b00c02e41722b92498a4dd2720ea,
0x54a6a580000e391be3e632e221471860227a15405b454e27b3b45794acd56390fc2f8a8270dbb3c92a1e821d90f127a1780bca5098fca6b5388000cbc3e86e5ad55bbeb690b819587c08853331f44fc8ed05ddab1d59a18022190ec87893d0bc05e5284c7e00019787d0dcb5aa85c0cac3e03330fb0cc482a767ab245902da,
0x5d9c447367ab415f26cd4a11b1887843b363a94d59caf57530a3d658e8700005ac38a44b1c613d9da8ecc5343b44886c84750386dd7ced0538a9ad4b043b21e24f52846cd116b1f94a60005d78e391bedcb5aab77d6d26561f0112cccc38c30113d8fa2ed35e529a400065e32c1968cb817032b19987deed24b13851c36e23,
0x4718ed5061989958ade24bf24bd258b861c59589a8ed7516c1c3d5925c00ef0b696a40742ad159ca64e1273b00cc05a0124f8a6d5368b6f18f1c35586e1b246b9ddbdcebf6fa321c92ede16422b354cea61101061c2f8bbb767ab1c88217e4aabb4d4b071538a2b9965a7295762cf127a1780bc8610d9ca59116abd18fced2,
0x54e2a6b529a96445ab905c8ae4926293749c83a8000baf1c7237db96b555b48f808963f01c693d8fa2ed6563ba9c2f854a15f2a093de2cd15fbb51d4ce8752c1b4d5a2aff375ab6161e6f756dac5ce28ae6596a4f42f01790c21b3851eb2c63f3b49d9c447367ab415f26cd4a11b1887843b363a94d59caf500005ac38a44b,
0x565a43b21e24f4d8e1780bca508d9a6c65672bd488e6cf0c21b395a0af900005ac38a44b76c32c93aa9d2212ab3076c3ba53085f1d9eac722085f9daca5849e85e02f2a59116b1f9da46cd4a110f0876a535c82e4572493149ba4e41d40005d78e391bedcb5aaada4cac3e0225999871a4f676b909d3baacc1db32c8770ebe,
0x4fa260b2a7bb69d40dec768889d29822411288c55f022b70da9c54d6a5352c2b395eaaf4000071471c3e632e112910a38c30113d8fa277676c9b99948eba1dc29a02fcac70be32bc846a824f7a739daead755824e54c099549ba4c5724b915c803a9daaed263f3b394b222d57a3a1d4a6a58369ab455fe6eb56c2c3ce28ae6,
0x4c16d703bb93d47da4472d5bb6cdca46356bb14956c1ac4448d847aabeb5658f7470c08e563a7613709b65beadf16f608a24a8a2ca1e1e870aba81aacce04ac2cb1d0ebe957babd0e2a7145732cb527a1780bc8610d9cad057cbb617a66cd52ca5883006c61dc0ee5c36a712229b1d4d6a5352c2b395ea0000b58714cce4f6,
0x47184f63e8bb71b56dac52e118c976a5b3729cc48aead75771b71614b3f56a896435c2a7106ac14b3c5d0125868157ca6c43e38497f432a5548c09d04dad2108f5580a4271eeab1536c33f54227753b89bc4ddae1d70636019dba1d4e23b03259114d8eace57aaa0cad42dc4bd06d8dd6ad858780002d61c53339808fa2332,
0x56f8b7b056b855db6e131451578060ac34893b3150697a4a7245922a2d715f3b45db4c8476c8ee0c963b965a933c300443115a589c36e23538a9ad65822411288c55f0be957babd14a6a5838a24f52841843673b608d46ec56c2c3c8906cf5682be57a66cd363296488a6c75672bd5d4c49938aab9965ae8700005ac38a667,
0x40e825b0d83849b90a034f8a6d5368b6f18f0ab04e028d768ab1dc26eca75f85f044e94c58b2cb168422411288c55f0be957ba96159caf50bc05e52849550bf08a55e80000e28e396aa3e61f0112910a3f01c618089ec7d03bb3b75d88ac0559297157646337286b86c63e61eaab2d5ae6011ee8e115729f24ec26e136cb7d,
0x527a1780bca5083086ce5682be5db0bd33669b194b2445363ab395eaea624c9c555ccb2d74380002d61c53338e309ecee05658e5867a92b494248d6f2b785bb82240007772d51f8c666edf2ad39d805aac373b877830ec840002dfceee4f413f09f16903eb76f030cc4cac54bf24bd258b861c5b5d5c286e67602b5cb80b0a,
0x4ace88973b00cd6a4a9656194c8d3c3b773bb2188263de1dd080830ee1365aab1ca2028d0f5125cc4c962061ab1467c97e497a4b170cb821c58ce9c28edf2e02fc80e8e12175b7214069f14daa6d16de31e174bb45d94ebf643bb31908edd11491042fc4cd4aabb7165822411288c55f0be957babd14a6a5838a1ca55d8b3c,
0x4cda0003021808fa688630521d0bfc600303044ddc6a8a078a21510888332b9945dc266d1dd8ec87623de1e08ee800038e442a24511e8af44c8e30f047a1415a154fa67e43fda0b510c60b77103fdd6665955e2b0000038e442a24511e8991c61e08fa67e4443044822cee156bac28dca2570d6151459046356499b45b4ac0,
0x4d9a1793632b395ea7295762cf000016b0e2999c7187d17733a69bca64f550bb85578d0952cba9800038e442a24511e8991c61e08fa67e44431829ae06081c30459dcaa8a073a215108657328bb85dc63b51d90ec5a12a59753000071c885448a23d15e8991c61dd8f047a13e99f90ff688630521d1ae2ee45660f307b8665,
0x5d52da21120894462af84a13b6089c6d42351bb08906cf52c911539c9d04fda7fd402cdb29c8b14a7a2c6113abd099653400c2b0d35c9134d60b2d35e2c30c0062c36e1ea1032b1c2f817875395293de2cd7531264e2ae875410af857eee049e9b1ce28ae65969bdd5b6b17375ab6161e6d3568abfc3086ce5682be54b0bd3,
0x5d4ce8752c1b4d5a2aff375ab6161e6f756dac5ce28735577ad0d27a6c70bc05e52841843672b415f249938aab9965abd33669b1959caf500005ac38a6671c63b9d5140f40a5195cd44ee552d8ee0c963b0772377da12ee22319b955aeb0a12d86c1d60eb5705b7b0b0ae126a8ba819c098f4be256d2b292048fadb85daeac,
0x5dd23ba5660600846ac719305f884aaca4d9a9c53a49b15b4ada16ce05d0bc05e40003e85aa8f987c03f030217f0bfc6006b83648a9c6021f50b6ddd0acb1ca0d2d256de65b0a4a124ab795bc2ddc112d717563add2aaee610a87a958eea70be15b4a949ac15f336d504a014ffa7f53f69ef4e8273939a2dd1668b2c57eee0,
0x444e224112afa55eea5352c2b3927aa590002ebdc4a38e21d372d6aa3e022522147e05fc2ff1801ac0d706b236484fc54e19a1809b12d6b1ca13d8eeceea01bab0cad8ce155eaa399c63cf1f790bc84640856610953f89d51dd386d4a6a5852cb3680008df44297f0bfc6006b035c1ac8d9213f1809b12d6b27b1dd85b482b,
0x5056eec12bac29c26ad71159b947741ac5660c0445242556526cddd0a714e926c16d2b685b38174448225118abe17d2af757a296127a1843672b415f2ed85e99b34d8ca592229b1d59caf55c82e4572493149ba6552720ea231a981dce0000b58714cce60616dbbadc2a9dd535909c452bec709933c300443115bba5dd017c,
0x57a66cd3630449720b915c924c126293449ba64132a9986501a0025847537c2b6d62e68c09b91fce08ae05901a8429849938aab9965a6bc0b512f8e6caef5a1a5fc8c6a6055919454b2445363ab395ea9390753b9c00016b0e2999c9eceed212ab313aa3ba70da94d4b0a59000237d10a5fc2ff1801ae0d9230113d8c0c2da,
0x55040006b035c1b20d922a736249ee78e304bbb958a0c7440a200c50abf6db298cc2c38131c0e7067a3371010dec70c3a219f2b1d52c17e26696c884a11622f29ad3e29d74eb27553a831070aa7747fe413213afb099e18022188addd8eeb64e0ed9dd4af474388c55f0a5352c1ca55d8b3c49e85e02f21843672b415f2ed8,
0x5358e8c54127bd39c9af4d70b2ddda46334024e54c09954c825fd26e932498a4c1724b915c804b01d4ee752caf4c8ea4451120894462af85f4abdd5e8a58369ab455fe6eb56c2c3cdf0adb58ba4f4d8e1780bc9b34d8cace57a8610d9cad057cbb6000016b0e2999dddede65b0b5c5d763c41e88fc07704254e6a7393f69fd,
0x56d26561f0199910a54e1c618089ec2803e8bbcdd7ed6853880007cc65c2a70e30c042db7793b75db2942000071471cb551f30f808943f04428e30c044f63bb3bc5da0ea04aaada800065e1f4372d6aaddf5b485c0cac3e03332214a9eef05852b5c4b26e50d6bae8452ac770986004563ba5663bb99c217c113b2bc846ac3,
0x56de31e6f72b354cedf4768bb2990e1875ddbb3dd98ac722085f9de6c8477885e02f2c7e76910f0876ef27531449d0eef0268b221db0eef0c21b3888e6cf5682be4d9a71438aab9965aa58529a508d8c93d363ab395ea0000b587147184f677a29a0886ecc70dbb454d6a5821d90f18fca53779250927a0001c7237db96b55,
0x45b6ef6563ba9c2f854a15f2a093de2cd15fbbd1d4ce8752c1b4d5a2aff375ab6161e6f756dac5ce28ae649e85e02f218436731f9da4447367ab415f26cd4a11b1887843b3639449910eef529ab395eaed859680002d61c51c63bd4186626562bb7d2fc92f4962e187165c06a3b5d40e870f386b849dbc48d24ba7c536a9b4,
0x53ba4275f6133c88622b7763bd876ceea52c31f9da46cd4a110f0876a59268b2214a6ace0002ebdc4a38e21d372d6aa6561f01128ccc54e2fe17f8c00d606b83591b2427e19a1809b12d6b1ca37356ae4f677b8ee9598ecf21286b48bc9d24e88000cbc3e86e5ad542e06561f01998c085fc2ff1801ae0d9230137356ae606,
0x539a9af4d70b2ddee6e33722b595644ec35e1a00ca2939650298132097f49ba4d12649314982e49722b900b504b01d4ef577829649ee526268bb49910c7e777bb60308447366a5082f217849e90f087671438a9b38d9e6c6363a9614a6ae656808c559ce875a1acb562eaf957c2bd55e80000b58715df0ecf0d691793a8e15,
0x5a3440b1dc8a3c53829714009e596ab2e59aacc564ab1c115ab09d5c22e6ec3be12aae5152ca76888644626798c019c9f21c22b2c70c9586ab2ded6f8b7d4c7a6e035cce05731c503d0ea05b500002d66671c61808a9e88519aa0a9c4a3ee41e8fb4896ef92218ee996eacc5e13bb958ece121186ac8b8ac34d63a315049ce,
0x499e0000b5999c7186022a7a21466a82a71291307dc83d1f6bbf5ab6267129ad31662b2958e2c4d6160002a78cd489844a21d111838eefc5882b084c48980000710d7c8347171125df6d5b12c8919698b31594ac71616b065612bdc44a224670000038854f19a9130894baf77d2b1911015a0ac22251064081d82ae8d56d84,
0x42f01790bd85f12aa9584c7a6819c0d567288ba4b0a97c176afcc5d42e870924816dc91f5b500002d66671c618096aa4f63bb153d10aeff5f5a2248bed842310a5c4bab31585ab09bb0d880000710cce7d3442a0a86705ae41e8fb0d7860b304112ddfce2644c3605610ac2638b1c1df822a111bbe9df26da0cfbbe12a8955,
0x5c5caaa05e346575ef02606aa1574c0002a79814c14389197bc055ecac2116b7600001c44423890896f0077e088db98efa77f0ee0772cb56c43bec9aaad85681bacd9c1b30c22b1ddfa62b1ca35606c239f565980470c08e5e9933c3004434f926e136e9b65beadf16f60cb0568228d9ac50567b86dc2a6c821f11194b2ef8,
0x5e0436443f82ada74ac5780ab60dd846a3723099820c1f339118958c3ba4faa7913869c25d32e817383e31da2639ca2e124902db923eb6a6c413392aace07802b38d8e44577c35454ce0000b5999c7187762a7a21105660578198044c4abf70997f448ce065882c1958422f113abdc44a2247802b380001c43bb22111bc446,
0x56d49584ada63d340d561748ba1b104ce56725559c018000007116aa4f63bb153c7e08de0b8112905433578388bddf40000e2153d1bc44a19aaebde0ce15781a99d6d4d567288ba45d00000b5999c7183e827b1dd8a9e88432f20ade0a9c8563af1d7801780bc85ec000b551f50f987e065f782342db02ac2638b1c15ec223,
0x5b10d942671b2559c6c70c11115dfe2e9728b5599c09a04aaada85d0ef80bd85f000016b3338e30c04b5527b1dd8a9ef091552d11c26ac211788ac44eaf711288900001c43bb237888c44a415387975ef08563b6c83fa2a6144b70d67cb2b6e62b095ecf066c4b32c6c2acb1c327613709b65beadf16f61780bc85ed29817c,
0x470c609786aa5152c3b71d8a9ac0006023021544d783ec33116b8c14d717862b00c948890772a58cda3b71ef0ee94d6000442954505a6bc1f619890568862d7182de16e244948ce874433e4eaa9ac00065c27a0f98aa28862d7bc29a16d8156131c58e0af6111bc215de73625f1b90d764624faa79085ce15783bc15e08f00,
0x4bfc393787aa5173ca96786a96cc963b07863425e16f0a68d0a5c50027912e893d662b2558e2c2d60cac26ec29654be9d44eb3720b2a2fa4f8800038838c30119709e88851f31544d783ec3311f8d05644b7870f3d11010b5630458cce66f5602970d4e4051e810608120001c60e38fa47c43e01f8d0e888644b0e28728110,
0x4c04b5527b1dd910a82b0e3bc4d58c888442bc45e1ea5c211108480a425204a97da12a5932580007186023bb2214fe67c43cc229d10c60a6b80e18c12f1274d03b0c9eac052ca97cc960001c61dd910ad701c30e4822cf11562afe5814c0f612b05c00033416a8cd8b5c60a1ca0e1de206b555985840006023021fcd14e60a,
0x4dca6e60d82b1c3fa4b23949ca95d8b3d14f95945b4ac96f9aaf5adad6c5470a48492282709899d5ae25b1298919662b29589ac31616b060bc05e42f694866d05f14b2c505e99b353aa9d64fe280db90a9578717000e8e124daadbd3689f118f11042fc4cd535ab3dda2ef27849b214be93d2232531284ef800005accce38c,
0x48907d02261f8cd78f1670a25892baf1449e911928494c78480002d66671c618096aa4f63bb2215e2a898660b731584f137873be1be8c50266ab3c2fc44153597000e8e124daadbd3689f118f3b45de494c784a50927a6c8223297c00016b3338e30c04b5527b1dd910a82b78a2a5173ca967893c41e18d09785bc288c6d75,
0x53869c25d32e817383b470a85edd94ef24a100007186025aa93d89e854e1f3197866882b2a80e39e30d0b6c13605584c7163831bd664ad728b939de2c5c003a3849b96a6b4f8a75136a9b45b78c792e4f005671b1c88aef800005accce7762a722105b482d2241545e2e2277032bd952adcc7802b380001c43bb22111bc82d,
0x55b0ad17032bd969eb29592ac4d616b063761b51cda46a2271b91844c2933899648c440b4e083c5bec9f44f026fd37ab965caae5023c11307f03ade30f176e71341df0ace76537d1de494278225c830417c4ec34c0d926c7222a531e2af0900005accce38c3012d549ec776415bc6558a92f496385184cc1060c307d58c3ba,
0x400077722613d04fc82d13e112888c1c778e386c5d2b6a17400007d04f6442997905654f78db8512c495d78ca5c8d8e44578abc2529894200005accce38c3012d549ec77678d0214bb8e1255f29b0b3c2e517f0b99d06e826032b146c692f4960d7dc28dfe1ec901dca6acc1300900812b1058009f44d42591148adc50824b,
0x4722f1f55e22259c0ea05b50000a9e8863042264726f1e44c3305b98ac278e2a55e1c5c05f901d088217e266b8485d6dc8535a7c536a9b45b78c785d2df4643bb45bc2ef278da99d4c217b4a129654be43e49eab3d8a00000e20e30c04b5527b1ddd10adcb46fa0ade3acd866b8924504e13133896c4a6246594ac4d616b06,
0x52aab6a17429654be0000e20e30c043e827b1ddd10a65e22620a8cc83ee35f153de42ac608c2224cdec5378fa96d4b84051dc0ed8c963b068d102c77228013c897449ecb5592ac71616b06115ab0845cdd852ca97d3b09da00007107186023bba2150546641f71af8fa27d319a912de40e1c444000071888519aa219ae0606,
0x529ca8d12eac2c52eb3152d992c7603b965a88ac45ca59127ac19584dd800007107186021f413d8eee88532f20a8cc83ee35f0b689ea44b3e8bc8d5963841b1a6e9e409b84db2df56f8b7b05325880001c41c61808eee88541519907dc6be3b5112cfa23357912261c26ac2638b1c1df822a114088ddf4f2070a8ba5aacce0,
0x5638b0b58308ad58422e6ec29654be95d4b12a340001c41c618087d04f63bba214cbc82a3320fb8d7c54e16d13d4896f2570b0e18742acb1c226e98f09b84dbadf56f8b7b05325392a00003bb96a0a9c2da27a9f4066af24328b6a9b08a5c31590847aa0c92138f7558adac4f9a7753b89bc4ddae1d70639370abc894be95d,
0x49ea44a3e88cd5e50e1313f899c4ae2531232c95626b0b583000089877922511190821c7793b8490fa87c0000b68a902dc2a50b580c6f265632221112d8452e18ac7aa0c97868e1c6c83dd5628e546b6dac6d8a7cd3b89bc4ddae1d7063931c18d806b0e157923c8d4b63b63258ec1a343b914b8a004f225d127b2d5662b25,
0x457c9164bd00002d6b5527b0a0110a65e1f311307e054e16d13d48942d616e20f4a9054a0e3bca5b52ac279398687005b455f3c99b104e82db31e46c63861732b2c626317537aaa45d6ad71c226e98f0ab94f926e136cb7d5be2dec17c0a66282539506e542ab00b15869154890af99089164bd000038877746f96a0a9c2da,
0x5d981b60d99c50dd6ae656c2cb962028b13016edcb6e5712589a84b2e1314b099c4ae2531232cc5626b0b58305ed2963025418c70abc03016b8c29b5a54d012ab0d22a912]

def c_S4 : List Nat := c_S4_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg4 : ∀ a, EntriesSat a c_B4 → EntriesSat a c_B5 :=
  autoCheckSeg_sound c_B4 13 c_S4 c_B5 (by decide +kernel)

def c_S5_0 : List Nat := [
0x5df017b4a13211e340000b5999c7186025aa93d910af2c7948b995522eb6d698ad80a0c95628cfd5089f34de26ed70eb831c98cedc2af2877c05ed908a5952fb14151a0000b5ad549ec77744299787cc8df1f80cc8b5054e16d13d48941c73e8bcadc268986c136b9584c7163831bc0001c42261af8a9c2da3c5112838cf2a,
0x438ef2e531b1a449a2624c735454ce000415953c66c338196ae797724497968a58c56e1306489d958a3776d8a7cd3789bb5c3ae0c72637570abc91e5626712b894c48cb3158e2c4d616b067953c94abc030561a44951aa834bd245922a2d715f3851de4f2126786008869624aebc757a66cd6282b3cd9093d21f11194bea59,
0x5a16d8156131c58e0c6f7972b60dd8ac52351b91e02c26608307cce44625630ee93ea9e44e1a70974cba05ce0f8c768a674c73945b10ce0267255559cef800005accce38c3bba37889482b2a79815e5ecd91340924504e1379688bc4ce2531232c415ecb29589ac2d60cace4c40000eee8de22520aca9e44619b0ce065ae2e,
0x577260a19c1f45a323312a5111de68a62495a48d6f2b785bb82240007772d51f44666f335f93c7190e2297090badb90a8d535a6d5368b6f174800071860232e13d8eee3e62250b6838ebaf2261545e64e15174bcbdca2b6a17429854ce0000b5999c7183e827b1ddd1bc44a32f20aca9ef317822ee8000b551f80f98cbef30,
0x5ca6f34562a4bd25835f70a3ccdde440b6fa26fc4b226a120000071860232e1ddc7cc5aa19a1538c08bb05d22f1071ebbb5dc93d06703362239f00fbc7d179b33644d02491412c19626b290001ddc38e4f4222bcd5d04e831ecb019598e531b18f6c4c024013e89a84b2b945caae5937a0003010b68c08bb05d22f1071ebbb,
0x438ef3a5bb17c94ca09700020dd0400b6198bce56e65f2532025800082c41b82d865ef38114bcd856e24b709bcd5844c296e7102da60df4592ad3c48cb06129ac2c4ceb134df800038838c3011970eee8841f305b08945aa19a1af8a9c6040e3aebc89838f1ca2eed7724f479b8214bb8e1255f29b0b3c57b172adb05fc2e6,
0x44d624d1310905c26284204b089852acc1ee895c80ee81541a62929cf375882c015b0ad13761b508d444e33899641e29f44dfa6f572cb955ca04781fc0eb70abcc845e26756b894c48caf6594ac4d618b0b5831b254c2a672683bc9e62f300c13c0159cef878d05ed2849723639115e580000b5999c7186025aa93d9056604,
0x45ac2dc79eadc4bc8a630432b15e70c691268988482dce533800038882b35f0cd866433019c2e79772bbb224bcf13c0e15231372cdc8e13685a261b04d8156131c58e0c6f79d29854ce4d07793cc5e601827802b39df0f1a0bda5092e46c7222bcb000016b3338e30c04b5527b20acc08f3b5b897914c6086562bce5e70c69,
0x448024b1350965c26f3c117899c4ae2531232c01620af6589ac2d60c4d05672a0c0001c43bba37889482b2a70b68aa033627a8cc866033871738c038ef3f56529bd6d8b6b79eb94dca8ac348aa44857cc8448b0000eee54e16d15409ea7d23e31f00fba7db3e8bcf85cce575548badd04dad0001ddc5b44f53e91f00fb67d1,
0x44a624679aabd9626b0b5832b3800077746f11290544f4223071de82da95613cfd5a2ad836a1bb089c46a3723099820c1878c307ccb46722312b1937a3ba506a7d53c89c34e12e99740b9c1f18f607903b479dbbc9e62a670bda509e34f005673be1e609723639114304f2c00005accce38c3012d549ec82b7a008a5e7c260,
0x414c0002d41da8fa43357a1b7297d648f1dc36c8e1a40b1dc8a98512cb570991809d225a1c302393b49d84dc0229c2a9e42311b915aed0b6c0acf9656b0d56131c58e0c6f7a0b62099c442174b945aacce04c4256d2b09555b50ba1df0ace36380002d66673010fa09ec7776e511282e065e4150fb8a9ef4270988bc456267,
0x45b44f50e3911cfa26057a29c503ccae6563acb836c1b31459bacb76ad872bac405cc26018e2aa45d6f3d6d6b01558a33f54226f1376b875c18cec2f01790bd9578060ac348aa44857cc8448b0b5d2f4259585892d60c0000b5ad54eee3f01f30cc87dc2da27a871c88e7d119a16ade88acb1c20d8d3749b84db2df56f8b7b,
0x537e9bd5cb2e55728e157a2bd11e86259114b84c45e22b133ab5c4ae2531232bd9626b0c585ac182f6ace79825c92ba9620c02539506a8d00005accce6025aa93d8eee3f046f112905454e16d13d438ef4679f09004c0b005882b455b06d437611388d465a33927d47c63c8546896561626a589892d60c0000b5999ceee54e,
0x4060ac34892a352f494e48b24545ae2be70a3bc9e841804b12575e80f306ca3c00d92ace4b91b1c3044457963211e34ef80bc05e42f694200005accce38c3012d549ecf4863e8e19b98acb26709687089ba79231e13b09b85beadf16f60a64a72c355840000e21dddc4844a2d415385b44f50e30cd5e8eacc2038f6c7bae81,
0x4a9e1c735f2f0c892f4a38a92655cc29059700002d66670e3912d784f4970901d00d85c32d8b015b4033f54208843e21df0e6867c35a17e5638774e3674137e9b68e1829815d09e84a0289709896958a9dc4de26ed70eb8319db855e8e9e44f006988c46e337236a5b04b51599acad63cb0d58436b9584c7163831bde8c55e,
0x5e9eac0759800071838e442844872088f1c90459e9cac6442220c00038c1c70e28bfc5fc1c80e487281177a68cf17d4a875b70ba85d00003bc0cd0eec3ea2a79110d7466041698187203367a62b00c948880760000eec8853030448722f4b6a80cf06723386a78a344d624d6e72735402a826a8a7fd60cb1300007109ee82b,
0x5dc63b51d90ec59c0d090000e30c0477819a0e38c087761f5153c8886ba43a2218cc08851c50e4905a60a6b8bd49e9ef4b3368f5076a3b11ef0ee940ea820000e309ee82b4432214714392416a23cc16f51328aaf01de0003e89f4cfc888644ca214726f50078bd34ca2f4e0000e3071c82b4428e28bfc5fc0890e4111e392,
0x539a9ff503a8259b6a820000e30c044f71f520aca9e1c743a221912c660447a214714392416bd555b06ec58811a84c80000b5999c38e44b4473d5158c10708a199ccded8552d992c760f526848a4966251659900007186023bc0cd071c6043bb1e247d454f0e3a1d110c89633022147143924169829ea6ac660fb079e98f4b,
0x513288f442bd65d54f5629e8b193deb6e4acb3805d42e81492cc4a2cb3266daa09eae00027b8fa905654f0e3a258cc08854161819eb0abf2f122041105de69d8e70678cc41d0357d50a9cd4e727fd402a824c7263dc2492048fadb93f600027ba0aca9e82c2d73d5cd4cf4b0ab336d50400027ba25910a6061c8bd59ea2f53,
0x559c6c77801115eb2f54147bd2493a4a114b8a004f225d127bbe19b617c5413d2160cb0b58e2c956620000b5999c7186025aaa0aca9e1c7225bd6822866f7a7b6154b66a732590148404171da901c846ba77ac3d55ea0d1a4e6a73939ea0766daa092aace075027ec00038c30113dc7d482b2a7871d0e888644a226912c660,
0x567aaec39487f558e1ea0f431b4e285fd5730cf06c828e597353deaef4a1358935b9cbdc709bd69b1abe9149099d5ae259129ac2048cb31589ac31616b0677c05e02f217b4e6a8059b617c541255d2b698e4c7a6819c0ea06a8a7fd4dce12490247d6dc9fb7a40b9c5d057a48f255400016b3338e30c04b55415953c38ef5b,
0x5ebe670559845d73c0003011810fa68873050e4debcac608883bc1e2127092048ccd264c33c3d708123d43270ed47643b12060f78774a07541153059e9ef0000e309ee82b3e89f1110e88443da0b503e60b7aeab1823288844219c110a889560341c00038c1c7221d10882d2ff1800c0c1122fe1820220f5c6f4b549c162a2,
0x50f282d3050e507183921c83d8820eac6547b41de9a696202908079c407211bd31ec00001c61de0f3276a19a0e38eec7661f5153c8886ba33021d510887941698287283921c80e29ec2ac660fb07800038c1c718287283921c80e2866ef601e82a3dbca65008583b1732a0954114fd3de2c700018089ee7c043aa210c14391,
0x44dc289628363cdc66e4713384da16c6e11508b1bb0d8159f2cad62ab0857bab098e2c70637bd6d9c09a04ada5612aa95477c05e02f217b4e6a73939e9ff503a824a7e9ef16385f1504f4800005accce38c3012d5505654f7b18f3951ef4c32830802100e97b08000ef07993b50cd071c7763b30fa8a9e44435d19810ea884,
0x488c3b17a58ed4774a827a42c7164a0000b5999c7186025aaa0ad10a60b2fe044838e44b7b298988260c334f2b1558097e497a4b170cb821c59945c280ef6d1000071860232e0cd0f124f42a722147cc60b08922647267d17b23d89ebef5e684bd743c21af56391bc91e44622b36c8de270c3869b217a61a622e1188db62a6,
0x422cf683252b001dc88900022142246083e80e4decee5717f0b957fc3011752fa980cac51b18cf125e92c5c32e086be33a70a3689d509cd4fda7fd9b6a8215f0afc00038c30119709ee3ea2a70f98cc06ba3030e408887d23e01f45eccac032522241dc3b77b23d3c51ed1a7aa3d245002794a127fd40ecdb15f0afdec693d,
0x510a0f1328bda1ece4b23952bb1b9ad727b30f6d7ae24b14a09a84b2e137b28a484ce2535840919662b13585ac192849fb503b36c2f8f6349e90fd8a04cb5679b2088c3b11d90f51e963b51dd2a09e900000b5999c7186025aaa0ad10a448305b5cc2241c77b48575d346af3252b0140ea090000e309ee8850890e4114e392,
0x49ee54e442913110c4485cf2f0087843e3051f44b5233143d0e45edae5717f0b957fc30117527353f6a826030d8c6beb8600013dc0b85a91989f48f805537b63da4cda3de6e713a95ac6e42313da8d904464e6bd21df00000b5999c7186025aaa0ad10a82d443182ded6cde697ab0959ec500000710ef08df4430719ed4f4d,
0x5616267589ab69628f6a364111939aef8684a825e900000b5999c7186025aaa0ad10a88622418287de3363e8bdbcca20ef559ae780006023022214c147d11c9bdb96c65995370159ae2f6c125b84c7da3dc14b99f0cdad855603794cde15407799282281560762e6539a9fb5038918524cdb7542a0981ed095048000718602,
0x44ceb131492cc59b6a8200005accce60227b9538898886224071cc147d01c9bdc5e223b7559b794cde0e708a03b17329cd504aa0800038c30113dd10a8863051f40722f7052e9929822e955633db9eda470379070581ec10532ab14bba339497a4b1256b8619d3851b449424ffa81d9b6a8215f0afdec693d6282c19662253,
0x560cb1c592acc400016b3338e309ee885443071c7283901c9112dee6d8568dbacd40ecdb54100007184f7442a2187283901c921d112c88f1c50459ee4aca1820c746343192d196f557caa30a804842b21460941a88cee6ab34d99f451ef547a48a7051026d709896422c89d337aacd73c9d04fea825652b351232c184a6b0b,
0x559ec50364111800016b3338e30c04b55415a21505a8867bb2b3076e3b55c7ae35e22ac61ea8440cda66c7b4281d504d09504bdc000038c30113dd10a8863051f407248a71c30459eea92e562b851814c0f612b05c00038c30119706684f42a70f98c1439419b0e1dee8ac6083839ccce6517b93469ea829714009e449ea07,
0x44ba25b1298919662b13585ac193f6cdb54100009ee54e22620b510e05c2d48cc438ef7756305782226b5337bdd5ee84b23952bb1b9ad721258a504d4e137b9bdc5ee04cd7b7b5d4dcc1b065ab425ed6292133894c48cb31589ac2d60cf6a6e713a95ac4613721189df09424e6a7ed3fea07504b36d5042be15fbd21ec693d,
0x5662f786281b2088cf634fdbbe19b6a827a400002d66671c618096aa82b442a0b5ef4ac57bba4bd258b8670a3689d509ff66daa0857c2bf0000e30c0465c27b95387cc44c0e3a0b510e3363e8bde5c2622c6c13761b02af756131c58e0c6f00007105b482b2a7113038cf785b196654dc0566b8bdb049626a12cb84c524267,
0x40002d72a805b088844a21d10f9760ba227a153910844c2a93df1c28cdf5353de927a4464a10af857ef487b180002d66671c618096aa82b442bdece52aec0feb73558ed720bf3de5aea1b05eb892c52826a3739b95c2625d12d918deec1780bc85ed284a0715f0afc2f893d5e99b3448cb08583094d616ad7586099d626292,
0x5662b13585ac193fecdb5410af857e972567000071860232e13dca9c88446f05b08944480e3bdfda16d826c0ab098e2c7063780003882da2a711291c01c67bf3df1ae2f6c1258965c2622f149099c4a624657b2cc5652b13585ac193f69fd66daa0857c2bf56700009ee54e44223782d844a2240170b523310e3bdf56c2de7,
0x43be3d43270ed47643b134b2b1c8163de1dd123c34c46265a9c30e1a6e33723884512b2b7bf3de1584f7f6e734c09a0f006fa1b2559c9722221b1c3044457bdbd8ddf01780bc85ed2849fb503a82457c2bf0be2a09e900000b5999c7186025aaa0adf00ac57bea4bd258b865c13851b44ea8114b84c45e292133894c48caf6,
0x5f06e13149099c4ba2591298919662b13585ac180007893e991308908870e3be08c4aabf0a897e513c6a2062829dee628f7a4bd31c26889149099c4b22531232b01e96b31589ac2d60c66d7b53be13a09ff66db38087e446628132d59ea821eca73400016b3338e309ee3ea2a7a2151be82d22435cc2206084433e04814f5c,
0x53f6292598b36d50426b58980002d638c3012d549ee3321f7153ccc06ba35f0fc10581c722498187203367c2993de960ec0001dd910ad703030e45f08e136973761b02ac2638b1c18def827c08ee0c963de1dcb2d5b9cef8504b36c2f8a827a406012aace0221b14099eacf3641119f000000b5999c7186025aa953d10a82d,
0x4f127801f50fb8a9e7e435f0fc10581c72248cddf0c7145733a9d58eb2e37b9b4c36628d56dab44dd662358c2c015b00c31380905df6d3a5429828bdc6021c7b7ac6e23691a70e39710bea77c05e02f217b4e827fd4022be15f94e458a54a166a7bc2f8ce1561a6bd2269ac165a6b9d189574d03a805d42e8709248123eb6e,
0x5f10f857c2105c8323b94ae8a59662f8675027ec30017c2a50b353decdb54127fd39e9cd0bd85e42f00000b58e30c04b5527ba0a8a9e8853301ae8d7c3f0416071c89260b7c3ab1c3d01b338a1bad5ccad85973bec51a6013122afc71e62c6af98881980ae6620305df09a014b2cc450cb2900005ac7c43e41f41de0ed4334,
0x4c04b5527ba0a8a9e8853301ae8d7c3f0416221838e4497c5b02158ad3b605303d84a00019a16a86645a816b8cd8c143943038e1df14ac70cc86b8dba6e64d033800003e21f20fa07d43ee2a78fc11c08ce0b6be25dc6ac05ce99bcc94ddd08a03b1734b994e6a82550453f4f78b1d2a8ce000018089ee54f442a218c14391,
0x539aa0966d86012aace075027ec87e443628132d504f48267ab3df00bd33669b2088cf8300005accce38c3012d54a9e8854433e3110aac6788be294b864b202903876a407208be15f10f6e684be1df0c1780bc85ed39a9cf4e827fd402a07504b36ca942cd4f785f150495d4b106012aaea0709248123eb6e4fd80002d638c,
0x5c8ef897c309ac49aad756abe09626b0c583ac19df09574ada6819c0d5153715e923c9551738ba18a00000b58f887c83e83bc1da86685aa3c49e007d43322d40fb8a9e7e416ba37cd7c3f0416221db9a1c77c6bdcc228118337bc45ea0a5b3258ec051ef491278ee5c26cb57c58a484ce2591298919662b13585ac19ed4ef8,
0x4f1282a46f112888c1c77c7b84d130d2e6ec3605584c7163831bdf1a4637c63e0d7a64cf366b14159e6c82233be02f01790bda73539e9ff500b36ca942cd4f785f150495d4b10601f00ea0709248123eb6e4fdbd2000016b3338e30c04b552a7a215f1c3696af9809bd2deb6a9382c544b3d77dabb15b072937587f4366ac7,
0x400016b1f3be449f227244c2b71c4c6fb36d072033eac70d31b8da16d8158d2c21584c7163831bdf1ed882673c0159c6c70c11115f1c5af035b8499c09a04be25552a892048fadb861aef80bc05e42f69fb66d85f1504f480c03e0000016b3338e30c04b552a7be41c2622f1158a484ce2531232bd9662b13585ac1959c000,
0x40007db16dbe556e65f86a9827558aa632ef0cdd82a33e5f5b09d8402291ee8934458dce5ee0f5d73e99a62a999d27096d5d2a5b876e3b358400003886031c5a0acfa06bc1f6198973c4497ca386d4e2a6b0000fa110a65e41593d8fa2f9370a0af92c495d15fbe41f00f487c8a50800016b3338e316aa6027c91b1d2e493d,
0x5c2626059eac415d8ad83949bac3fa1b356385f19b4f910bc05e5f2c17b594acc448cb06129ac2c4ceb1300005ad6aa38e13f13d0a9c60419a19788983f02d513d87d81c722511207dc7767cc0c055949b34d82da56d0b6702e8000a9c77816dbe5cb449f11833855f2a0001f40e38c0833432f16a89ec7db7cb16853e0062,
0x466865e2d513d838ebc3222be680e8e122e027c536a9b45b78c79c2af970d62b1c3666eb56c2c404c0294709bcd5f30f910bc05e5f2c17b598891960c253585899d6260000b5ad5471c27e27a1538c0833432f11307e05aa27b0fb038e44a5ab11207dcf9916d2b24acadf355eb5b5ad8a8e4fe3855f2e29f1490924504257,
0x5f2ca6162a999d27096d5d2a5b87683b35cb85ec00016b5aa980c716dcd32f3704898e381f820ac9ec6bc331071df3807470917013e29b54da2dbc63ce150000fa071c60419a1978b544f63f10b69f362d65649571be6abd6b6b5b151c9fc70ab369f2ef351450a4849228212bac19616b2959880007d038e13f13d0a9c604,
0x49ecf9e70988b1a5cdd86c0abdd584c7163831bd59ec5000007111be82b0e33e7598ab711b51791802086562bce5e70194369ab456002402c627c009cf9b63486dcdd6ad85880980528e137cd309d8403dd0e086c1f32f943791b955b426756b89744a62465972cc5628b135862c2d60cef81eba6493269974cd29d82fcf93,
0x45aefa2192bae464e2ea4e73aa150400027b9f445ae5537d096800bcabe72b97045fc2e51900c045d4d717cf892c52826a12ca7353f6cdb5410000a9cb9e5d82e917804f702e111df40b632cca9b80ac00002e1f18f802d77cfbe708824cd7c985ed2dc43e567b141f3a6c877c00002d6b553018e2db96dcd6e0b8e07e082b,
0x5aa6cc51c88ce06d439660a8cfd8d2c55333a4e12da96e613a6698403dd1ebae940006031c5a0ad0587d13ed1f8d06a5af7d1b4e9aa63871c096e58263845b1afa9594fa1027ad896c206f026ae6d32e99a62a999d27096d4b7273d3fa539162a7bc7b29cd610309c7ba3d75d28000c0638b41593dccc06ba1f511110587d1,
0x558aad819e0ce46705e40443becbbc5dd634be454c2fa66e73be05ca2ea17f0c0400016b1f10f907d03322d40cd07e082b5ab1de05b47761f51124d7c81a19b0ce00b82d62a98fb816efa75b997e1aa609d00020ad05881a197be996ec5f8532827800081a41002d8662fa5562add16e40001990cd066c338196168df48ac5,
0x5df65de2eeb1a5f50fa6613b0807ba26b126b7397b8ef81eba65d33499b62a999d27096d5d2a5b94c2b084e6a7ed5040000b58f887c83e83018e2c7e082b5cf2e916ac4f73301ae87d4444224bea56e25e4531821958afa50000cc866882b40d208066c33819702d9f505a05b80179cae1ae1adab1cbec1b304e1bad596b71,
0x4a72cdb54127ed3de9d04e68b3458af9e39e9bc8dcaaf256d099d5ae25d129ac2048cb2e5a6acc5628b135862c2d60cf9d530bbe1f221780bc85ec7ae9974cd266d4ecc55333a4e12daba54b73140d900000b5ad54c0638b6e5b735be2dc171c0fc1056faa6b8be9df44ea80db8cf8dd6acb5b8ab155b033c19c8ce0bc8088,
0x4fa2fac064ab14c569f34de26ec7260001990cd066c33841e16adf56acb1d60d746d436932397f598aabf5b8979010cac579cbce036e194613b080dd66d36530f755b0ad110307044401b05882c0158e26012007f4b4458d3948c1c5ecaec6b8b7340e4d720bf16e9d50fa0145af5c496294135384df522920be14388b854a,
0x45aa330690344016efae562a9914c66021ae8cdc6d436360a8cf97d626077dac415b06eb0d9ab1c358f974e8be4573e9974cd3154cce9384b6a5b9840c275d2af6db9c24d5832b09130ef81f28f8800016b1f10f907d06031c58fc07dc60a35f11256ac7da3311f407d82db7d6b8554e2a6b0000fa071c60419a1978b544f6,
0x49ecfaf5648b205b4b522a2959ca64e760198049586e770c38808d9c7295682fc95d8afa19686b02f8b3d11c084958e2a22f29cd4366d52047abbcdd6ac55a22b601922ac77d98acc826027c885e02f217b126ac1852cb315612261df039100005ad6aa27e27a0cc86683f01f71af889233619c2d589ec3ec65b0b70500d29,
0x49ee7d105b969817832d7d82b154c8a637d70d747223aa1b50d8d82ae122e98e5952c9fc4f8a75136a9b45b78cadf36e157d685f9f583e52343e582f01790bd8f8972eb9f4c9264c7683b35edb73849ab067d58a59662ac244c3be184ec2062a999d27096d5d2a5b93340000b5ad54c0638b32f37547e03ee3051af8892b56,
0x5f48fb0314030c7146233123ead39a9ce4fdb36dd50a820000e40a9c3322d40cd105433619c1ae905881e41e20fc9ee6063300fa88887d105bbec97d404f7d08134a729ef162800072033635d13dcc0c6601f51110fa25ac16bbec57f0d717092b2d7f6bf96020e0467e61f2efadc417e0864fd8000a9c5a84150ce103c5aa,
0x56aafb619017057d4abe2dd013cb00072026810400039019b1ae8f126063301e087d44443e816b0fca7e216bbed56e65e3532021d58afb37d280006643344150cd867082c40d208016cfb45b897fd4c60a200020b10340b6196becc0bcf262d02af8b8232417f0c8064e3016b8bec472c3645658e50c565fb5b98324146ac5,
0x5f5efab3728a3452c286135ab5c49ab2e598aca5626b0c5832b09b9c8985ed309d840bec267910c7721807d52f4d5cc6cd56791c0e2a46b2629b2087cc5552e92648c66753611118c946675630ec9d4ca764cda66932e9804b725b527693a49ca4e174ab9f5cdae5c86e3e21eb8ecdf2417b0bc85e1df0f9100005accce38c,
0x466481a4100cb866c83519c3eddc32abe751974cb823251920bf860e32c1900c9c602d717da8ea86d43961c7ab2cc56b73064ab14c826350558da46ca2ac1511804c04b4459ebbed5deaec56c1cd4e526eb10787f4366ac70bf18a018638a7d9188cc48fb414905f0a945392b691707b2cdb54127ed3de9ce4e68b7459a2c5,
0x570266a0000f9871865c30120ad0583376b9359110e8791c8a21416efbc33927d47c6fac7dd06d08d46eb37600002d666727b16a866865e3e8a3a5f766714fa047800088f1c7bee9c2a9bd1da0f74774a6153380009ec82b4161540cbc2da1f4182df725e45c4aa1811cb8553080010565a83e88ce5f70c697d4299c00082b,
0x4cb860235e20ad058bb040d2100fa23ec19bb5c9ac8dbf43c82d9f7c33c0462208bc8abf30e0cfc700beb2d9b7280da3dc12c922dc24ce04be256124091f5b729c40006bc415aec10807d11f60ce066ed726b236fd0f20b62a7bef59c036470a17ed29c0a80a20450d3466e56019459840ed2f2022cbbaa61535337d6feb80,
0x505838a1ca1f4466ed726b217f8bf888743ca25112c0b73bb96bc7208857e09a982a6ac05633d3400038c1c50e50bfc38e2fe22582203901c30e49f804290b2a220d72ac03273ef0cd40001f30e30cb8602415a0b066ed716b93639ac888743ca28816e3917dfaafcbf85f8054028150694b70a3ef54d4fb866f80007cc38c,
0x491e4623989c74dfc9c64e2082c3de1cb1e626f4762fb92058fe07a442b1ee8ee94c2dc84bb33e8d986c67c8a9c42fefb65bfae017020000b5999c71860235e13d905682c5d820690748ee42020791e084847e0e287287d119b982df840a82fdaa0c6c8e2208b3728cdcba256019441defc0689b37d37a66a0000e311bc602,
0x573800030118287228a20881fbc22cfc52e825f0650e147e185988546b735c2b01848acc328b3094bc0ed2f2022d4c2b7f5c02e05730b995cd2e700003e61c61970c0482b19916a07283373050e45144885550bf10ad497a16e0000f284f57e18fdc26a8893443f01580d073273f05f7ecc22f2022cbbafbe33512ec94447b,
0x4fa23373050e45f90888560308cc9864e66103b54b45e4045a9856feb805c0ae61732b9a5ce0000c0482b1ca1f4466e60a1c8a211542fc76a7308c22a8883383f14ba097c1941929c280ec4a617741180867e229854cea6a66fadfd7020001f30e30cb8602415a0b104039419b98287228874512215f8c6b82152b01bcab99,
0x5682fa6126ac19b9ccfa574acc95848982682b39df06cc3633ed9f220000b5999c71860222493d905638a1ca1f45f926967e29024ba0de54be0ca0ca0e1d70a03b129808c7e3bf1897648f2311cc538c9c4105b855738b99530a99d4d4cdf6e425d8d8cfb67c8a9c58440000b5999c71860227b20ad058e2641023f0cbc394,
0x550cb8566fad740005aa416206903c83827a8ce5f943a731e2b2c1b4a667df3f0d29840970a059c28e3db6701ae4d38f5e25d923c8c47314e32710416e1554a2acd740b9e7b03f21844fc25c0ae016fefb777dab61f76fb80bfa9c57b6a61533a9a99bedc84bb096961826b58989e1638adf58e89fd64a2865948aa1680aee,
0x4bbcabf19f17f15965f80542998140b815c02dfdf96fca541a531296e1477925554c2a6a66fbe980003e61c61970c0482b416206904081e41c1f41f98e28565b6b56e2bfb6022b1467c33919c17901105de2eebea14c2a6700020ac6645a840d208065c7d016d13d46703367e5b6801520e60610284bfe64931117e1136b89,
0x5f723dd6103f25f9afb777dab61f76fb8538bf319f4fa615c2ba450cae356f89e04d624d5a7acc9652b2658eac71626b066e4337d4d4ac26e722609a0a67530bbe1f229765671b30d8cfb600005accce38c30111249ec82b7e71bf88f61cb3443ee426cd095592e9800016b33398089ec82b41615410748ee32f0b6872afcd,
0x59c0f571750ba15040001c61ae89ee82b416111038e54f40d20d113288f3300fa910c8961c50e50c16fd075fb855f58db44f227808c4dc94ef2768dc89eb4f43305a1689744a224db02af6111af717be22b6c4bf39f229765671b19f6cbd85ecaf6c00016b3338e30c0444927b3f3da1e66a24291ec8c470737f27103aa1cb,
0x400038c35d13dd05682c222071ca9e81a19b20d113288f3300fa910c87844b0e28728fd26c299c4d36106745847c28810b4e7a7ed3fea01503a825426a1466daa08a7e2c72a527bc59a0001c613dcfa688f44321e112c38a1ca0e45fa2d85683a221e3cf5875519c87983dc1da8f987a43dd1dd281d9b653d4f78b196dc959,
0x4a722c529e8b18a949ef166804d5869af489a6b05969ae7e780002d66671c6180889282b7ea2221d54ab25d38000c046ba3021dd8ef482b41611105b87d53e996bcaa46601f50e55fa6a5c339101558c3e47c5101d742eaa7e8bf4139e9ff500a81ca7a2c62a527bc59aa6a66fa5659c0f571750ba1504e1248fadb92409fb,
0x55a01b523391a95f46eb37608e15b05e577d823c3c84997dbbea158a71438ab1b5aa8ae62fe8cf0672b2e1b23ee02fe2ea7d3353deaef4a67025652aab6e1742ba55ca26b56b8935c28b325952c4d618b0666fa9a9584c866e722604584d00c0bbe1f221774bb2b397a66cc3633ed97b49cd4ffa805412a1366daa0857c2bf,
0x5984b815c00cfd50efd512d093114ab0d58435452aabdc70a36252c495d7ea0af9504a014ffa73457efcf7c8a5d959c6c67db00002d66671c61808892fd61ad17d5abeabf19e17852a800019a1dd905454f05e206da2efd520b9a9dd54ac034e83fccae14b07e83d1fa4fd325112408c671d3871b948901ee0ed869cd9eac7]

def c_S5 : List Nat := c_S5_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg5 : ∀ a, EntriesSat a c_B5 → EntriesSat a c_B6 :=
  autoCheckSeg_sound c_B5 13 c_S5 c_B6 (by decide +kernel)

def c_S6_0 : List Nat := [
0x5b5cac2638b1c18defd709984502881345ce3be000016b33385c08905aa19a1af89ec82d40f1f44d7876a3c31de0f1483e1ca0e45fb0ac034d1a2081666923db76c91a48f2311bf93d49c64e2072df58cfa574ab7d5aeb3258eac31f2213300005accce17022416a86686be27b20b503c7d141f0e50c08b0a5772bf038efd7,
0x55ae2531232bd9682b32594ac4d618b0b5833e44d98a6153386049a0ace3633ed94d60000b5999c71844841593d905a81e4248b68fa277641f0e287283900e3bf69f369bf1da0a508163ba7032fb1c364614e229854ce4d05672cc40008de22420ac7dc4f6416a0785b45501ca071c88865e6e63f65f589eb4f4342d12edd8,
0x507c1c71c50e51fb8ac70dd8808de09e86df89b9b78d0b44bb76162adae7bc2b098e2c70637bbe1f22a6153380002d63e01f820ac7dc4f62a70b68aa03ec35e1e60f141c67edbd35580dca35c1a587b63d41d890b08163de1dd12edbb648d2479cc45082594f52718416e137d609753c89e02313f659f4227117abb95d2267,
0x56f2922491a49125295e4b0262531492b04498f52fa0d777926392ec6c67db3e4400016b3338e30c0482b27b20b46667d17ef2714964fac35aa21c2c4ab25d329854ce00033398090564f64269f44cbc3957eebf69fb06cc530a99c9a04ce5671b19f6c0000b5999c71844841593d905a81e4248b68fa27763b51e18ef078a,
0x5c262270c09341638b251232c184a6b0b133ac4c45e22957b2b38d8cfb600005accce38c22420ad05a7d01ca071ceecfdf7eba70c286132088bf71fbacfa574acc9fb66261c69570a862d6164ab25be6abd6b62a399c69cb1bb0d64740acb66d0cfdbfc4ce6d13ccc2fea6b0bbaf4cd98fd6530a99c3024d056703116eeb78,
0x42d666741593d8a9c2da0e33f85fb24624ea8974744e13565bcd467afdf67d08a445eae9133894c48caf65992c4d616b067c8ab38d986c65308605f6c0000b5999c71844841593d905a5a22d21699a2cd3840f13d0b502da3e80e5038efe07a7bd9de9666d1ea0ed476e3b11ef0ee97d846168d11894bef5414009e44bae06,
0x560c253133ac4c45eaf656709659c0b0b000199d1bc44841593d905a1c732f153c888fe3113bcd5c0c651078aac974c2297f02bd9fc2fde77924ad31c98a4af24a5246b795bc2ddc112f914bb2b38d8cfb67eb00002d66671c618090564f64168ccdfc4e154f3278891e70d4f6a7a4512dcb595bde1584ef87c8a9854ce000,
0x4716df470a089d298976530a99c3024d07f129ad4e2b291232c184a6b0b56bac304ceb1356fac755c6b265772d0445eaf65673f919f4ae95991b31f22fd63633ed800016b3338e30c0482b27b20b4fa23940e39dd9fca22779abf8d310af65670000cce8de22420ac9ec82d0e39978a9efe44e3123de36288703384d652246,
0x5fcef457033eb1c36a61533a9ad4e2e8156bac304aea8358580002d666746f20ac9ec82d3e8871ccbc54e3bb93d47d0fe67a6a221a1eac06e51ae0d2c3db1ea0ed476242c2058f787744bb24291edbb648d2479cc4e0e6fe14209653d49c61058754396e137d618984ba9e44f0030c8c4ac531f3f652fc92f4962e197043a3,
0x564cb1d589ac2d60cf914bb1b31faca6153386049a0ace3633ed9fc4a6b53880002d66671c618090564f64169f447281c77f43cf84c024b1350964480e1358009755a2462369a710320fe612baa0d4d6a711232c184a6b0b133ac4c45eaf65672c415b0fbb533a985fc80000b5999d1bc44841593d905a7d10e39978eee4f5,
0x58deef8535a9c499cace3633ed800016b3338e310564f63e88719fd23d94440454ce0f4d687ab01b946b834b0f6c7a83b1216102c7bc3ba5f612ec90a47b246923ce6270737f0a104b29c61058754396e137d609753c89e023118f9fb297e1d1bcd5be8e147f3bf95fc8cfa117abb95d2ae356f899c4a624657b2d05664b29,
0x5bc2e1b530a99d2aaa5952f80007cc38c32e20ac9ec3323e80b68cbc777442a21911e38a44c982c2243e87f62a0de6a257585800038e777222bfad3884627d619c110ecfa08caac974cae97f42cc9fd2f913661b19f6ca6153380002d66671c618090564f64169f45fd4f05798b86d3d69e8685a25dbb0d817f0ab098e2c70,
0x48c4f547a48a004f225d709b819fd6fdf4bb06049a0b1c592891960c253585899d62622f114abd959ccfa574acc9fc29553661b19f6cf9100005accce38c22420ac9ec82d1991f405b43947f6ab00ca269e076904de9ef673130f0c7843cc061962078c3d256281292fc9644b0a4bd258b865c10e2dc24e244f8a6d5368b6f,
0x44b2fef670094c00066722420ac9ecbb05d790e887c44c32f1110a9eff17f5889c0001c75d79115fe09c478d918845a25d000199d0564f65d82ebccbc54f225bfbdfd622770319441e2ab25d33fb4452af67f0bbc92aafea7f13e452ecace3633ed9fac0000b5999c71860241593d905afee4e23fb0cda3de5f6118451ed1a,
0x5f220000b5999c71860241593d838eff44e23e4c8c422d12eb84dfe42537f8bfc04ceb131232c196160000b5999c89082b27b154038ebaf22619789ea7d17f9ab44da6b000c80901f36e5d79f3d144c024b14a09a84b2b06585ac4d66294c538ac415b0fbb533a98400016b333a0ac9ec5500e39978a9c4f53e8911dfe4e13,
0x49ee1c73e9a2188963921ca3fdd96af51230a82400038c30111210563ee35f13dd10cdcc447a214714392416bfd9fc2ef24aabfa5fe8f914bb1b19f6c0000b5999c71860241593d9fea9c470d918845a25d70988a5de4ff370a3fc5fe0cfa117aba44ce2531232bd9664b13585ac1959c6cc7eb29a99bedc87f725d8d8cfb6,
0x4c0482b0e39f45ff266f08c2ac9feeff67a80a3da3422d7aa3d24500279231384df0425975033812aafd60c093413f6a0958e2c9448cb06129ac2c4ceb131492cc59b6a827fa88bd5ecace3633ed800016b3338e30c0482b0e3953dff0f737e88a21652297598bd51a3428059289e563822d57b2b38d8cfb600005accce38c,
0x5626246583094d61622f57b2b38d8cfb600005accce38c30120ac38e82d7fd19b5ec83de65abfd894828f252b4688c4631116bd51e9229c14009e44bacdf4bf0e5dc26e147d03689d50f914bb3f594ce181268282457c2bf58e2c9566a246583094d6162675898a49662cdb5413fd445eaf65671b19f6cff800005accce38c,
0x50f2d643032214722ffd563867433619a36d05fdc4c9554aa3e442ee0000b5ad507e04481f70fa0ecc43a21e10f973e444225153dff8e1466fa9a9ff4ff87c8a5d8d8cfb615f0afdfea0000b5999c718602415871dff60ee078bfd9fbe1812683d508c425d68d0a0164a27958e08b5c262297fc8a49662cdb5413fd5fac267,
0x4ae203b29fab0d3582be66daa09426a094fea7ed3de9cf4e7273535e9ae4898b2c58e2bf7fa9340302a67530bbe1f221774bb2b397a66cc3633ed9fac0000b5999c718602415bffcafa03f55f3849e4cc7a1920bf85f6bfe1938c0580c33e19d2e180007783cc8b68ecc7d03e08170b523312a9bff8d341447a58000ed4776,
0x499c9555671b19f6cef800005accce38c22413d8a9e1c780035cdffa8885f53ff980cac519e0cf925e92c5c32e08674e1453a378876a21e0cf85fc3e240b1dd2b1d96a4560dd923491e1ab22e1b68db671b39e1bc0e1a6e337209405302b61370a25b78f7e6fa3de1ff8c6e6ec360569cb33595ac55610ac2638b1c18deffb,
0x5a16dd86c0acf9610ac2638b1c18df0006c4171499c17f174b945aacce04c425f12b09554aa2da86442e877c2b38d8cfb67eb00002d66671c618089ec54f800afac70c08e55d26e0114fac7a8117d388a59147918845af4912eb84d9f4ff0117aba44ce2531232bd9664b13585ac19f226cc4ac3559ca2ea05b505fdb10ce0,
0x4fa28854430e2866a7d308b0e19ae100580199441deb9e0001f4510a88619a9f4c7270045d131480005fe4428cd4fa68861c9845a006fac4ee27614b2a5f00013d8fa265e4428fa105b0025f5a224836a9a20e32d4c601af2300e1811c9f24ec26e019c08a7d612cd3c872b2291189b862a65f39b6cdc66e44f5a7a1b98e26,
0x4216107087999ccdf0064a5a97e008f434a7258800038c30120a89ea7d1442a2190e88a24478e291323353f78e5200e69d7e2853558cc1b1dcc015a3694c2af00c15869164890af96ba91516ba5e94bf0047a1a5392c40001c618090544f53e8a21510c874451223c71489919a9fbc728116803314de3e3b61dc0000718777,
0x471466219c16b80c4a4851d845870c3923e9c02957cf262db31e470c31a565974065431718e29bd5523844dd401d8f09b85beadf16f60a64b1253129cfc372a1578060ac348b244857cb5d48a8b5d2f40001c6180905454e16d13d4fa28854430e510e88a24478e2913233580499bc230ab20001808c088864160e56010ac6,
0x438e8856e6112e0181153363f0158069e1e610487a0beb1459654b76abe2cf4029edcd84550b46d4b2a5f00007107186024151de4fa23ec35e221510c39443a21e112cbc34478e2913266219c20f4b5ccbf66832b00c4a4851d845a0166970a12b00814ab833696dc7b8abe5f59669b100000e20e30ef23ec35e0e3910c878,
0x5b5ac055628cfdf56a844de26ed70eb8319dbeb2012bc9147b469e4af547a48aa452e28814009e449ebdf77c3bc929694c5419578060ac348b244857cb5d48a8b5d2f4e14800a5752ec9620bf933959cb0658e2c95652b315a0297c8864467ffc0220049c467d2ba56646cc3633ed9f2246352c80002d66671c618089ec7d1,
0x60044634e205dd7a6fd677925382fa55e0182b0d22c91215f2d7522a2d74bd05fdfd694c70a40052ba9764b1091960c253585899d62622f57b2b399f4ae95991b30d8cfb67c8a9654be4432233ffc00016b3338e30c044f63e8871d10adcc806ab181de10b083843cca2667337c02c0dc0597933848634bfa17d8c71552302,
0x561624b58300002d63e01f80cc89ec2da27a8fa8fa23ec0e39978c0838e1f1111c6683e880736a91066516c21288e3a1ee563a9703c8421202992c760714213902c772ae665aacb836e28b37596ed5b0e575880c684c031c554bcf5b5ac0528cab1467efab54232c13bc9dd4de26ed70eb8319dbeb1e8624b12cb84e019008,
0x5fd694c70a40052ba9764b13ffc48cb06129ac2d5aeb0c133ac4c45eaf656733e95d2b323661b19f6cf9100005accce38c30113d8fa21c7442c03ce281e45732b1d65c1b71459bacb76ad872bac4063426018e2aa5e7adad602ab1467ea8465826f1376b875c18cedf58f914a61578060ac348b244857cb5d48a8b5d2f4259,
0x56646cc125bd15de4f4312cb84de0100f77c3fad298fd6133ac4c48cb0612988bd5ecace585a539c290017c8a5752ec6c67db2589ffe9c423180002d66671c618089ec7d10e3b73071d01079f0980480b105802b615a26eb36986d032100e7a1892c4d4259709869c4ba6e523140354bea590bbaf4dfacef24a72a342fa17f,
0x438f012566101c7b63dd740a6fd37ab965caae5129c0000b598089ea8e03e9181071f0117a6a22111288556019c88d46ec56c1a9c8424051db0ee0760b1020d0f9884e40b1dc898196af3d250128980a71d0ca146558a5ee19f87b831cdac7d5aa119609f34ef27753789bb5c3ae0c69a33b8073eb02eebd30be85fd9f4ae9,
0x4d8c9627ffbed800016b3338e30c044f63e8c04de7c2601202c41600ad85689bacda61b40c8403834e6e58084045e86f4512589a84b2e13780403d9f422f574899d5ae2531233fad5ecb32589ac31616b0677c05dd59cbd33663f59de494e54685f5298e14800be452ba9763632589ffe17f7db00002d66671c618089ec7d1,
0x6028ab36c22a85a36fba52c80007186024151e290e888644b228911e8851c5226507a3943f7845a02a69d7e285340006023c522891327ef08b182872301463a0685f58ac74f2278037646236d1bc0dc89eb4f409404dcdbc7a3bdf9b98dd858aac2158501226705fddf01775672f4cd98fd677905f5298e14800be452ba976,
0x57063a41b03855388a597dd0a3da34462116bd51e922a914b8a2050027912e893dc26cfa11488bd5d22671298919fd6af65a02cc9662b29592ac71626b0b5832b38d98fd64a72a34abc030561a4592242be5aea4545ae97a792404dde494c70a4005f2295d4bb1b19f6c9627ff80002d66671c618089ec1c780b297158ceb3,
0x5c2a1bb4f22780db46f023109404dcdbc3719b913d69e8709bdf9b04dd858aac21b5cac2638b1c18df016792404cabc0300beab0d224a8d4bd253122c9155ae8b5c57ce147794005df0f910bba5d97a66cc3633ed9fac95d4b13ffc00016b3338e30c044f680bab1823614408b043ccee69b337c05474c3646d8b6b1f56b87,
0x46785e119c8ce12bace06a880010543343bb153d05a81b68bc065984b815c00cfd50efd5087199e01089e5593fddea028f116bd244ba24f7c7abd9616b064e6a805412cdb5413a813f6d514ffb6219c04ce4aab85057c2bf80bbe452ba9764b13ffd59c6c67db3be000016b3338e30c041c780c2b1c33e1af1adb6c53b8358,
0x56be2f80000b685ac2dc3e91f000b854980d978d98408b5c0ae0067ea8780c8684db41af371b899ff8d0b6ec3605610ac2638b1c18df0186c41339aa2ce04aaa551c2853f15f2a09426a014ffa7bd39a2c715fc05d2c495d7ffbf59df0f914bb2b397a66cc3633ed800016b3338e30c0501a0552b14c0088244021fdc04fd5,
0x59609f34efa6f1376b875c18d3467700270dbeb1df0ace5cba5b932e99a53b0ed076643e535a9c400016b46f180db963341f438e0fa24f680e96416c004c70929b1caf01b74109004c024b12cb84dfe022f13389744a62465802c415ecb13585ac1959ca71000237910e7d116b0b70890e2e718071e0385a002caaf9c24597,
0x44d625b126bee09a01bc0d3b84df1e6f237288bdf4029256d099d5ae25d12989195ecb3158a2c4d618b0b5833be159c3d75d2a65d33499b53b336dd50a822a50b353de45c4e680002d68de1f8180c716dcd1f43704fa24f735d071e03cdd87bf2b0a038ad156c1b4cdd66e30ca06dc35eea16c4b014a22ac52f70cfc886a84,
0x55ecb13585ac19df0ace1ebae5d33499b53b0ed0766c55333a4e12daba54b700002d68de3018e2ccbc3e83e8198838f02026f8931b12dcc7bc0941bb0b085614078a1c9d080e93394e2ef8567265d8aa66749c25b574a96e56a00002d68de1f8180c716dcb6e6a3387d0dc171c1f4603eefb56c3edcdd6c200da8f75f4cfa9,
0x538c43e36da974932463250923c88c4565631928764ea653b25c12de96e4b6a4ed2749395d2ae7d736b971d9c0697a66cc3633ed9df00000b5999c7190215410cf1f2cacb0db2dc4dd6ac556c0cf86723382f20221df65de2eebeddf50c276100f75f4ca617ca2f704d625b12688ad7b6e13114bfc045e26712e894d610246,
0x4d8c1940db860196ac0514b146558a5ee19f910db08fab54232c13e69bc4ddae1d70634d19db86df589334cc29819400eb49c99441d443e22325a138c48f4b52ba0e384a14b5c0854d6a7159880002d66673e8871c9ed022285226050ae1312834b1bb0d81595ac21584c7163831be04044180fab995d0ae42381c54e3870d,
0x4fa24f73301ae888882c4100fa8fa47f341f96be04afb27da2655330999650045139a1121dd0f4d26040c49a10695984234e724dd7209390752e492663b8498ae4526c0001c69f449ee66035d11110588201f520fc66c3388121c54932ae6350acb882628d0a625fe0420000b5999c38e60b224a0fa04701c568ab60da66eb,
0x57d2aeb133ab5c4ba2535840919674b31589ac31616b067c8ae41722b92499a4dd32a99949c83a88c6a602549ab42b897f4e3123d2d4ae838e12852d63b8498c08400016b3339f4438f0275432e140005a82d516b86730262ff82a57130246db0cf074433f541109d5984234e72e412720ea5c924cc7709315c8a4dc00038d,
0x4db64564b3c085df00000b5999c9ec449415c0a4a14898142b84c4a0d2c6ec3605656b0856131c58e0c6f000071119ce1871b071a050acb6622e05700b7f812409a04b02310206b958e1fd394abb0300b3d5481b18544f8f135896c84e3ba709ab31f4029228b108c8b8ea866daa094029ce4e6c0883f41a73931b9cdcad8d,
0x4e384a14b5ab90e1a48f4b51b6c8ac967810bbe000016b33393d88924472d540a8830f9b5f5b00436cac53758cf8110ad82ef1775df6fa87dbb0a18422297cb3e9877422c530a4c526c99865003ad564651499a4e487c9c622091192d00ee81383a97b624d12dac2c4d6b135ee2c2160d0285741c7094296b5721c3491e96a,
0x400016b33393d889233819b16be05b02b5c3a6619400001c6a0f0b5702c5c1beac00033419920f0b5633881586ccdd6ac756c06b1620f971303e6df2cf91499a6559400eb07510f938cd8d0d39b943f4726575ace89526ad0ae25fd5226e756bac308c6a6022091192d10270c01b1959cd895ee2c2160d02914a2cc6050ae8,
0x42f8ac70d99bad5b0efb3010da9f22b905c8ae492629364c8264532a9396c6869cdca1fa3932bad6744a935685712fea91373ab5d618463530110604e1803632b39b12bdc5843e5a058296598a7192660eb07510f888c9687da093560c25b58589ad6270285741c7094296b5721c3491e96a36d91592ceef8814b281331021,
0x5b12bdc5842c1a05302a81740b052cb318142ba0e384a14b5ab90e1a6db22b259ddf09c6247a5a887c4464b403ac1d4ca049ba4d926702100005accce4f62248ce205ef9b4e9106084a0003023609b243341c719787d04f62d5182605c623061c08df5c3aa5663848ba64181cb27c536a9b45b78cadf36cb27cb8ed99081ac,
0x411ab85817c0b20522964ccacc604f0285741c7094296b5721c3491e96a36d91592cf02177c00002d666727b11260609d51d132c9b6cf9719e880835817c56387f4e52aec59e8a8884ec218168cf97d6f914caaac8ca2939077363434e6e50fd1c995d6b3a2549ab42b897f5edaa44dcead7586118d4c04418138600d8cace,
0x44bab0b133ac4c8824464b403ba04e0ea5f4ac2160cd8d3729b9d5aeb0c8142ba0e384a14b5ab90e1a48f4b51b6c8ac96777c118d4c102100005accce4f6819b2d43004cf21391814c29dd4ee0000c08d923013734890e255aa96ae064e13114bfc048c253585899d626be95842c180001c73e81128890baf818978d712a86,
0x48b89cd819918d4c102100005accce449223c0d0e2aae624cacb9d38f9a2ae384c5aca95564be6dc36df37482af5ad8ce354733693964171e78ed884640854fab307741807ccc0c884aa913631335944ace57b40c6060b905c8ae4926093349a24d926e9904c8a655350ca0075a4e4ca264b49899d12fe11d21f271848c253,
0x52629984ccb2815646514b424cd2720ea0000e34fa05aa3bb206905882019c20ae06a1fd394ab1c300aec5482a44d8cb3d5670a84458af66b908a44962941353e4532a9c65832c4d66244181391192d0d8d373869cdcaad758607e8e4caeb59d40a15d071c250a5ad5c870d247a5a8db64564b3bbe09526ad0ae25fd3f6a82,
0x4ca293349c83a938c25d220c09c88c9686c69b9c34e6e556bac303f4726575ace89526ad0ae25fd402cdb541152859a9ef22e27348c6a60211a73a066937126896d61626b589af71610b068142ba0e384a14b5ab90e1a48f4b51b6c8ac967810bbe20680000b5999c89233881b2b2c67833e19c8ce0bbcfa8610be98774ca9,
0x52d696a4b4259d26e93349924c5260b925c8ae402b812c0754085df0f9100005acccf0382f18ee9712a86046b0a170a9314ccaac8ca2968499a4e41d40001c69f40b5433981bb2a074239c1b48d94c6a602212bed1598c212138a8967aefb5762b60e526eb0fe86cd58e1805482a44d8cf8f81abe45720b915c92661940ab2,
0x4300ac70fe9ca55d8dcd5482a44d8cd725672f5c4962941352bd9c2703181b40dd9c229221191715869ac746336d504a014fda73939a9af4d70b2e0661fa0d39c98dce6e56c6afa4882aeb133ab5c4ba253584091a04eb3a598ac4d618b0b58340a15d0ae438e1c3538c6db254918c94248f2231158d5a939530265532097f,
0x5f26a5f52cb46845a297140097449eef859289ad626bdc5843259b1aad75a02c31b3b03865940e95d2b32538c0e54d4296598a9ac458fb866fbe984b6b0b126ac1800016b22493d838e7d1415912e07673067d27b138ef9100005ad1e065f81d40ad36cb871b000010783322d5c0e55b6b1837c09bc8ea3f13403bb95983ba,
0x54d600027b16a8cbc7d119a0fa0c143371c740f4ce49f51f193c1f58efb715beddf5026b589af716110395350a59662a677dc337df4c25b585893560c0000e211249ec1c732f1f450566c11f40cda078fc0759b46de9a43321690d0864f601570ab04c8fb75a3ad11620efb5782bbd5b073939a9bad878c4410b0844369008,
0x5c4c3322d41808cbc38c32b1960cb4dcd6f6b6fc500ddc3322210eed04079f2531c28ce0130090049626a12ca9ad4e20001f32e79760ba419916a0cb86023e88e31776bb9223c0fc1e2c22075c0f6078fb981ca9a84b6b0b14b2cc54d6a71533800038844927b071ccbc7d14159b047d103e7b0270d74cba05ce3eb1964a71,
0x5df0f9112689ad626bdc5842c199bea7864b36355af0385a02c3196503a574acc94e3039535096d616296598a9ac00016b22493d838e7d1415c108bf60a855f9170bfaacd1b2122d9c09582300000ccc82c32e1978cac65832d3735b7e3372d782f0a9f0416ac117093a4ac566922dc3ae144a63e46070a7856b80002d64f6,
0x52f830570a05f087e94c7c8c0e14f0d8d52c1b3487643c36385e02f26c600005ac9ec8ce4700cc8b506022d519787188df3320fb910c8843bb410cbf636455f9178bf8acd054122550694e70a4105104acb5334101702b805bfbedddf64d256c2b388c071d375a9614249c64e2a711768bb35d907bc36903e64440edf4cfb8,
0x5e86ce022f9b94358ac7767a9a03664643759bb15b0efb300b1653e40ad77c3e454d4cdf12dac2d4f0c966c6ab5e070b4058640e95d2b3252c1b3487643c2219b1c2f01790c01b1959cd895ee2c2160c0000b5912438e7d11c620a910c3358223179f2c66f616270821eacd5632ea5890c4061c30bd85cac762d168df12e51,
0x44b6b0b14b2cc54d6a585673626084bdc5842c1800016b22493d838e7d1225c11c2a66a556326f53ea9c34e12e99740b9c20a8f6000038c44b181608c6e522f86b1d9eac753438fa022c357d63e46070a786c6a960d9a43b21e110cd8e1780bc8600d8ca8300005ac9ec8e030116a8cbc7d1415237c6684f5302411529ce14,
0x5f230380bc060000016b1f819790543e86e5ad542e06621f60f82092fac52fc11a0884d128d93b191104752c2b39b1304265929c54d70385862f71610b0681ca9a84b6b0b14b2cc6074ae959900002d644927b071cfa304870a394608afac823411052e25d7c8b37d4f0c966c6ab5e070b4058632ca074ae959929c6072a6a,
0x55eeac2638b1c18df04a77c3e46070bdb00005ac8924f6825a709c2aac66243101870c35617b0ba09217e2209b34d8c6c752c2b39b12fcc79235a151a9914a638952ab04881d40e592cd8d53c337d4d4bdc15c2ba452c286135ab5c4b624d5842d3d680b32598aca5626b0c585ac19f2303800005ac8924f60e3c129d9ee3e,
0x5f70ef87c8a7353fea01509aa08a949ef16689344d6b135ee2c2160ca784aab381d40e2566fad015aeb0c15f0afd4d425b585b1f94290384fdc12c00016b224871d05704c4aab851f58db44b6a7909c04eb652a5d9910c7e71c2b3d3d69e829093a93b04df63a133d2c495d6858a8c4b424c116225d130dd86c0acf961ab08,
0x5c24ea04caa48123eb6e712a9e19bea6a5ee32595ae25b56aac21680b0c585ac1d60cf915ed273539e9fb4ffa80540ea1366daa0857c2bf2a527bc59ac7e50a412e0700000b5912438f04d5d5ab1d59a1b50d9919c8c86eb3762b61df6fb70f407a8e341e424a925c922c6d38a1c54bfaae619e0d9051cb2e6a7bd5de94fa6,
0x2c2c7c52b35f0aac65d4b121880c38617b0b958ec5a7c33e242f81800bc85e087e44321e10ecd9a6c6363ab39b1304c]

def c_S6 : List Nat := c_S6_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg6 : ∀ a, EntriesSat a c_B6 → EntriesSat a c_B7 :=
  autoCheckSeg_sound c_B6 13 c_S6 c_B7 (by decide +kernel)

def c_S7_0 : List Nat := [
0x4d8ef9181c29e1b1aa6b538a9a800016b47013d8fa23e81999dd91bf04f0cfab1dda49540cd1141c286da36da5d83561a80d311688b096d652ab5159ed8f3719b909c052126f933d2c495d685b22054624c116225d130dd86c0acf9610af756131c58e0c6f826b1f857ca14509a73457f04b5edbbe1f2303800005ac89304e,
0x5e00af6567413ca862c9564b7cdad8abd547338d3963591d02b2d9b433f495b7f9e66da24c526252bc929491a4896f2b785bb8225df104e123094d616267589afa5610b0664b36355af0385a02c314cecb2535a9c54c2f9381d2ba56640000b5871c9ec82b3e88fa06670505e539f558ee7061aba182f81790bc388cd9a6c6,
0x60a8abe2e83c99d0432a537aaa5cac2e672aa9c5298fc30001f4471e4f53f71f6c5ad053562a2050feabf2fe8d586723641ad0cfc0003343e88cc905833819b1f4c16c32e3e016be0a4ac773d3a19f22c3581c363400016b4700fa07c43e41c78fb905b051566102c7b63d94dfa6f572cb955ca3eb208c25928db84d910ff0,
0x529c94c48b24545982be712bee59bf0517691190dd8ad85880990d6cfba728a8193e89bf5cb2e557281647d6411855229764405e42f043c21d9344d9a6c6363ab3d662a7864b36355af0385a02c314cecb2535a9c54c2f9381d2ba566505000005ac38e4f64159f447d08df82a8c5dcacc795b1253800038f27a9530f8a2d7,
0x5c28e46291404586ec3661aa785f58ce08230964a36e136443fc1e00af656741560a0f9377c3e4609c246129ac2c4ceb135f4ac2160ca7864b36355af0385a02c314cecb2535a9c54c303a574acc800016b0e393d90567d11f4415957c5a32db3c98610317537aaa5cac2e6829b9560a842a204ab31ca8407561952d22497a,
0x60b0f4f336b4684c828012eb819c263d41d88a107bc3ba245b2d559a489246b7f94d495e8272c95652246129ac2c4ceb135f4ac2160ca7864b36355aeb405863676074ae959940e14c24d07f82bd959c0000b5871d0567d11c61958cb065a6df8e38c088de1c90e407dcbb9199c15d794a6939812ac9550513949ca99beaec,
0x47d03de1dd18987dccb5061bea091aac52eea5f92ca961497a4b1256b865c10e2e09cb0b58a2c9592cd8d56bad01618d9d81d2ba5665038533abd89a00000b5871d05638c6df8e38c083941c90e407dce397122ee466482d2d4c165e9ed1a336899045a28012e8001760bc444a20ac71838e1c90e4175ebb96b997f0bfc44b,
0x6074ae959940e1fe0af656700002d61c74159f44718dbf1c718111bc3941c90e407dce395ddaee466482d82e19bc21ef4e56319957163cc0000e3071c3941c90e4110a874443223c7145fd82dbf01d66d1b7a6800071838e1ca0e4872088543a225911e38a2ff17f20b4fc052eb41cd3c512269146c9e8c8882c0ec88263e9,
0x43681900bdc159964a71535be4609cb2559889184a6b0b133ac4d7d2b0858329e192cd8d56bad01618d9d81d2ba566503853080002d61c727b20acfa305d08dab18ceea5b56019b4c963d51d8c16a0b6d1a1320a5c50025d127b819c2703f82cbe4609cb2559889184a6b0b133ac4d7d2b0858329e192cd8d56bad01618d9d,
0x54c2a6777925560bac966c6c0e1680a7856bac31f220000b5871c9ec82b1f40e3066638e46fc17d794a695e18000ccc65c32f05c0cb065a1f7c17a0b705a68d0ec44c822d14b8a004ba24f1dd384d96b03f230337e0b90577f82c416004d057b2b615a2ace5739bacda618161e3111898a5850d28653d49c64e22ed1766bb2,
0x55aeb0c83000002d61c71f40f887c83ec1c9c18a0a305f5352b5d6190600bc05e4d8c0000b5871c9ec82b1f40e311be333830bb49b24bc55e22f0e070a7856bac32074ae959900002d61c71f7c18185ac17566ab19752c4862030e185ec2e563c17887e17c76fbe6d41a17e0bc85e088243c21db88cd9a6c6363c0e95d2b32,
0x5e1abf20748bac1da21d0d605f158ec387c8c0e1b1aad758641802f01795d4093d60c25d5858a5d6620000b5871c9ec3e81c62d547d838e13f13d05b860965e1f48f8828016a9f00fc6d7c1c32d596f444b1c8c1916a4ac95618b8459054701115d0a8a54400013d84fc4f41401de0f3827c002c18d58ec40622be46070d8d,
0x45ea2e9061aa5980cf18562991c67c98c4c5a5f925e92c5c32e0875a38b19d4139626af25a6afa5610b0681d2ba5665060530a99dde495564b3636070b4053c2b5df226cd266ab3c8826c7830c1882fd05d0bc85e0d8c4ea58600002d61c727b20ac7d038c46f8e3905a5a9832b9dd902ac373b418c3226d3568ac0048465a,
0x47188df1c7419d910297268c119e3ade14a63be166303a574acc992cd8d56bc0e1680b0c530a99d2ab05d5679b1cd8c0000b5871c9ec82b1f40e311be38e27ac198d3aa5d0a5ab1a0c826d147be6565c73d372ab989884616ed3041ee8cb51e49084774f9b2c69655c246262128edd750a0d4fe27c53ac9d54ea26d53682fa,
0x60a8e162121025598e54203ab0d2249504a7245922a2be71285f19beac71eea7060a2c3550326fd37c9bd5cb2e55728113833c1842fc1790bc1b1a0c0ef24aac17592cd8d81c2d014f0ad75863e4400016b0e393d90563e81c6237e0d106566fb8520ccf9153c3259b1aad781c2d0161895582ec18400016b0e393d90563e8,
0x5618bde00005ac38e82b1c6112d10a55127a1f68fc68e98352b19890c3861730b196aac7787418888817c0bf1b202f21787c8a9e192cd8d56bad016190602682f79a34d9d81c0a0164ade18230a5d662a67530c0e95d2b324aaa97de0103157b413959cef800005ac38e82b3e80fa07188de2a89f8ceecb55834adb1cacdad,
0x48968853f18b58fa47c402ea0b4f807dc3ea1f30f90bb91999de02e03ed836aacd112b9e0001808c0860a3040e4e0d8f4b82c19b47a83b51d8b11c7bc3ba592b6355aeb0c6cec0e95d2b3281c0975616a5f00005ac38e82b1c62ebc896885416aee4eec3ed332982e0d6f0e0db11a0dd66ec77c3e454f0c966c6ab5e070b40,
0x400016b0e393d90563e81c60cce0dc66f08a3795732ac68363c35830c17835ba2855e27b121091568eb215802c0d5e0ae0568ab4ce727033699b6159a2170e9864c32ec4e5e12f0577cbbd5de29e192cd8d56bad0161824f583097561704614bacc54bed1a6cec0e95d2b3281c0a0164a26476fa98400016b0e3a0ac718baf,
0x59c63851ac8e81596cda495b789dbe929493a4896f2b78044c1809a0bde68d3674500b254daa7513ac9fc6e4321cb2a2fa2c68bd4b242f72d90c40bac9f11972a2de1425d5858991620ad88353e6df2cde18230a5d662a67530a97dc36ef24aab259b1b0385a029e15aeb0c7c8c0e95d2b327803be2062af656741a209d05d,
0x4c4c0c3562a4b125eb825c325f8716e24837386dde4c966c6c0e168025d585a9e1f22de18230a5d662a67530c0e95d2b324aaa97de00ef856bac30d9817e818abd959d068827417400016b0e393d90563e81c60fb4c1706f7a5bd3dece66d1ea0ed476e3b11ef0ee996a444220bc3a0da6cc834950c592ac96f9b5b157aa8e,
0x4c14393838ab0c03801229d94bd57ada108005d022889c32e9b0ccdede55ccab1a0d8f0d745336a08ca5f000180871887444322591548851c513d0fc62d63e91f100ba28013f1f0111e394444a24510287d3050e187107768383fb0cdb06b1ef3469b3a2805928991620ad88353e6df2c28f5972b99bb4cb75e12ef9782dc8,
0x536a9d44eb27f190e59517d16345ea59217b96c86205d64f88cb84c8b1056c41a9f36f96562a4b125eb825c338920dce1b7793259b1b0385a00975616a7856bac31f22de18230a5d662a67530c0e95d2b324aaa97de0103157b413a0baace8343be000016b0e393d90563e81c60fb60e469b559851973c00030121e0c087c4,
0x559d0687793be1f2304e585ac95662a7864b36355aeb405863676074ae959940e20c0a61533a5560ba0000b5871c9ec82b1f40e320e664b7868edd598a5e5cd2e65730ac6838c1c1820f748378abc4f6242122ad1d642b00581abc15c0ad15699ce4e066d336c085c3a61930cbb13849eb061442ca456ab4c68d3674500b25,
0x60e70744aac175df104e5832c2d64ab315a02d3db1aad75863676074ae959940e000016b0e393d9057075712a66533099100019997988e01f8153871b074563b0f9874c387a7bd9ccda3d41db8ec47bc3ba0f732d4e3a44424f1105e1d0721322c415b106a6e43e6df2cde168d386d4bf0467800a5c50025d5ef40c49a0af6,
0x592cd8d5a0411852eb315efc18209d06283b110e0ea43c21d9b1d4f0ad758640e02f217836300002d61c727b0fa07187d11c7112d1be5ab83ba9a17780003331970fa28df32c1968cc83ed83b05d8d8aac6560296ccda64b1ea8ec60b505b68d3c00572297140097449e264818ac415ecad85671bad878c4462629614321b4,
0x47286062ff22160f0fc052eb41cce42645882b60dd84687412af8bb44c339eb0f843aac7713afade4c31519a8c5d552dad2ba3d108423d5602bc952f494e4a60b887cc4271eeab1536c33f6d62a11d94d5665827753b89bc4ddae1d70636019dbbe1f22af25a6c0e95d2b324aea9ad4e2bde12eac2c4dab131d80ee0772cb5,
0x427e00044d1818f1ad870890e460f4ac661630b958e1ac62d9b94e6645f25cafacba038667025f12b03287c8c0e15dcb4153c36355aeb0c8301b1e0c41790bc1b193700000b5871c7d038c1c71af11be60b3040fb066a77919c0e50eee4461c5153e0f2fc052dbc7cc96d1a1d8000112838c1c721d110c89a44b35c0724335,
0x4d9a3b01dc02f81b0b7b5be2df53709fe04702287cc601056a7c845422d83c0f547b4c597c88f760109d883141d887843b53c05e42f06c61dcb2d48866c764b36355aeb4058641197bf0608270a5d662280592897561624f5833676074ae959940e000016b0e3a0a87d038c3e88e388968df2d50cd4eee38a83dab00d22888,
0x60eabdf127ac184bab0b1402c9608c29759880002d61c727b0fa07187d11c7112d1bf07c37286b08beac782486ccdd6ad85880990ce4ac07a6c1e8d704032161868c783801d396d0ba0abe79331e4b6c3131c3155862aacb72a00b0654317537aaa4708f43561a4498f0fc34bd253922c91515f38960f295d4b129c57bc2a9,
0x4c1707e328b611b5503976535592ba3b90000f98cb86024150e30fa238e44b221472860b1c40e18c005ab83ea539c4af43670117cdca1ac563c12585f07b821c1e07aa3da1eec0218b29d87d641de0c50761dcb2d42f217822190f08766cd3631b1df2304e56aac1d4f0c966c6ab5d680b0c6cec0e95d2b3281c41812ba962,
0x471c874443181110a38a3050b58ecc7773bc8b7070ccbf447818872307f1ed41e18b2fac83eae6958ca5b52e0f54c963b01eeb11c772f9183a893d60cd1a6ce8a0164b0088013c0159cef88230a5d66225d585b259b1ab4065b9108d9017f83e2ef978303853c2b5d61903a574acc800016b0e393d87d038c3e88e388963ed,
0x529894b234ab1536c33f5423b29aaccb04de26ed70eb831b00cedf22a78538893d60c25d585b469b3b03a574acc8500b257b7411852eb3164b36355af0385a02c3000016b0e38cc87187d11c7112d10a3943329828b570807410f9557c6722cf2b007b8ab833603a159866708a83b54bc10b5cd2e65730a7100018087187d1,
0x438e4f61f40e30fa238e2258fb6104de53512ae851eb2e0a72b9871a71456587a070cea0670256192cd8d56bc0e1680b0c538897561704614bacc56f6b7c5bea6e1372b9900005ac38e5a81c61f448968851f69828b543351c8953e102fc0325302e0b6e9556341fde4c26418aac40604317554ab61b5a6ec605301550694e,
0x40003e632e180905438c3e88e3912c8851ca182c70c3882d5c20c7b8ab8566199de86a5e085a53929894b712c205734b995cc2b19836c1a62cbeb2100f6e83f32dc8846c80bfaf0577cf9153c25752c5075127ac19a34d9d1402c960110027802b3a0f8ef881d2ba566504614bacc44bab0b64b36355af0385a02c3000016b,
0x47245aa3311688b485a66859de470c38819c0e4488c54f8432b3587ec3e61eaee158ee3e72330e9870c397e0296c7aa64b1d80f74772f9181c29e1b1aad758640e95d2b32830421000016b0e3a0a87d038c1c721d112c8851c520b07283ec305c2160c4c42620c0e1b1aad758600002d61c71f40fb0727084210909e0fa9dd,
0x56f8b7b05682601144427d6110e100cb5842c2121050088013469e00ace83e411852e28012e893d7bebde77c3e4609cb06585ac4d64ab3153c3259b1aad75a02c31b3b03a574acca0710604aea58a0ea0000b5871c9ec3e81c61f4471c44b843a220810ab82048f70708beb5658e199c095800016a071838e35e22187143ec,
0x611244383b2ef977a6c7842ab3a0104d280134694f0c966c6ab5d680d9d83a93b16184e1583941564d04628db22210f03a574c0e16640000b5871c9ec3e81c61f4471c60b442c2207b8ab8566199de86a5e085a53929894b712c21a07eb105802b615a26ec36a2e69732b98234913558c6012f68239836c1a62ca7c9370b7d,
0x601d0843538f5580a17d0bf85dc8343e61eeab1467ef446d640e5508cb04ee26f1376b875c18cedc2af434a72531c4ace01258965c26ff057b13461103b01dcbe4609c246129ac2c4ceb135f4ac2160cc966c6ab5d6810604aea58a0eaa6b53893b161904628db22210f03a574c0e16640000b5871c9ec3e81c61f4471c60b,
0x529c94c712b3804b2e137f82bda115089823146d9110877c8c13848c253585899d626be95842c1a074ae95993259b1aad781c2d016190604aea58a0eaa6b53880002d61c727b0fa07187d11c7422c886cb5363933d59d04e64b36355af0385a02c320c00000b5871d05460430538961146722782b01620f4d13030e5860f3d,
0x47603b935390680008944150e387187d030598190e889a44b20f47285fe304221611ae1378036209d0feb84540452983dd712a7060a2c3761b39454be9bd089bbe209c246129ac2c4ceb135f4ac2160cc966c6ab5e070b4058641812ba96200005ac38e82a1f40e3e11871d0f7128201ccb50be85fc2ee5197a240e5c2af43,
0x488244321e10ecd9a6c6363ab39e0108d1e20f14bd63d50498f7558a34a6d640e5b629f34ee26f1376b875c18d21bc304614b8a004ba24f77c2c19616b25598b676074ae95994231e48ef264b29e1f223b61dca531c4a9555a025892bad8d56bac320700000b5871d0543e81c61f40c1644b8472221f80a5b7b3b610c96d1a,
0x4bfc39184842142fcdac4ee3468d8cf9b268ab3a08c29457b146ca0a4e1276384e062c88847413960eb2659889184a6b0b133ac4d7d2b085833676074ae95993c91de4c9653c3e45fd694c712a55611708c5a025892bb0756c6ab5d61903800005ac38e4f61f40e30c1708f615ab3558cba961c30bd85d04983105f82f2178,
0x5506f2477932594f0f914a61558058ac348aa44857cb5d48b25e9c4a9555a025892bad8d56bac320700000b5871d0543e81c61f40c1444b849416a0b7090684c1180006021c70e30eee7793c698290e888644d225910a7e71c50e4911e5fe848900a0f4acc336297822ab9a5cc0000c047773bc9e34c1488644d181110a7e7,
0x40006665e623807e038d84a422a08caf628dc0c5911092847c22e07104e81d2ba566508c83a80002d61c727b0fa0719093563302d7330911322c415b10716051bb1a3437f1c3ab148d2f006d8b2c13789bb5c3ae0c70637e65ac229a12de18230a5c51028012e893d7beef88272c19616b25594acc5b3b03a574acca0c108c,
0x612f03f709c0c5f2304e123094d616267589afa5610b0653c32592ba96283aac015a26d30c82c415b06eb0da3fc15ecace52c424e128d8d56bac3168103800005ac38e4f622542582ec6c55632a854b705a325b4684c8f0015c8a5c50024f1d80000388b9e5e22f017788941c60e387283921c83891772d70225c2560e8995,
0x4c0c88546f99807c43e41f50fb4cca54f84cc1d988f06281c29e1b1aad7586284e12e43b21e1b1c2f017936300002d61c73059f451be39384c416876305b68d42544c8f0014b8a004ba24f84b2c415b0ace375b0f1888c4c52c286436909377c2c19616b25598ad3db3b03a574acca128d8d56bac3168103800005ac38e4f6,
0x570cb821c5b7d1c4b09983b3e454f0c968304251b1aad75862d013fea0715f0afc4bab0b1d8b6899b6d1a6cec0e95d2b3281c0a0164af561da8ee852eb3136690ec87843f36385e02f217c3632a0a12f09800005ac38e44b415982cfa288546f8e507db09a7239185f12f5856aac1d5aeb0c509800038e3f01f713dd12c82b,
0x4c0882b4428e56138acd616b0b158cba96172b1e134f9153c4182128d8d56bac31680a07509b469b3b03a574acca070280592bd5876a3ba14bacc4d9a43b21e10fcd8e1780bc85f0d8ca8284bc26000016b0e3912d05660b3e8a2151be39484d8a3d65c69e573104dbb4ac03133d34cda0c32020f7958a40b66fa5f925e92c,
0x59b6a8284b9b18c9d09e1dd41d887843b363a9e15aeb0c81c00002d61c7225a0acc167d146f8fb472309f84dc27192cd8d56bc0e1680b0c504c25c00016b0e3912d05660b3e8a37d10b09e65baef9946c46623c189884c416203115f2303853c36355aeb0c81d2ba5664a1384b80002d61c73058e4e13a651078aac8000602,
0x46c83a219fbd5c8c2fb8723b5459c098f4ada550e2eeac24c3aa482669e147acb95cc1e938a065dd4e6eb36c1b4cdeead8569ab455b6b10581ac0163026412289084e267132f1964cfcac0082047c1fe12d4443e4592d0946c6ad0139c9d04ff8af857e539162952859a53d4f78b199c2ac34d7a44d3582cb4d73a3076ada2,
0x452426d5898a5d6623b11d90ed477509d6d1336cd9a43b21e10fcd8e1780bc85f0d8ca8284bc27800016b0e3912d05660b3e8a37c7283ed850bd5dd54461175391df12ce04acadb85d0a1354114f53de2c600023391c03f01f713dcd7444441598191be6601f10f907d43ed3328e40a9f0a08291891ac0db619e0ce1d6038f,
0x6074ae95994182128d8d56bac31681038503a84e13a6cd21d90f087e6c70bc05e42f86c6541425c00016b0e3912d05660b3e8a37c7290a27e02975a0e69e147acb95cc4136ed1898186404562902d9be97e497a4b170cb821c5b7d1c4b0a084fc1d9f22ad5583a9e192d06084a36355aeb0c5a040e13fea0715f0afca2cb32,
0x4ccb0a682d416c00038c1c721d110c8962ff0e4910a38a1c80e5111f0a565b91088886c80bfaf0577d03853c2b5d61903a574acc800016b0e3a0acfa28de1f6c29158ec4862742882f81790bc1b19f230386c6ab5d619060509aa0a12e0000b5871c89682b3059f451bf0a3566b0b5858ac65d4b0e185ec2e563c285f22a78,
0x48c26e50d3ab1c3fe7295762cf4548f687a699d47be3e723485dc87e6c82223e460c0a1315f0afdb44cdb8521bb036a6eb56c2c404c90a584e282592cf561daaa09a34d9d81d2ba5664280592bc0159d0a377c42747623ba14bacc44bab0b127ac1940f0946c6ab5d618b4081c152859a9ef84b80002d61c7225a0acc167d1,
0x5be8e258538a9167aaec253ab34e527265d72eb43fe1fa7c8abad674a7864b0af857e4642339bb0a942cd4f79bbcdd6ad8588099214ad1a6cec0e95d2b321402c9613a297598897561624f583281e12f0946c6ab5d618b4081c00002d61c7225982cbfc3324428e407286641f2c2a0b8e97c1918000fac54f853b895eb0cdf,
0x47bc45f7ac33814f04673761b9434eac78544299b44cdb509be461481b383006d4dd6ad8588099214b09c504b259eac3b55413469b3b03a574acc8500b257802b3a146ef884e8ec4774297598897561624f583281e128d8d5a040e0a942cd4f7c25d5aeb0c00005ac38e44b415982cfa254f854bda1e9a66d2020f78816cdf,
0x436a4643759bb15b0b10132429614909c7ab3469e00ace851b689d50ef87c8a9e192cd9d81d2ba60c10946c6ab5d618b4081c273d3f69ff503a8254262be15f952859a9ef28b2cc8524cdb127ac184bab0b1402c9452eb311d88ed4774a8284bc27400016b0e3912d05660b3e8c2a967a2a45763da0e54f4d25599b47a8cba,
0x54f103a574acca0c10946c6ab5d618b4081c281d426a8284bc27400016b0e3982cfa08df855b84980cea31c811a092aacd38a92ad5cc72a5972bb051eea459e9a7862a314152104c60e2ea18bab01ed06266b8bd34cda0c37d890107bcac519e102d9be97e497a4b170cb821c58ce9be8e25854aead58f0a837786cc8cf0a6,
0x422c6658570a3d65c69e573104dbb4cc32fc0d0067c33866fa5f925e92c4952e186be34119d2b5d6180000e39de06685aa225982cfa017033284450345a9856ab2c744394495a4a5250b795bc2ddc112a0166daa080004f73f98cce158c2d566ab19752c4861c30bd85cac70be05f82f217821f910487843b3669b18d8ef91,
0x577c0003331970cbc6600b819907db0af0d3ab1cdca204230c2b14d4e258568f4c3fe66339484195d8e9559e9928548ac07b419d47ce4697c8c182128d8d56bac316810384e6a7fd402a075098af857e24f58342752aaf0056742addf06ec0d99bbc36a6eb56c2c404c854a166a7be12e0000b5871c89660b3e80e4072888e,
0x570cb8219d38961584ae24f11a19744ab53c273d3f69ff66daa0857c2bf4aa919ca942cd4f78000cccbcc4700fc0cbc4f735d11108966063e80e41baa3ea3320f8dbb8ded858bda054866d59e8f795d8a6a394c2a03ff0946c6ab5d618b4081c425c4bab0b84e80002d61c7225982cbfc8851c80e5022c6641f2c2c196ebc2,
0x44c8f4d82d4271eacd1a7802b3a156404205b7d12ab0aa84e8ed47623ba77c3e454f0c966cec0e95d306084a36355aeb0c5a040e140ea095098af857e54a166a7bca2cb32149336d505097127ac184bab0b1402c9452eb3100005ac38e44b415982e164abe7931688b8231518a0c1c640bfe18bafa980cac519e0cf925e92c,
0x5874c3861cae65df0f91830425139ca07509b36c57c2bf29c8b14a942cd29fa7bc58ece1561a6bd2269ac165a6b9d18a82127ac184bab0b14bacc5a12a0984bb259b1aad781c2d016180000b5871c89660a3e88e46166ac60980440d0c66c7b40a9167aaec39542c4e3a1ee563c2c215f0ae0da9bbc3664673759bb15b0b10,
0x422cdf5337c1c5566f6e5cf0af857e25d5858a21652cb564b36355af0385a02c314130975efc18209c0000b5871c89660a3e88fb47270b41479a7965c41257307a4e28ea75639bacda66f70be2b615a2adb3632c41600b18567099048427178019c4cb267e7a5ae75bcad8535303bc2be667083047c1fe15607604b42c010b,
0x505660a3328e407da8df1f10f907d43924428e28bfc11685b9929f80e957ba428076b0b553c27fc57c2bf21f9111504f60503b4254120001f323391c03f03010fb87184f735d11110e88964159828cca3901f6a37c7c43e41f50e4910a38a2ff0458bf90b652d992de220001c61dd90e83924428458bf8d7085a9b9435c461,
0x51283ee1c613dcd7444443a22191348964159828cca3901f6a37c7c43e41f50e4910b0b9563043d10866f85ba81da12a090000f9919c8e01f818087dc38c27b9ae8888874443225905660a3328e407da8df1f10f907d43924428e28bfd0b85632e297170b6503b4254120001f323391c03f03010fb87184f735d11110e8896,
0x47203ed46f8f887c83ea19b0e1e176ac5497a4b1c4b0a020b9a9584cc100a9bf0158c9ff66d8af857e43f2222a09ec0a0784a0000cccbcc46723807e03ee27b9ae88888964159828cca3941990e407da8df1f10f907d43921c517f8bf838685d04c558c688441c2d47603b185c346940ea82684a8240003e646723807e0602,
0x5716e9556342edec0f9156aac1e0c1094503945966429266daa09662d09504c25d92cd8d56bc0e1680b0c00005ac38e8964159828cca3321c80fb51be3e21f20fa87248841c542f1f14e12850263d24091f5b73dd14f09fb4ffa80457c2bf684a82487e44454100007cc8ce4700fc0c043ee1c613dcd744444159828cca332,
0x510a3eb85f3ab1d40ea90f4125ce287155732cb851e69d687852e1790b985a05f02f217885205fdf22ad5583a9e1b3b03a574c2513a09fb4ff8af857e9ac1659459664292127ac184bab0b1402c9452eb3165ab259b1aad781c2d01618a095efc18209cda266daa0a12f0b385900002d61c7225a0acfa23ed85eae32174650,
0x11d8c29612a2645882b6159c6eb36306d42f8ef8592ad3db3b03a574acca128d8d56bac31681038503aa08a942cd4f7c25c49eb0612eac2c52eb3100005ac38e44b1ca0e4072438a]

def c_S7 : List Nat := c_S7_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg7 : ∀ a, EntriesSat a c_B7 → EntriesSat a c_B8 :=
  autoCheckSeg_sound c_B7 13 c_S7 c_B8 (by decide +kernel)

def c_S8_0 : List Nat := [
0x61830bf84242f54270b3684c2c9412c9612eac2d40f09784a36355aeb0c5a03676074ae959940e000016b0e3912d0567d11c52216184ac6098843cd1066f000225071838e4430e507203921c5045e182ac70bc85e00003e61f80fb87d03ec1f00fa96ab0c056304c0220686336000112838c1c722187283901c90e282270bf,
0x55b0ac6375b0b8366ac70be05e42f06c65673c021850c177c3e45b3b03a574acca0c1094503aa0849eb0612eac2da12a0964b36355af0385a02c321670b284242f542709700005ac38e44b4159f447150c37a9bd61ee83b574a992cc950be7c8a9e139a9ff66d8af857e24f5830a5d66243f22232d57bf0608272a09ec0ac0,
0x48c2e25372b78835c15708b1aa4cdeab35cf28059b6a8215f0afc4bab0b14bacc596b0b264b36355af0385a02c314130975efc18209c95586200002d61c7225a0ac7da393862c3002f86c65673c01a34c2f861c2f5df0f916c6ab5d618d9d81d2ba5665038830284d5050971402c9400016b0e3912d0567d18620991620d1b,
0x5d2aac07ba430617ef607b827fd40e2be15fb4254129550000f98cb860244a0e309ee8863051f4072438a442c31cc94e955603dd21830bf7b04315ee0d1a7802b38d8c17e77c3e454f0d9d81d2ba56650944ffa81c57c2bf12eac2c500b25684c2c941309764b36355af0385a02c312ab0c400005ac38e44b4158fb618ccdf,
0x5a34c2f8644319df0f916c6ab5d618d9d81d2ba5665038830284d5050971402c9400016b0e3912d0570c97ba3d8158cc386172b1c2f81790bc1b1959cf00863bbe1f22a786cec0e95d2b3283042513fea075410af857e25d585b426164a0964b36355af0385a02c312ab0c4842431942709700005ac38e44b4158e2a19064a,
0x5782ef856aac1d4f0c966cec0e95d2b3284a281d412a8229fa7bc58e24f58309756162805928a5d6629544aab381d40e254b12d0057c2bf4aec325b1aad758640e13f709700005ac38e44b1f6c32c2166677e0220e16a3d53258ec07ba3b90000e3071c7763b321d112c82a1ca20b110a38a1c9182e1950c00be1b1959cf00,
0x61990cb1d80ee61920000b5871c89660b1c543382290c1337800112838c3bc0e3910c3921ca0e2822f0cd563b129890c4d624be46070d8d56bac320c0a1384b80002d61c71f60e56198acc5c5104876a3b21d8ba54d3c64b3252b021830bf859c329ea0d1a7802b3851e6c7597110d5cc4618579c50dca6e00f406b833ec4e,
0x400016b0e3912e1a10c00be1b1959cf0068d30bddf0f916c6ab5d618d9d81d2ba5665038830284d5050971402c961960000b5871c89638b867b0b159aac65d4b0e185d0c00be10fc88643c21d9b34d8c6c75673c0216b0cd77c3e454f0d9d81d2ba566506084a36355aeb0c5a040e139aa07541093d60c25d585c211427097,
0x448cb405992cc5654b295932c4d618b0b5833e4607104e00005ac38f0d1604ab15a76acc5c53095814c0f1da8ec8762e953259929580f6085fbc0216708a867433619f0cc842432dc24955490247d6dce254b1257619225d77c2c2d92cd9d81d2ba56650946c6ab5d618b4081c27353f69ff500a81d412a135410af857f097,
0x42db0d64fbc34c00065f86aa7da1a60001f4c351910be84f5b84da170d26ec3605584c7163831be1a304e81c3be000016b869b6093a69541418929610b2b000072c88f0d2863c1c5a350ab268ab395ed0317543e819c028412c942ca0a4ec709b2221a029266daa0941309784a367592d03a6c6a9e17d2ae9133ab5c4a6b08,
0x54f0a7756bac321ab0d4869800038e44b1c5199d10a3ed305a0ae1b2fcc21c8fb87a63de36219f0cca66d53ba9e14c0a7600023810e888643d2248c1682b40f1f402270d86c81c480008d26df0fb42e30d77b333803401ae36e9b995aab0753ba9e15aeb0c5eea9814ec25d585af040001c722591107da6061c81f449ee3ea,
0x61ab0d3000071c89638a333a2147da60b86d2bb0e5cb3d2590a91ed10cd7b3c360408d721dbc359eac1f01dab36d5049cd7cdb7d1bc23ba84e299d4c224f58309b562627958e0ae569f04614bacc54beff01170680dbaad55838700de6ada58a07c8e3cae95993bc99c01ae3732b061ae48f1442ca55cab2a53029d84bab0b,
0x5de4ce053029d94f0a7786ac3500008e04432250c0838a4429f48f807c63f1182872482b86dc20d1083d56d8b6107ba3776d640e53b837570abd0c57ea5b546a53857c64b1d838507729624aec36449eb068230a5d662a5f0e71bfd5beb1d779338035c6e6560c35c91e288594ab95654a6053b0975616a7853bab5d6190d4,
0x44569624aec36e0e30da77933803e41c00f0068035c71e3799c3cdba6e6560c35d5aab0756d2c515cab2a574acc94eea7856bac317be27958e29da08c297598a9804bab0b2478a21652a5f22308ba1a90d5869800038e44b1c5199d10a3ed86e2b15ed892f4962e19704d7170a3e7db44ea8863b36d504de17cda99d4c2a5f,
0x510a3ec4158e4cc167d186f07c0e3cf587180f78cd6ac0336045c8bece0574acc94ee297598b1994a844f22b093d60cad5583a9548b246212eac2d5aeb0c52b11b08de26d589ab69628ba166d99441de43f5413e4c88d0d386a43540001c7225999d10a82b1c9982cfa254f86eb856072f4315f87d151a94e15f32d5c28443,
0x56262b95a7a9da08c297598a9804bab0b52fa9854cf0d586a000038e44b333a2147d882b1c9982e1be71e56087c111eac766791859bee1486eb68887e2be66daa0857ef93574acc94eea7853029d98cca54227915849eb0656aac1d4aa4592310975616ad758629588d846f136ac4d5b4b14223434e1a90d5000071c896667,
0x54cf0d486a80011c06bc443181110adcb1f620ac724d7127b4385ace46166fb851bc4cdb541055dc36de1354a7593a6958559c1c61beb9e53ba9e15aeb0c1442ca54ed04614bacc54c046212eac2d4bea61533c34e1a90d5000071c8966674428fb10563938704361ecedf46f08edd2ab0de1dd29dd4f0ad7586093d60c26d,
0x4774ae959929dd4f0bde13cac718cca54227915849eb0656aac1d4aa4592312b5d618a5623611bc4dab1356d2c514be44684e411852eb3153029d84bab0b87043721a70d486a800038e44b1c5199d10a82b305c38ce3cac10f8223e1a60004781e24cc03eb8712a59e14e156f0bbc876e44178dbe4d4eea7853029d94bea61,
0x561827958e29da08c297598a9808c425d585a97c88d0dc000071c89638a333a2150570e6779386de36a7753c29814ed0d486a80011c0886442a0acaa04f6872b59c8c2b0b586434c0001c73013730c1482d87229a9c28f5866fb33d7946e00d0ab1e1c43d33318419d2a64a56042fdeac3b521fc33457ccdb541273457f0e1,
0x41e0651077a97d4b8b9e3258ee529ce14873c1194eea6053c25752c4a7686a43540008e0443225910a82a3058e189ec3933e8c3a2008f9b6ab33812b49555b5297e1ab0d40002218c0888527b0e4ca9f0e7325ab0076b0bf7ac3e221c4e1421fc33457ccdb541273457f0e56e4337d4d50e4871c382138ae959929dd4f0ad7,
0x44f2b1c1402c954ed04614bacc54c025d585a97e1ab0d4000071c896885305b5c09ec3922a7c3a9e1a3641ad8e5470ef676d8b6b07263831b00d60c9ee150773c921d0a8d4a63851de50e753ba9e14ed046530297d2ba96252d992c7603b986a43540008e043a221912c38a442a0a8c164f61c9c3a5e861177d619b2106ac0,
0x4500b2553b411852eb315300975616a5f4aea5887730d486a800038e44b1c5221505460b27b43b1c2b08383c29707aa3dd80440094eea7853b41194c0a5f52d992c7603b986a43540008e043a221912889a44b221505460b27b0e485b45503031f461d70781ed0f558b23dd8043e6e004d564ad25556d4a7756bac3049eb06,
0x457f0ec3258ee55d2b3253ba9e0500b2553b319a08c297598a9814a844f22b093d60cad5583a9548b246212eac2d5aeb0c52b11b08de26d589ab69628a5f86e25752c4443873111a1a70d486a800038e44b1c5199d10a60b876c305110d846d640e5c2af248758ed951a94c70a3bca1d50e953ba9e15aeb0c127ac184f2b1c,
0x452eb3153029d84bab0b86a43540001c72258e2871c3ec2d41828aa066246f96a89ec3922a7c3bde4894c70ab851de4f6e873a9dd4f0a6053b297e1a90d5000238110c6044428cc8b5060a2a816a89ec3938772b00d248890a04328b67008036b33c770e12563a5f12aa92048fadba1c4e1421f94fc57ccdb54127ed3de2c7,
0x489638a333a2161e23dc55c2b31110a5e5cd2e65730ac67a1b06d834a834a72531c2ae1477943be1dca7753c2b5d618a5f684c11852eb3153029d84bab0b86a43540001c72258e2910a3ec19916a0c14550331237cb544f6878421958d02660db0698b29b85be2dec71e38a12cb855c40ea06702da94eead75862f79a13046,
0x4c94ac085fc305ec0f6e7093e212aa92048fadb9c282be54127fd3f62bf87840e43e86ca38f38c1792dc865ac391a130ed22188ad2c495d873437045c44652faba5664a7753c2f7c4f2b1c53b319a08c297598a9814a844f22b093d60cad5583a9548b246212eac2d5aeb0c52b11b08de26d589ab696290d386a43540001c7,
0x56de31e643be6dc2ade17792555f58ad5583ab95654ae959929dd4f0a766332b5d61904614bacc54c025d585a9854ce444869c3521aa0000e3912db7cddc1f00f887c8dca46f93d905638e87a3644e2400046936f87d61718799b2d52217e00037291be7d03310fb61e4c0969dab15598b8a612b02981e3b51d90ec5d2a64b,
0x55aab0752a91648c425d585ab5d618a5623611bc4dab1356d2c5159caf6869c3521aa0000e3912cccedca5d713d90570f6563c35db22712560b33dce0ae559529dd5aeb0c86a434c0001c71f836f87c03e21f2199071e82d87abb78310bf266b8c7c2f81de0cf4388d9670f36eaeed5830f3563c3c999ee1224f372136a9b4,
0x560eae559529dd4f0ad758629da08c297598a9804bab0b2478a21652a7186a43561a60000e3912ccce4f619916a071c60b3e884447db0f77dbbe9836e1c10d11bb4de66dd7182f2596ac226148f754d50f556c2c404c846a078bee937a0eb87a1110458a775efa9d98cd046530123c510b292508a5d662a54227915849eb06,
0x55969d84dc2df16f638f1c53eb1c40ea06ab2b95654a77633411852eb315300975616a5522cab5d618962538910a1a90d386a800038e44b6e60f807c8dca46f93d905438e3e88fb0a9f0f856c1bb56201b613211a9e7a6726028f9958a33f54232c13789bb5c3ae0c676fac7a1a539298e14670068035c6dd3732b061aead5,
0x55aeb0c8230a5d662a602310975616a54227915849eb0656aac1d4ac46c23789b5626ada58a2b395ec95d4b10ee61ec22d222c3521ab0d3000071c89666744213d871c60b1c99f461f50c00c006b0d96c6a71829dd4aa45986a434c0008e01f837307c03e46e5237d0546621f61de4cc082c87cc3003001de3659c3c708e30,
0x54c025d585ab5d6190f186a43561a60000e3912c71466727b0e38c163ed87e43e61e44771bbb6c53b837570a9101e48a8d541a531c28ef24aaa9dd4f095d4b143521aa0004700e30c043f03023731bb43e01f237291be4f64150e38fa10fb7d627713b10f92202a0d298e1487c43dd5808893268ee08840ef53ba9e14ecc66,
0x47d90fe7d627713b10d486a8000c084f61c71f4505b0fd4442b01f806a71ea90687badac81ca771f58f431db2539298e1467006b8dccd07560c3de1aeae559529dd4f048f1442ca52ba9621d80ee61f50fb87b2b395ec22d222a9588d846f136ac4d5b4b1452a113c8ac24f5832b5560e47a13cac708c504614bacc58cca76,
0x560ea5522c91884bab0b56bac314ac46c23789b5626ada58a2b395ec95d4b143d845a445878c3521ab0d3000071c89638a33393d871d0ff7e18831c290c087c29e14ec95d4b11cc95dcb410c01b2dc610fd8230a5d662a6022129548b2c6612eac2d4eead758643521ab0d3000071c896dcc1f00f91b948df27b20a871c7d1,
0x5618a5623611bc4dab1356d2c5088aace57b08b61e30d4869c3540001c72258e28cce4f6880c3d48c2a5522cab5d6190d3000071c7e0dcc6df0f807c838f416c40196a4a014b40e5f58f434a738519c01ae87e43f83006cb37338c21fa44287da9dd4f0bdf53b319a08ca6023d09e56384a114bacc54a844f22b093d60cad5,
0x61aead5583ab69628ae559529dd4f0ad758629814ec9fb4ffb36d5042be15fc34c0001c744336f9b948df27b8fb62041ae63543e49183db204ab307bb100203910150694e4a63851ca29bf4deae5972ab9487fa5892bb0f653ba9e14ecc668230a5d662a602478a21652a54227915849eb0656aac1d4aa4592310975616ad7,
0x535c9ef5e4ab1e204ace57b08b488b0f12478a21652a7752a91648c4a54227915849eb0656aac1d4ac46c23789b5626ada58a31984bab0b56bac321c449d66daa0a2024a114bacc55d2b32869c3521aa0000e3912c714667305a0ae206ac57b624bd258b865c135c5c28f9f6703aa1b441c00d006ba1e46f336e9b99784ac1,
0x48c28917182b054eea5522caf261a70d400023807e0dcc1f00f907de16c8821bb55b01b75883edc4c846a636bf446926337d33aa873434b7dc0ba83821fc0d13d5e14ece04aca55d2aab6e1741bcce4e6dd70a38c2010cdf5350ed599e3ba2222bad674a785eea9da08ca6015f0afca7a2c614914e0034ac34d7a44d3582cb,
0x471c7891ca0e482271066360fb4824de508a3aa876a64e1d8af754ed04614bacc54c01b03730600d9710452b11b08de26d589ab69628a54227915849eb0656aac1c8c4c6612eac2d5aeb0c5672bd845a4451c7c3561a60000e3912ccce8843bc0e38eec77a22219807d43ef3050b70faa7d33f216bc22c5522d31f1dae3105,
0x458c2bf880ab395ec22d222c3c54aca5552a11b08b244f250923c8de46222b2b5560eada58a2b95654ae95992bcd6a0a7753c2f7449eb06136ac4c4f2b1c1442ca54ecc6656bac3208c297598a9804bab0b86a434e1aa0000e3912c71466788437957320003011810c141163040e4620e15685f9a994c0000443225112c38a,
0x55aeb0c574acca1a60000e39f8cfa43ed884854d58c6a57c5105dd55107560441877110563697f54dc33c19c8d91c242ea173c335a9ef5775033812b292048fadb85d0ea8838b852206fcc6fac0219bea6a0c008883821e20d106c0d967423799c3cdba6e68822b1e2050e224e8a48a7a2be66daa0940ea014ffa7ed3de9cd,
0x53ad1094ea43521a70d5000071c8966663ed1820fc65512d70f807dc3e48862b1d882c4586a00007cc3f03330fb07c03ee1f20e4e2167120f0bb49786ac7620311552ca5652a910487843b56d2c515cab2a53ba9e17bcc6612eac2d5aeb0c86ac3521a60000e3912cccc7d0304154503c5ae1f6372e214ac13749c7835a1f2,
0x505660b8872eb8dc0cd50cdc43199ea5422210ea21510978537213a8df470abe6dbc2ef21dba555f2cfac56aac1d4eea7856bac317be26d589a9da08c297598a9804bab0b530a99e1a70d486a800038e44b33313d9056d711c744361e6ac7560a954e3e46524592788d0a96885ab95654ae959929dd7bcc6612eac2d5aeb0c,
0x54f0a766332b5d61904614bacc54c025d585a9854cf0d4869c3540001c722593d905660a1c7443d58e1d76d405f4d9a70a374ab3950694c560abd9be8e7020188b48163dd348b0dd86cc35728a97d3e89bf4de84fa21a3ba571ac994eea781402c954ecc6656bac3208c297598a9804bab0b86a434e1aa0000e3912cccc4f6,
0x5662a6012eac2d728b955cb26fd3e8e51869c3540001c72259998c1438f1f6c445506da8374b7e1582d677382b5d618a768230a5d662a6012eac2e1a60000e3912cc1438f1f6a0b6220ac70f0c3cce24a55560a9594a843b37391688b048d2224391acf1096e42751be8e157cdb785de49557d62b5560eada58a2b95654a77,
0x561904614bacc54c025d585c3561a90d3000071c89666627b20ae226ac70c0877529c6cd38937e1582d677382c2d5cab2a53ba9d98ccad758643521a70d5000071d10c82b3050e3c7c03e21f2237c7d882d8891c3d5821e0380902439aacc6cf101d29ce2566fa9aa220b4056fac755cab2a13cac714ecc6656bac3208c297,
0x49e9115712b7852ab0fd4ee2761680c6656bac3208c297598a9804bab0b4aea58a2270d586a000038e44b33313d871c82d88a417958e4a60d61ca18d4e30650917c7b6acc22e901d50694e712b8c99bea6a889444559c22c57b391845ac3761b30d5ca2a5f4dfa6f572cb955ca443e21cb40575ace94eea785efa9d98ccad7,
0x61a70d5000071c89666627b0e391083ed88bc0e5f364a07a1c2bc3e41ae86b9c78e3e6e63882b95654ae959929e15aeb0c5e0c3561a80000e39810ccc4f619916a071c3ed3b50b682db1166352f0835c712670077dc4adf55a02b9565495d4b12f054a8bbc56aac1d4aabbd56bac321a90d3000071c7e066641520b11083ed,
0x561695d4b1444e228ace57b08b622f0d4869c3540001c722599989ec38e44235c09e9119563c1783f419925306b0dd21a72439c9cdba7283731c415aab07572aca95d6b3a53ba9e15aeb0c86a43540001c71f819987d87790b6c461b506e9560c459ad0a834c4253a22ac6656bac3208c297598a9804bab0b4aea58a227114,
0x5586912541a5e922c9155ae8b4057d11988b8ee61d8ada58a2b75632a776330975616ad7586444e22910886a434e1aa0000e3912c7144f61c7182e23448b5f5c3ce216ac70dd86bc3501a637b1ba5583118813316471efac1dc08a9c40ea06ab25556d4e256faad015b4b14572aca94eebde6332b5d61904614bacc54c025d,
0x623910886a434e1aa0000e3912c7144f61c7153e23ada8374ab0622ca834a73895de511b5a029dd4f0a766332b5d61904614bacc54c025d585a5752c5113869c3540001c722599989ec38e1f6c4715826e637006b833ece04aa2b5560ead7586434c0001c71f6953e236ac70dd86bc3501a60e39bf0dec6e92a82b0404f118,
0x457ce2588ec472228b4056d2c515bab1953bb1984bab0b56bac312ba962889c4221a90d386a800038e44b1c513d871d11e879ab1c916bc984330e9870c39560ab1a23008e60db0698b29b85beadf16f608a7d609660e2d5667025612aaae559529dd7bc288594b1995aeb0c4b1444e0111148230a5d662a6053b097561711a,
0x623c9624aec44d5beb1d572aca94ee27958e0aa5680a766332b5d61904614bacc54c025d585c4221a90d386a800038e44b1c513da240da8374ab05ce03dd888ab5d61904614bacc54c025d585a6f61a60000e3912cccc38f3bc8fb623eac70dd86bc3501a60e39bf0dec6e92a82b0404f118561a44950697a48b24556ba2d0,
0x57830d5000071cccc3ed41685b6244e2566fa9a9680ad7586000038e3f033313d0a9c82c890bc9957ca6f2e816d9c2c32a18baaa5cac2e672ac15084842a204ab307f21cf5638774e02712560c46223ee54203ab0d224fc3541a54129c94c48b245457ce2535b1a1586ec3661ab945414a064fa26fd37cb965caae502c8133,
0x51407213701d00e24ac1891096e242df488db139782b4056aac1d5cab2a574acc95e4b4d53ba9e17be27958e29d98ccad7586411852eb3153009756171084e6a7413f69fd4ffa80540ecdb5410af857e57101dab0d35e9134d60b2d35c9ef89043521ab0d3000071c89638a1f6c48e15e46186b9b9ce20ae559529e15aeb0c,
0x43e01fa0cc9298dd21a72439c78e4e6dd3941b98e20ad5583ab95654ae95992bad674a7753c2b5d6190d486a800038e3f03331e247d816d8920134b1cd716ec8c74b7a1e938d2b9965c28f34f104d9865f81ad8d00670ac04bf258525e92c4952e186be3571a08cea20d0cd712aaf996ccb56f129d091a1f10cf88783c30d7,
0x4b540bc416953da2d126310b1b470cb846610305702b807a63d59c0c6cd0c0af7452e9cf5008a49662ca345086bd2b0d514ff89659c0df40f0ab1c3569cd0dd9bd95b4b140d306a0dd2712560c492246cdb54144218ccae5595298057c2bf89029e14eead758629d84bab0b869c3561a80000e3912c714606415c49558f05e,
0x619ae061daae9d7426cd892860603312612cb381be81a10d7a2843c2ac70dd86ac3501a63701c48dec6e9560c49224629215f336d504a07500a7fd39a2bf8904421662ad5583ab69628ae559529dd4f024f58309e5638a6053b31984bab0b56bac321a90d386a800038e44b1c5449d984b815c00cfd50e9556a88000ef0334,
0x40001c722593d8ef112965a928052d02b70a860184ec1c0bfc3de1fca71535c3ed2c495d52b29521ec46c227911494247a23791888acad5583ab69628bdf127ac184dab136332b5d618d0f07d03e5564650074c11852eb3153029d84bab0b5672bd845ad1a89389e5638280592c3521ab0d3000071c8964f6333c4a216a3b0,
0x4d9a6e03a01ba55831184e544a6239114617b0c2250ad5583abc969aa776330975616ad758603e81f2ace57b08b5a34ae159189f0d1a139687c49c4f2b1c1402c961a90d386a800038e44b27b44a9c2ad565b538958b2a835a0319a08c297598a5752c51136e444522500fa07cc49d4c0a7612eac2d4f0a7756bac321a90d5,
0x5654ae95992bcd6a0a7753c093d60c26d5898a21652297598a9814ecc6612eac2d5aeb0c5672bd845ad1a5732cb851e69d0a5abb167a2a4357857da1f12713cac70500b254fda7fd9b6a8215f0afca7a9ef16344aa1a90d386a800038e44b333c4ad58602b01515559b4abd6d0a52d28e1d40bea27c43819d56386bc350706,
0x624e27958e0a0164b04614bacc54c0a7612eac2d3fea0166daa0857c2bf89544ae1ab0d3000071c8963ed8963ac1eaed5175033812b2e147dc3f319bea6a10307a83002220e087883441b03971c60d967423799c3cdba6e68822b1e1c4a5652aa95220449d236116489e4b224c911494248f23791888acad5583ab69628ae5,
0x4e246e9560c492258c2f61844ac57ccdb54128053fe9cd15fc4a959caf6116b46a24ec6653b298050027912eac2d638b2556aac1d5cab2a53ba9e15aeb0c86a434e1aa0000e3912e25a6334bf0e65c4a41f6f133003e289086b9c85583122890c46d680ae55952ba5664a786332b5d6186ac6878a7967215b55919401d2d1a,
0x435b0d7374ab0625eae559529dd4f0ad7586446e1a60000e393d8cce3ed27a44c1c28cdf53544ba08ceca77929d94c01f22319288e3c6e738faba5664a7753c2b5d61911b000071c9ec6671f693d02db12f7cdb9c13b10d586a00011c04f60b69f885b45aa30220b625d12680cb7d03021a10d7a2843c2ac70d586a0d9a6e0,
0x46eaf9b59889184a6b0b133ac4d7d2b0858344b5314a837f5a5308f67000d01b755aab070e71bfd5beb1d7a186b8dcc94e4c640222621f238f35a22370462511c7d5d2b324c8918cdcead7586264e2610d586a000038e4f63338fb471416d1c744ca25c9dc00023809ec2da0b69f88c0882d898b69dd949e64f125bd2d448f,
0x30c144422255806722351a9c7703da72c90687cc3b91eebcf596ae135fe3015b621f42500a58a32ac51bbc0e5960a614de26ed70eb83]

def c_S8 : List Nat := c_S8_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg8 : ∀ a, EntriesSat a c_B8 → EntriesSat a c_B9 :=
  autoCheckSeg_sound c_B8 13 c_S8 c_B9 (by decide +kernel)

def c_S9_0 : List Nat := [
0x44a6b0b56bac304ceb1356fac755c6b26574acc97d2b0858344b61ab0d4000071c9ec6671f6c4d53cc48f6d4435cdd2ac156bac315cab2a869800038e6671f69de42d9134566101c7ba3db4dfa6f572cb955ca44ca2630460f9128835c71e38f9b995aeb0c574acc929c9914c9b5a226111b000071c9ec6671f68e282db133,
0x5aacce04aaac2c48cbe95842c1a25b0d486a800038e4f6302153e26c46a3393965e7a3e6709aff180adb165a87d052c5195628ddc931039658277d3789bb5c3ae0c6ea4997cd9a741f4f43687a70c2960f90f9073834047b24286ba26671e37f9b74e0070937344d1fd6d68541a64d31898a4a7253226111b59889195aab07,
0x488a17c7b388a152cace7098f6ccdaaf6785275093ca9528b8f7958f03170ac4c61c81b087e896d3b0246129ac2c4ceb135f4ac2160d12d89a869c3326dd56aac1c3f4727575ace97a66e93733bc9d951368231288e3eae959929814ec463373a9e14eead758643521aa0000e393d8cce16d27a0e3905b13777e3eb04b2e51,
0x557cf262e831e4b6c3a71c30c55596a6f1950c5d55263c1c23c918f09f24dc2df56f8b7b06c253129c98c7e1b9515869164890af96ba91500015385b44f542416a866b13a89bb9c2270a7689b41194c0463373ab5d6184a238faba56640000e393d8cce16d27a44e5c28cdf53529dd4f00004700e30c0454e27a20b22706cb,
0x4812acc35b101c7ba9f44dfa6f937ab965caae502c8e1589d40e43e820e0d82b1dca81ac561a449f86a8d541a6292a094e4a6245922ab5d15f44e5de513682329d94c0bd30fd06649764632511ba434e71e3991c9cdba7333739c7cdccad5583aba5664aeb59d2bb9682a7753c2b5d61913586a43540001c727b199c2db13b,
0x4dd2ad758606ecdecac156d2c5226c9d84ee13355ed03112dac2e25b0fd89e44ee26b0d486ac34c0001c727b199c71c602416a21a27aac7879c41091e4624f327915cab2a53bb63834c1a8374ab5d6181bb37b2b055b4b1486a434c0001c73338fb02d860589e2af8ba05b679329bdc2c32a18baaa5cac2e672ac15084842a,
0x43c2f9b6fa3bc848c253133ac4d7d2b0858329dd4f0d8e3892b956541a60d41ba55aeb0c0dd9bd9582ada58a44d93b09dc266abda06225b585c4b61fb13c89dc4d61a90d5869800038e4f633393d071c6024168e3227c249709867552aac77cdc411de446253009184a6267589afa5610b0653ba9e1b1c6e056aac1c34c1a8,
0x43506e956bac303766f6560ab6962913689e44ee26b0d4869800038e4f633393d071c6028a0327d9470f324791592d496789f11688c713d366ab395ed03187e896d616ad5583ab9565512d72306a03766f656d2c5034c6e9560b6394eead758644f227713586a434c0001c727b199c9e838e30120b627e2570d5b84d58ea95,
0x53b41e156386752971404f125bc91f14189b44f03761a80d31b80e246f6374ab05b1d13b89aab5560eada58a2b95654a7756bac321ab0d4869800038e4f6333c50891c8910f0ab1e1e6a773892b956541a60d41ba55aeb0c0dd9bd95b4b1486a000038e3ec1f805c5b7d141247c3cd2d4ac789c06be27eae559529ddb1c1a6,
0x4dba7283739c7cdcc71056aac1d5cab2a574abad674ef289b4118a36c88896acca128c9663f4509680a7853bab5d6190d586a000038e4f60b6c5115984071ed8f7537e9bd5cb2e557291164a744859bea6a0d74489de5136823146d91112d599425192cc7e8a12d014f0a773732b5d6190d5000071c9ec16d1f6c50dbc29de,
0x558314486ac3521a60000e393d89e9146205b2d537e25b2751235c2b1386fa3b293a8bc962caa0c35a89086bb6a1616ae559513b1de5136823146d91112d599425192cc7e8a12d014f0a77374ab06288ad758643521ab0d3000071c9ec3ed8a2ab3493c461898c4e1776a83563c462286ed20fd066494c6e90d3921c90c727,
0x5628ae35932b95654ae95992fa5610b0653bab5d61912d86ac3521a60000e393da28e2947cdb84d37e249205867596aac712d93a93b048d0f0c4e1be8eca59889184a6b0b133ac4d7d2b085833bca26d04628db22225ab3284a3259680a7853b9c495cab2a3702b5560e1a60d41ba55aeb0c0dd9bd95b4b148a0c5158fd142,
0x55d2b325f4ac2160ca7753c2b5d61912d4e6a7ed40e2be15f8a499b6a828a3acc62360000e3999c7da16d8a410695986a52038f6d3e89bf4deae5972ab940aa8965bc2f274ef27683e61d70f0ab1c33aa834a7252e28d1450dd86a034c7213701c48e146f6374ab06289136823146e128c9664431fa284b0b5a02b5560eada,
0x4524cdb541451d6630d3000071ccce3ed8a4852219a69b7b43d9deacd1a2591114e5d0f25762b39b9a20457b35ca062ea81ed8f64cdafa05eb8f79c270e412dc4e1be8a765302f083e41c00d011ec90a46325106ba1ae49038f1bccdba7003849b9ce3e6e638809195aab07129ac2c4ceb1356d2c515beb1d571ac995cab2a,
0x561712d86a000038e6670b6981871482b8a5ab00cd888908b992e1943b97ac281d50453f4f78b1e010a091ee0f759c113815f0afe28ea6053b2b5d6180000e3a258cc088643a0fa905860b3030e2910b14a12dc4e1c2696f4b5096491e1ad86b9ba558314888d89184a6b0b56bac304ceb13572aca97d2b0858344b457c2bf,
0x5d543646a7be99eaefb84e6a7fd40253d4f78b18a2c4903882b956544a224e9c7c3441c1379ab69628a6a66fc021412b6e4aaa5645d42e870989659c11380d82b1c3e071e574acc94ee1a70cc9b755aab070fd1c9d5d6b3a5e99ba62926e615f0afd4c0a762319b9d5aeb0c149336d505147598afa5610267589891960c253,
0x45d0a828a3800038e6601f520b0a9e6061c820ae29a6cb7c786022964458a544b494449d38f915cdbc25967044e03602be15fa9814ec463373ac2c82e4190fa2b1c3e0a770d38664dbaad558387e8e4eaeb59d2f4cdd26e656bac3229271e574acc99b6a828a3c3500001c733385b4c1638a8a631a1f6e46a636bf44bfa33c,
0x488a0ff68d03f629841720cc4b4a729ef1629274e3e485384ab8d64c47b3802b7d63a1f412cb3822701b056387c0e3cae9599336d504a770d38664dbaad558387e8e4eaeb59d2f4cdd31493730af857f14753029d88c66e756bac316170d4000071ccce16d305c539d54f5729ea7bc58c5165990a499b6b315b725659c02ea,
0x60e314e4ac44e0360ac70f81c795d2b3266daa094ee1a70cc9b755aab070fd1c9d5d6b3a5e99ba62926e615f0afd4c0a098a39240e20ae559529d88c66e756bac321a80000e3999c2da38a8a82b19f141537b01a9573a4174ffa80540ecdb54100009ee8961c60cc8b5039416b982872438a08b0444c0f14f365be3c30114d,
0x5654ae95992bad674be95842c194eead758644b53f69ff5048af857e54a4f78b34524cdb541451d66314986a000038e6670b6c5446c8d3b1b0b02981efb174abd80c94f882229b2df1e1808a5c53d5810cd88344b539a9ff500a81ca2c292598928893a71f23d9c015beb1d535337e01095570924816dc91f4fd89659c0b0b,
0x55983ed5c799e8ca0c27610343da34b8e5c684941d3150838c539c26a6e12c93a1c2457a173b5459c09584aba55524091f48f2db85d100889c29a83821a20d82f2558ea765302f4c3e01fa0cc91ec90a4702319ba434e49038f1bcce4e6dd3801c24de86e73731c4048cad5583894d616267589ab69628adf58eab8d64cae5,
0x438e54f8aa4486237122892336d5042be15fc51d8fd15286a800038e16d8a9b381f04df414311883c31044b7a5a958e48f0dd86ac3501a68a09c48dec6e9560b63a2a3149594ab69628ae55952fa5610b0653ba9e15aeb0c4e6b36d5042be15fc51e1a90d3000071cccf1526343edc8d4d626b00ce0ce4de91b20cfc7c8beb,
0x58fd1521490af99b6a824e68afe28f12d53c29dd7d2ae556d099d5ae2535840919680b315952c51626b0c585ac1a1a90d386a800038f1551268685c26ac712cc46d9c0246129ac2c4ceb135f4ac2160ca778968a499b6a82598b1fa2a46e056aac1c34c1a80d59ba55aeb0c4e6c51c3766f6560c54d5b4b1486a434e1aa000,
0x55c67080eb16cc0dae124902db923eb6a4be45562b11568ab8000a9e6670b68fb47df15a6f708d192aff14c4263daad0d58ac455800054f3339131056baf5ecaec08904f68acb1c62aa00021fc5618e115500010f62aec6f8aa800087715612c86b5c26ac712d8786270df48aa06ec3561a80d31c48dec6e9560c54e128c96,
0x49ec82d8adaa2827811132b9a50cdea5b85a992c760ee46efbb8a138f5012108e845ad971400974a68e1300c14e49cac95561a6b1504a094f7a73535e9ae1658b1458715924c9c615cc28d145ac91614b2d5962bf95f0af47ce862c3d61800d7a61d31e9954cbb559ca21e87500628b0a2ed6281b242fe95556b9b9835cce0,
0x5d403d51ee8ec0772fb91748ba16d4af48aac3521aa0002a79131c4e4f6416182d10c1c55d20e48c0915c2f0aafe2b25f912da1fc14433f5852be15e8ac569dab09e02c2660834bd58cf601ef13453869c25d32e817383d86a8c00a1fa9d84aaa63931e9956ab3945c249205b7247d6d515586ac35000054f333b894898e27,
0x54dce124902db923e2e72bd2479f722e91742da87b83dd8adab5cdcc1ae6282b3cd9217f4aab3822b11578ab45561ab0d4000153ccce16d1f693d8c168868aebd39e9aec452ea971e3e672116b65c4daab62040d847083e6210ab2cc0240b2138e193e49da4eca6e136cb7d5be2dec15b00870aa56131e9954cbb381aace51,
0x5c2aab070fa7922bafb94c7b559ca2ea05b50ba45d04e98adb14159e6c90bfa5555ae6e60d733822b11568abc5561a90d5000153ccce16d1f693d8c1715e73b2b0e0c6dee73b88d044e2b26f62ad845aa595044571e3c49938c2b98456b125a5acb55f0af456134bc9d69874c407a1d40af239f087cbb497c199ab68de61c0,
0x559e6c90bfa5555ae6e60d733822bd0d38aa8000a9e6670b68fb49ec8868b0365c8d6ab62348d8596aacb115980470ca674f926e136cb7d5be2dec15ae154ac263d32ed56728ba816d42e91742bd22ab0d486a8000a9e667226389c7dc4f635f182910c1c5302457dc268986c088a9584efa55b0d855969b65be2dec71e38a,
0x45d22e8567b140d9217f4aaab5cdcc1ae670456a2ab0d486a8000a9e6670b68fb49ed16124bb3384c45df3121900c020db055821871e33f8292b15a76f016133041ec0ac6508270d384ba65d02e722be7185732cb561cac269793ad2a898e4c7a655aace510f43a80e6e2142ea0201c249205b7247d6d497c8ad13a62b6c50,
0x48c49954cbb9457821e87501b242fe9555719c203ac5b3036b849240b6e48fada92f915a4ffaa083564e556b9b9835cce029c8b14aa802b561a6bd30e9ac165a6b85a49ef1ea0f587b29cd8b0c5562b11578ab0000a9e6670b68fb505ad734434589584af444c08ad96aa6723038548c69e48b045789d315b5b5265daace51,
0x499f0d26c0be75585163567b1422b11568abc5540007e446fb89ceec82d2254591c2625b145889d614b2c57a45622ad1570001f90898e273bb20b48941c58b1986557e13b2f197e558c08b05382f0278f4c7fb2214d2088334a3d2dea0ee113e090845ad971402f7c932dec38c096d5cc2275922c2965ab2257f2bd0cdaf6a,
0x4a9e6601f713dc7d46ba4161af8888448447a215baa82b8b3bac1eaefb815108ac51a9554aca63931ece07502da950453d4f78b19aa29ff57a2cb16760002a793dd0581c5224c59996a25b1ef11844b91622312ac17bf1644cbba816d4acf36485fd2aaad737306b99c115a504aa0a2c20002a7999c2da3ed416c595b9ce13,
0x4b5f1694412afdbd6e0b31510987dc4192118fac82e9574ada63daace124902db923eb6a6a88000a9e79919a1e24ed882c305b4a0b580b8303c5a0cec11f7a5baa876a3e61dd32d48d2c6982931b4bfad6019e0ce06c833f7abbee12a89594c7263d32ece04ffa825504fa14aab849240b6e48fada8a7a2c62a527bc59a000,
0x4194ac55fdb849240b6e48fada93fea854c74099aac98f000153c9ee60b2d70cd8c0f16a1f31804cecabf560220815c11a7a6bec558cf848b4178467839519fa5552b4995728b849240b6e48fada939c9ff66daa08a942cd2a627bc59e3d51ee8ec0c963b9000153ccc04f71f51ae9058394222223d10a392415182c71038a,
0x55cc227596abe15e90087b513ad32a99772896152f82ed5e087a1d40b6a36485fd2ab15a504aa083564e54e694d0030ac34d7a61d3582cb4d70b0d3df161274c5955ae6e60d733822ab1588abc55800054f33385b47da8868b62b54dbcb0522b893c0006670b687148968758b5b7a8c523ee20c8fac82ecdb54115313de2cf,
0x558516e8b6aac22d84e98b2aa0a2c2ad76282b3cdcc6c90d705fd2aace07502daa2b11568abc55400054f33385b47db16f113b7b15e91588abc5580007e43bb11288901c58b72b0a2cc8988aa8000a9e4f74161af889316d32bb78e16aa5b8b5a970c963b01ea8ee47bacb5221c59dea044623588e845acdd6f64598932718,
0x5dbc1886f7335c2f81de0cf3e24e1e6dd667a954d96ae556ab3555aeace5942c15614d4557a8a1849adce12da61d31100233ca7d47d4a633102afcbf20a243fb54417eac56082761ec0f014c7309958c9c35d02e713849955d30f787b10fd728a5561a90d386a8000a9e16d27b20b5b946583321968d7c4498b8384e1a4d81,
0x5b98cd38b81460c5cabf2fc943c72adc543f8320144ae9573b4ed58a71f6cb9c5c95646122cbc0584cc1025119c89344b32312b19ec03de222c1193ea9e74f2a7913869c25d32e817383e31ec35460050fd4ec25552b495b4c7263d32a9976ab3945d40e124902db923eb6a8b7c5561a70d586a0000a9e6670b693d905b171,
0x62e8dee11a3255bd822d70da62131ed567502da85d22e857a2be22b11578ab43521aa0002a793d88901c5415c5ce0a4beb79c0ee18d24425d00ed207a4457d63ee5c36fb8533898848222b5872bf95e8ac212cac344b4bdb5b525512aa98e4c7b381aace511748ba21a90d58aa8000a9e6671f613d90584498b9456d5eaad7,
0x4a1e28b5672bdd676b2d5962be15eaaf44ac261d31098f4caa65d340d56728ba816d42e917445ca2e316f22f91899c10d486ac5622af156000153ccce16d27b221838b1755f58e1811caba4dc0229c2b0e752c8a3c45a9554ac26559c0d567288ba45d0af4145acb0a1eb2d7502daa1a90d5000153c7d84f6443198838a44b,
0x45d22e88ac455a2ae0002a785b49ec4480e5c5d8d96445860439da890e25f58f707babec0fa1280c56394565c0993e4b7c5bd832c71e38a8043855c410462511c78e3eae9598076852445d387958a0c6ae516c15d5650ac95500a085b4b522ad159ca64e7601d00cc05ac86561b7b9ceec8414f88d22dcdec8ba133e2e6be9,
0x47b23de4e6aa0800054f27ba0b510c82b442982c72488f8bcab00cd688908b99b40007d344335ccc103938bc2ad86c2ab0565ab5d36cb7c5bd8e3c7146e770ab87c8c69e456745d62e6af55612fa62ed1728b8a63daace517502da85d22e88b7c3521ab155000153ccce16d27b45dce58dc3153384e1a4dd86c0acf96d4988,
0x47b24141ef26819c0ea08b795293de2cd5ed095939aad85878a35658a5522cb33c8c24626332b5d61425b1b7a9b85ce2e82bd247867833f75a8a8967698e1312c3939c22b57a35593fee124902db923eb6a4aa90f087e44654145de1a70d486a8000a9e6670b6a0b48928860e2a214c1717a442bd39ea29957288f59e9666d,
0x531f09c7c43db92aaa094cb8f5400054f27ba2190565af442982911ed721c545f180eacc562be29714c0a607ab18cde1104c7263d32ed5670924816dc91f5b527fd4123d51ee3381ec0e514ca8000a9e4f74430ce0b5e3943050e40724d721c52bf22f626b58918215b4c6d52b3ec558e1b50d99bb48d51798bc3d2c82466d,
0x5e9c66d1eb0f522fa44e2351b58dda1910daa655ca254a16694e53de2c584e3e21edc955504c5dd32e0002a7999c2da886415a3ad1d25af44298287d717e1daab31e22b8f32e839d71a0fd074c5f07b83d54cab381504f6e4aaa82532e0002a793dd10c82b2d7a214c1488f448b5ca2fab8b7a7ab18cd810f8bda655ca2fb8,
0x40006584700f8e30ea548698000cac8ce1f0c61958515500007103951856f0c3521aa00027a981066854e1c716aa308d958698000fa64f6416a216306da78698000fa64f42d505b0c0854e27b0e3a304ac186980002d81708c0b42e2af1568ac00008941cb222238088d18063343540008864700fc62fe11b5632214cee883,
0x400044a222112088c44c8c72b361aa00032e1998cac65a32c1980cc86628c6b6be2ad1578ac00010544442250714ff518c52b434c00065a1f2a352316de486a00007cc6621f81958cb465833005c47dd18a674c3500003e63300fc0cc866232b19687c41718c4b23a1a80001f30f80cc866232d0fc0cc03e20b8c6214ab0d3,
0x576033605bc65999f0d300020b4cc83ef47046559a70d30001120c046be33220b4c148e08ca2b1e1a80001f60fb87d43f01f10f987c03e48c9b6ce1a80001990f98cb83ec1f80f90c045ab1c62d516ed1926e645540006bc224112838844c8c8b2221aa0002251998d81190697c5540001cb2263894d8118f709c55e2ad158,
0x633ccdd8aa8000d8044b4474675c4f0d586a0000cb83e633315385b45501f0998e338c7e86a8000ccc3f18cdb7b22ad1578ac00008907e4222071489519a70dc3561a800016d15409ec82b442c6659650d500013d8b542da1c69542330e1586ac35000038e16d16a8aa04f619a181232edfa8aa800067044a3e99110664334,
0x47c43e432cc699c7d0d40000f987e03e21f70f80caf1a571e435400065c3331960cc83ef8d2328e1a80001f30f887e03e41f00fa8cc31a36d7455400078a222c6899a50d300020b4cc4dca3302380cca32d8d0b2d21aa00032d1970ccc6641f7c6814d30d50001998cb465832e1958cc83ef8cfb6c22aa000222072cb56886,
0x466a5a82a70b689eae243bbc6b1e551550001af85b454e226071089478a8d5bc6e1a90d5000153c9ec82b442c6a9e310d50000e30c0454e5aa8cd07cc5501c713d09ec82b8d4bba21a80005aa8f987e0d9230217f0bfc6006b815387c06021f50b6e350ed286a8000cb065a32e1958ccc1701f7c69dc8d0d40000f987e03e0,
0x4fa233430246d1f3b15500007110568df8d9be6e1a90d50000e38fc45aa16d13d86686048d93e5a1ab0d400016a871c4f63ed8cd0c091b17c9c3561a800027b1f450568858d83e261a80002a78fa87e03e24700fb82da8ce1f246bdef115500015385b444c0e220ae35cf6a8aa800110c7780e2237e35af478aa800038844a,
0x40004f62d51f4466838e3050cde37502e86ac3500006046c10e386685aa27b3648c131b981445540001c470c2339c6d1b880143521aa0003e893d905a8858dbbfb21ab0d40000f9871865c41593d86647d016d0e2910a8860891ddcc1688f44cc6d9f730d586a00010584f616d154105660b8dabeb21ab0d400016a89ec38e,
0x54b864b5630ed421ef4c8bdbd8132ae515ed09584b69cd7dc263dd6a2a259daa0931c2625872739aac9ff70924816dc91f5b54270456af47c43db92aaa094cb8f5400054f27ba0b48928860e2a214cc060a1f535c87151bd86043500003e61f70fb07d43f01f02d563790af86a8000ccc65c3300fb42e06648ddc0f61ab0d4,
0x62f443f84e11192aa9954cbb945412bda12b096d39aad157fab6161eeb51512ced50498e1312c3939c22b57a35593ff17770924816dc91f5b50000a9e6670b6a0b48928860e2a21637e3b5788bd30cde0e761004441d29954ffaa097b425612da735f10f6e4aaa82532e0002a793dd05a44944322147286603050fa87171be,
0x561425b230918a2dead8587898961ca098bba65c00054f33385b505a4494430714c171c333b8489564000301181106a88f1cac70958c11068d99ad53aac07a6a655ca23d43368ec47740002a7a219056884447a068c16d731c90e407143948e0ab00ce288808f8000f0088f30304487231c01ecbd3237af608df45f9edcf88,
0x4cf4a5d092c7048e06f456d2c484d63ee30431b5f631c08bc1048cda3d91eb10507bcce07502f684ac9cd146acb06dea6e1738ba0af491e19e0cfdd6a2a259da63939c22b57a35593fee124902db923eb6a4aa919ca949ef166893560aad58d7c7088d46ed0d9c64c2f29a08c391662fe17c365911637eace57aaa0a32aad7,
0x6390abf31022001800002d202d903c32f8e3a970ce4ac61f2043de9917b7b02655ca29ff54115293de2cd5ed09584b69cd8e28f719c03d54cb8000a9e4f7416912510c3382d78fa911e6601ca1828724d721c54718cdea9f08a2e6139aa0900018089ee88630517f8c103918e2bc3d73c95b4cb8000a9e60445398287271c4,
0x561eb0e57aabd12aa98e4c7a65532e9a06ab3945d40e124902db923eb6a8b7a739412a822a527bc59ad514ffaf684ac25b4e6c5dc8b24612310000a9e6670b6a0b48928860e2c72582cac57a6308238b1c61ee0f5531c99767027fd504bda12b096d39a0002a793dd05a4494430ce0b5e3ea44799806583943050e4865cd72,
0x42da82d224c72dfab12612608b114ab0857bb55939a9ff5410000a9e4f741691243971ca7b03081f631c03368f663911c78e2470e384286531aca049a4b2572919c8d4b053971c3cddaad50fe87683671af8c985f02f26cb222c6fcc4833c19c0e3c67f17f8cac61dd6afb856babb054428d56c098959c22b5852cf1676b2c,
0x4a722c529a00615869af4c3a6b05969ae161a7be2ef1cb000153ccce16d416a21838b1cd80cc49821c89e563046ccce88533ba20ddc2f4b3368f647ac3d48bc8f7932ad56728a7353fea8229ca7bc58af506703a816d4955000153c9ee82d443223d10a89144ca1d0c171cc373918d5af1c9585461639425b8bb8000a9e667,
0x467818e6af9b54356bd36e2890db786e836605de31d180364c349bb0d81580c6b630b1cd231256d340d568b7a7353fea828bbc72c00054f33385b505a8868e72a2823611132b99dccdea5b85a992c760ee4684c731ea116b147890847422d8ceaf815ef16e5962bf95f0af44aaa65532ece0728ba816d45854be0bb5412a82,
0x630ab0d8b3096800054f27ba0b08931d12f1822c303126543c64c6782030c7357ce586d55e985ddb8a2a6121a29db786c98c745921a4dd86c0acf96031858e7ab5cdce4638e7472d2b69a06ab3a816d516f4e6a7393fea828bb8000a9e6670b6a0b63a0ab08b72bd40007e43bb112110ee270e2c73cbc608b0c0c49950f193,
0x55f024257f0a9167716b23391ae33abe057b95293de2cd804282532ef50147acb19c022d8b72a0a3a31d08bbabd1d40b6a4aa8000a9e6670b6871510c82b8e9ab1823e15f33b1ad15806576f1a96d4b86722020f5484c3e62058f7532ae512c2a5f05da0002a79e00f4282c447a2bd14e8744430e5072481e41a2130c171d2,
0x47723dd4cab944b0a97c1768000a9e7763d0a0b110a8af43a2218728392415182e3a8eaa1ecc5fa2faf888e9354958a0882fab1a4bba61e82931b4bfad6019e0ce06b43641c30cfdeaefb84aa25612b298e4c7a735f42e124902db923e53d16335453fe53400c2b0d35e9874d60b2d35c2c3113932d5eaad157fab6161e23a,
0x63a1177000153ccce16d0e2c75951411b088995ccee66f52dc2d4c963b077247523a6f50804255532a9976703944b0a97c176a824a722c529a00615869af4c3a6b05969ae161a7be33abe057b88b55e823a57c09095fc28f59645ae2dca828e8c7422eeea05b50000a9e6670b6871510d1d56f1995d4b6a5c85a992c7603d5,
0x43188810488e72326ac51a18e819882030c705dd7f70266afaa14da072c36aaf4cd92dc511e0a984868a76de314231d0d26ec360567cb0157dc6163ad1d18e814d0030ac34d627fd3de9ce4e6a6bd35c2cb161c5de2de95b4c3a63931e9a06ab3849240b6e48fada800054f33385b63aead7373c73c8c71d57502da95051d1,
0x48c51d84ec2681aacea05b50ba45d0d8e57a1bbd5b0b0f3982bb16781770bf9b3559caf54aa861430c6d25682be63031d7000153ccce1c5416c7655ae6e98ad86ad3a045d0f3a23e326891230a681b1cbe957babd0e34ae659685dc2fe6cd5672bd52aa1850c31b495a0af98c0c75c00054f333871505adcc8ec179957e5e7,
0x319d27611ae2dcad623488acdd41b80c0a244361193101aa0939cdbe]

def c_S9 : List Nat := c_S9_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg9 : ∀ a, EntriesSat a c_B9 → EntriesSat a c_B10 :=
  autoCheckSeg_sound c_B9 13 c_S9 c_B10 (by decide +kernel)

def c_S10_0 : List Nat := [
0x539c9a07502da9b1caf43982bb16781770bf9b3559caf54aa861430c6d25682be63031d78ec8000a9e6670e293de3b69e724d46d092e9d90f5881d1231930bec5ba2e51744d03559ca2ea05b53638e34ae65969cc15d8b3c0bb85fcd9aace57aa55430a1863692b415f31818ebc7648be4626700000a9e6670e2a2189ed1da,
0x5b02b33595ac355ef1858ee4605b1d1d74aaa655340ce06ab394400054f333c7743ce38d8c9ab2d12238f5beadf16f646070fb6f88c71da8edc76430c1850bf85dce6071a3691b355d8ae65682b39678b2d57cabd52aa98f4d03559d40b6a1748ba1b1d1818eb8000a9e6670e2c7708864460c0a24445b1938b7080e3a2a82,
0x53b09ce54114e458a53400c2b0d35c9874d60b2d35e2c34f7c60e3bd1dd6700000a9e1c5416a2188931df8c8134445aaf457a8000ccc1c5442477893918825591843e11bc0ed11089444b32311c88d98713222c1193ca9e45742b3d5c91b78da06c035c1a728c933ca151ca4ec1ba852a28511637384b51808c7229e1a4dd8,
0x5ca2ea05b516152f82ed29c8b14a68018561a6b930e9ac165a6bc5869ef000153d10a4f7443223d15e89144c8e51ae71e0545046d10a65733ba20ddc266d1eb0f522faee2289136c9ac4f08c83ad613825c151098847022b12da63932a9976ab3945d40e124902db923eb6a2c2a5f05daaf457c2be55feb0e587acb5676a59,
0x47bc9a04d1466e33abe057b88e95f024257f0a3e3351df113aa0a3071de8eeb3815e8ea05b52cb000054f0e2a0b510c16d305c789ec0c205438cf1abf17d8f03e222f309c4caa65dca2a594ec27355051837a83381d40b6a4aa8000a9e885416a21911e8af448a2650571e1545046d10a65733ba20ddc266d1eb0f5132ace0,
0x511e8af448a264c143ea33016be3cc0a156297e11048804aa263800054f19a1690b5881a1980cb017b1e53751b983611a75e2af117869a28ee8000a9e82d0b68fbe3c8cb522186c0d961ab0be0000c048df30220b4ef07762241af905416d3050fae3c66e036ec69d78abc356ac69a326b05625312189ac49627093e3c11cc,
0x55e91de8ee8000a9e1c5416a2182db1e732bb78ddcac0e7c50ed558afb105397e557eb898f2b589c0501919e178467233819fa55531c98f4cab559ca2ea070924816dc91f5b516152f82ed6a8a76139aa8229c8b14a68018561a6b930e9ac165a6bc5869ef8f0be207b91e0684a96532f1836700000a9e8854169110d74886,
0x55fcb2c57bab395eaad057cabb16789d84e6889d504af429a00615869ae4c3a6b05969af161a7be3071de8eeb38000054f0e2a0b510d1e87b0308150e33c6afc7988b846165ac7923c6f88684c78932a997728ab394b29d84e6932d5eabdf7a825563c228f59609095fc23a57c46757c119a8ef889d5051836703a816d4af7,
0x58809a08cdc77400054f1f70fb07271ea8c6aeed770bb64d1477400054f0b81960cc46641f5c7a598e636053ae247445f96afaafdc0433c2f08ce6343126375110c40e8a10d8467d792bc55e1c68e3271a60c4061830a17f0bb9cc0da46cd8c0c79e3c228f12108ea33abe08cd477d2aa95b4c72681344d567502daa336af8,
0x63071de8eeb38000054f0e2a0b48931ed8c692ac8ce72e376aea43fa1b38f591848be4590d71ba434e6e73734791344ace57aab6161eaec59e2a08a949ef166c60e3bd1dd6700000a9e1c5416a3802db1ec21fc63575c6cb8d2c64e3789a04d1466e3bb1e9000153d1be7760b68fb87c41701f61960cc46641f047ae216c42,
0x4da46cd8c0c7b15af1cf8f6c7a0a68018561a6b15049ef4e6a6bd35c2cb161c60d3b09554ada61d31c9a04d13381aacea05b5466d59caf55682be55d8b3c8ef477400054f0e2a0b63dd1930c4061830a1810bf85dcda46cd8c0c7b15aeb0a115896d2aa9a08cdabd159caf55682be4a68018561a6b930e9ac165a6bc5869ef,
0x60111ee4cbc39d4b31de8ee8000a9e1c527b2218eed1f035aaa7c2c0b995cc2b19836c1a60e265532ee511cfab2c70c9b84ac35596fab7b5be263d36e0002a7981066a3941c9229cc1060a8f7b31cc6c0a75c48e88bf2d5f55fb8086785e119cc68624c443103a28430319f5e4af157871938d1c6983101860c285fc2ee730,
0x61cea598ef47763e00002a787149ec886713c7c8e341eb8d3af15788bc34d1477400054f479a0fc7df1f17a6a215e9cec452e3e1078e64b1d80f687aa3e61e50ee47bb1ef55d0a9051f19d5f03b6532a9a04d13381d40b6a5962ced5eeaf48d517b41306014f902b46c2acb1c326e12b0b7d5bdadf131e9b68da2555ca2d56,
0x6320beb8ba117c35c6e73732b5e3e50e74cab380516b2c287acb5d40b6a047022870c9b88da2555ca2a598ef4775aac958000153c38a16d27b221a3e700562a3154772abb8f7aae854828f11d46749d6ab64cab381d40b6a57c2cb1676be957babd23543615658e193709585beaded6f898f4db46d12aae516ab40223dc997,
0x57d2af757a29663bd1dd000153c38a16d27b47d61f2c3a61c110d58cbec60db0698383dd1ee2ea17d71ea22e917c35c6e737326559c119b5670a2d65850f7502daa3dc4cf57a88ae354af404702286c2acb1c326e12b0b7d5bdadf131e9b68f8a76e368955728a9663bd1dd6ab2b9965a0002a787142da4f647047d0a24aba,
0x63f11af0f206d4e306ed24b91a63d71f622f916435c1a73739b999c119b8eeab395eaad8587ab9965aa822a527bc59b1f5370113cdbc19936e8000a9e1c50b6a0f90688ce47047de34ebc54d1477400054f0b81958cb03ef8fb2ad9560ad78fa47cc6c2acb1c326e136cb7d5be2dee3551b44aaa56131ed56728ba816d4af5,
0x55049cd8fac7b800054f0e285b510c82b1f5c7ed87319375506ac35043f37411108c0b6e4aca6819c119b8ee8000a9e82c0b69de0eec5523bd1110d7482b2d798187c08e11f70fb0ccb1fa38c125c3d10765df2ef52aa9a27502daa3baace57aab9965a0002a787142da83e1f6c7e634ebc55e2268a3ba0002a785c0cac3ef,
0x41105dd6a897d46b461e1c32561ea0c698293580670954636a639f7098f1522ceca68018561a6bd30e9ac165a6b858654a166c5a22fb1e0804296532e28f59608e95f119d5f02bde3bd1dd12145ba3a2ea057f0cf067e3954ad17f46c8ce02a60b3d9b69ff4e73d5c996af5113abd0a7a9ef1633e852aae124902db923eb6a,
0x4dd01a75b72565340ce08cdc77400054f41605b4ef07762a91de88886ba41596bcc0c3e04708fb87d83ea5ab47f02dc6be5633d3d4ba26d5892b68de8c3e236c7a576e995728a9b85ce2e82bd247a3362b15a40ec877440d52e1a788263d521b19101c11fa8fcc7e089e6de37047dcc4838f0cc9b755aab05127c749aa4ac5,
0x5f709544ac25652b498e4c7a682336ace4e6a7399b6fa170924816dc91f29e8b18a942cd2a60b3daa29ff113932d5ea2a459d94d0030ac34d7a61d3582cb4d70b0d3def5067025563c100852ca65c51eb2c1212bf8474af88ceaf822dca828e8c7b9d40b6a57babd23eb1de8ee8000a9e1c50b6a2190571fd61d464dd5445c,
0x63fc6e90d386b8dcc45922f9b9d9c00002a7a37c2da77641523807c11ff365910c30119f5e2af117869a28ee8000a9e8df0b6a0a87df1fe61cbaaa32643f0d41b2e3f91bc8fdc7e63f11f70cc913cdc06dd36f2b5560a24f8e9354958a0886349878bea6242eec1498db1682feb5806783388be8d6872a3641c78e1867ef57,
0x532ef50147c5b95051d18fac7b9658ce08ef4775d40b6a4aa8000a9e1c50b6a2187c3201612c5ee2d2227265abd63c024257f08e95f119d5f02bdd5e810f5633945ea028f8b72a0a3a2b2c6703a816d495580429663bd1dd8f7265d32a0002a787149ee8864150e207143901f51980b5f2008de05f0d964438f5a6823371dd,
0x46703641c78cfd31cd514ff88e95f053400c2b0d35e9874d60b2d35c2c34f7c0214b29977a80a3e2dd1d18f72cb19c11de7502daa3fabc183b2b395eabbd5df25553451dd8fc87c03e295a66daa0a3ea0002a787142da8861f696be404d1b127994560a0e756aab18dbac38617b0b8332995728c66e33abe057babd2010a59,
0x400054f0e285b510c3ed9023d3510af842070ec1b0916a20a0ee532ae51316aafcc460c3440ab1550a98e5fdc099aac98f70924816dc91f5b50e707409ce1ca357d3fecdb5410000a9e88527b8e507245fe41520fcb5c33644b182e407200613b099f111d4127ac155aa6de22aab163ca882440a1fd57ed603120cf0bc2339,
0x5598c146092e3558cc10607be224062975982ba4e3e4a0316aafcc468810618e7158a3941d033117f70266afaa164051f983b2ef977a98e4c7a655344d56728b849240b6e48fab395ea9cd4e727fd9b6f504aa8f547b91e0804296532e28f59609095fc23a57c46757c116e54147463dcea05b52bdd5e91f58ef47759c11fd,
0x4f0088f44f8e507245fe30597f02203882d782e0b5839043d0ce07152070701911bd30524aa255d31ca6e70924816dc91f5b50b9c5d057a48f35806c8ce019c0cfd2aa0002a7a0b06685af19c211504033690346f03566cb374110c8c09a08cdc7763dc9cd8ff47fe4031fd54147d559caf59020000a9e1c50b6a218ccb205,
0x53582cb4d70b0df0916819e0e552b45e119fa554a989ef167b36d3fe9ce1dcafb240b1fe5672bd6010a598ef477532ebdf8b72a0a3a31f58f73a816d51fd000153c38a16d44316bc7d72095c7995d4ba0f400022bc22087a1c5c82157e60144102ba40c3ee21b0f98cf86be33b2b002dc11a7a6ab1932ae51000153d058334,
0x45869ef8b72a0a3a31f58f73a816d40002a787142da8862d7c828c5e0cd5c4b61240ef4d90409b562429756d2cc0de8ae92369c7a3d21f05dba655ca2a6e70924816dc91f1738ba0af491e2a50b34562b481d82970c963d58f009095fd19d5f02bdd5e86e036eab5560a24f8ea3d4051eb2c67008e95f053400c2b0d35e987,
0x400054f0e285b510d20b8c9b0c18632008c690fc87843b365c6f2412f848b40cf0bc239519fa5693409a28cda7393fecdb2a60b3e40320452e192c7723d58f009095fd19d5f02bdd5e844f36f2b5560a24f8ea2fb240b1fe5672bd57bef50147acb19c09558fec0214b299711d2be23bd1dd29a00615869af4c3a6b05969ae,
0x558d208136ac495b46f47c203488db16a69dafad9890266afaa16414a5c3258ec0772bec902c8123fd1fd1ee0f563c0f50804263931e9954cbb381aace515373849240b6e48f8b9c5d057a48f255559caf5145943d65aa598ef477539a9ff5efc6757c0af757a08e95f024257f0a3d6582a48b72a0a3a31f58f73a816d4b3b,
0x400054f0e285b505720d8c986cc33a1e43769b7ce3046922a125d7949a08cdc7755b0b0f5732cb4a7e9ef1639ba434e1ae37317d46b51f7634ab5e39f20b8e898920a4c6d2fe8cf1504fb84c7b5806c8ce019c0cfd2a898e4aaa7fc71ef578fac7b9d40b6a000153c38a16d4159996418dea31a0fb884c67c35a2b002baf4d,
0x4dfec4861c30bd85c1ca8f547fe3fd20d0d71b995af1cf905c5ba3a2a828faa6559c0e517502daa336ace57ac77a3bb1ee000153c38a16d907459c8ce6ed0d9c7a63d71a4906268959cad8587c77a3ba54a4f78b3444e4cb57aaf7e33abe08b72bdd5e86e90d386b8dcc45922f9b9d5af1cf905c7463dca828faba816d4ce0,
0x6326acb1038e193b29b94dc2df56f8b7b4ac263d340d568cdc774e34ae65969cc15d8b3c0bb85fcd9aace57aa55430a186369460641cad057c8000a9e1c519ac8404071934e70606332b6a4d00ba45d119b8ef4774e60aec59e05dc2fe6cd5672bd52aa1850c31b4a30320e5682be400054f0e2a0ae41e27958db44d5beac6,
0x45d22e88cdc77400054f0e2c84812eac52f7b58957ed606db3f546785e119c2e246a23641d10cfd2b698e670163d2f82f48f7483daa2a820ca9b5d5a2aff450881e3262034e7465e420a598ef0ba45d0d565b5394534017f4aac66e3ba177366ab395ea1850c31b495a0af9398460641caec59e0000a9e1c52d7c8443ce38d,
0x631cad75f446023210d26ec360561b1859094775ca2955000153e426beb81348447b91e07a8402239ead737486bd79228f12108ea33abe08c9c5b8406a824e7465e42022b907861830a17f0bb9cc0da46cd8c0c83a3dca598ef2bb0a1e28b5682b395eeb3c596acb15fcaf957c2bd55e89554c7a65d340ce06ab3945d40b6a,
0x470cba4304912e42e66f08b2acd73ca760001810fa48863050e4e42cf4d0b0044480a6b5337bc488130b554b48514b716b1523bc5676a5f49e91194c09d54eb0ec0c96f0c52ca9d80001c50b693d8cc4b551f0199c7e088535e0fb110c5511ca16b8c1477690abc3d73c0003021808fe660a4538e4e4290fd8e527904b44eb,
0x536a9b45b78be85d31b284e46a5de4a765302be17d2af75e4860434cbd312dac2927a4468d39ba978abc35e32f109cead70d6c60c4531b757a321db68a595339b98360a5f530c84c0001c541585b49ec82d1f7a21510d218574acc0e3e2972513c3641026d8b588e95f0a6000007142da6671c71f4910c3943f19f10f80110,
0x44682278c70976430c87114b6d236ea5f52cabe1676be957babd14c2a6712dac295ae6e60d8000038a82b0b693d905a3ef442c865cecac3831b9dc56425711a463a42ea9690b2c49696ada5791bcce7c1c11103e94c8eac52eebdd12fc961497a4b1256b865c10eb57e4e14175bb7e42a64b7861655c24f0b78527f13e29d6,
0x43821a20ee070837a19c7dc3850bf435f1cd8cf124633919c0dcc6c63a219fa99d78c94c909800105682d1f78e30c047d23e89fa4fe67762d7c86d54057516d418cacee7601d00cd586c876f739dd908d4612b8a7c4682278d12bd15f0b3b00007149ecbb0222c86954057516d418cacee7601d00cd586dee73bb2104ae29f,
0x643694c56c2c3d4c2a670c0c69cdd4bc55e1af197889684b746684b224057f098161c26f58b0a85676a6b53888a631d21a5f4abdc4b6b0a56b9b9836022d90cabd24260000e2a0ac2da4f64168fbceed21d259a5053cb1a98d8a9854cf21300020ac9ecb553338e30c047db2a813d071d21c562b1b638e60c6aa298c3c41c5,
0x49ec38c3e89f6c6645af19c0cb071d21f55f97f90fe0a22fd000105ad182d10cb643c07170916fd0f8abe2cf0b945fc2e67413cd1ca6b241352b8d62470856d0760de661b0e0b01817afb7562a5f92c292f4960d7dc28dfe203ab31844c2920586ddbe86ed4a091a89663db4e083c5f749e14dfa6f572cb955ca044c1d721c,
0x5c24e826022fe57f6a715418000fa47d13ed96b89ea338196c885caca6f1733cf5caae8072a2b0d224e7f541a45922a2be70a25049669e190fc879f7035f1cd8d8c744a716423ccd4c321300020ac9ec82d32e199c7186023e91f44fb67f33bb96be440ac5606b042374ac61dd270d384ba65d02e707691b1530a99c00082b,
0x54e2c840001f48fa27db3bb8e3c9eb22319cab2cbc4b7355f97c9818096043ab15f4922163486dc3286ed36b11a982044e8dd4098ce4ac632d0ee93189f54e1a70974cba05ce0f8c7903b490e46c55a2aff56c2c3d4c2a670c0a9ac0001c541585b49ec3ef3338e30c047d23e89f6c6645ae1c7488957c59e2c08c0807edad,
0x5258b865c10d7dbe8e1491186dcdda94123512cd382fba4f0a6fc2272229103cce43aa71150898048022912cc63a33521a116a5b92d121912dac2a34ead73751b98360bc65e2af11786afe5872ced5b0b0f5f4abdd5e8a61533c84c0001c541585b49ec82d1f7c891caca6f1733cf5caae8072a2b0d224e7f541a45922a2be,
0x42da4f6416a2148885af1c6199e44e1e48c99c612889435e72efd77249200023cc2da3ee1f3197644c39649446c9c28ebf8c2299d4c233a19f484c00082b27b181071c7d02d78e307cc60232e48940e2e122dfa1f157c59e1728bf85cce8279a394d64826a571ac48e10ada0ec1bccc361c160302f5f6eac5205a5f92c292f,
0x505616d27b20b510a4442d78e30c05229442bd3de9c3b13368f587a83ba1ef2fb04bb19d5f02f7e31c25b5852b5c888c3b621a9dd27abe957babd14bf19b000071505682d1f7221488c4441c619987283e79142c284b6ad78c71b9c51e46375329da44b22649e9119658ae6596afa55ef22452ca97c4531b757a000038a82b,
0x4810acc8dc8ee9272a604bfa4dd26c934498a4c1724b915c805301d4b2c596afa55ee2298dbb21e308a59533a9854becda113abd24260000e2a0ac2da4f6416a214eec38d915c640a2428f75348a644eb2c596a97c0001c541585b49ec82d4429110b5e38c915489644d22884e2b9965b22452ca97c4531b757a489c0001c5,
0x55fcb0258fad155eeaf452f800038a82b0b6a0b47dc8853e91f40eec38c3338e505ac05d225c8b95ae6e7558118c000e250b6999c896887916bd3510af675603d2d4be0004429f40eec38c1ca0440bf860030417f8c0c1129162b5cdceb0a231896e32118e2890a3cd424102ae0b59592df355eb5b151cce34e5905c79e423,
0x558a97e497a4b170cb821c5b851d802ac14689c231d22e4f8a6d636519975fc27162cb2c5a12fa55ef1838c229654cea6152f88a636e22757a48ae44c93d22348915ccb2d909800038a82b0b693d905a8853bb199cc0522f9160ed476266d1ed8f587a83ba1ef2fb04b646112e118a45ae8a15789ec48a2428ceaf817beaf5,
0x4fa07763011828bfc5fc6b8c8cdee8f605632e6171b2130000cd071c4f41c618087283e632e18287243882fec8ca4583b51d899b47b63d61ea0ee87bc000415a0b510a7d23e81dd87183940882218c17231585096d5af18e373c8b48c6a76917abd57d2af7114c6dc44eaf4000071505616d27b20b510a776333c8c0186626,
0x510c60a3329988bfd23760f3dd242600030119706684f41f30e5071860a1c3c8d910aac6788a97c0008853bb0e307283921c435c0c003901c348d4caede3788bdd1704e146f10ef882d184533a9854bf09c52c906078121300020ad10a7761c618087cc65c3f19fed15e60a1c90e21ae0609303c8d15983b51db8ec8000604,
0x64681140802271f08ac60889974cdef11919c8c94b8adb58babbd6864cd57ab3693ac9fc2ca8be8ba632b2c1811c5dc5ab033b849368b6f75f88e95f0e8a157ad1633abe057babd04f6b1f4daa7c448ab021212bfa42d23684e46114b2a6152fa99e4260000e2a0ac2da8853e91f404fc7761c616b8c043e632e1544fc644b,
0x54b32265732cb57be2b15a43a2855eb458ceaf815eeaf413dac7d36a9f1122ac08484afe52fc84c0001c541585b505a3ee4429f48fa027e3bb0e30b5c6021f31544fc644b44348e158601c00f14eca80abd6d084302e8668361c1c056ab4b5791cfc9886474bf0eb5c282977602cc08e64bd5749be4e7071e0e1884c3e4a96,
0x400016d35e16b8aa27e31c918211e123b061989958a97e497a4b170cb821c5b851d802ac14689c162cb2c5a129854cf21300007150564f43bb0e30c043e632e1f8c89323a8ddc68e326c4262031163360001f719987cc65c1f105c0cc839391c85bcd7eac6550ae6571d23791b11788c2bec90b48c44b625c8c2299d4c309c,
0x63261b30be05e4dda6cb234110552d23c1ed8f7a3292392309ba434e6e73732b5d5612385efab395b0b0f266abd633723a9132b9965b22884e089c452af48c229654cea6152fc84c0001c541585b505a3ee4429f48fa07da13f1dd87185ae3331808aa27e3225c8f6376bc10001998cb81703320fb6478a960f91278e3c71f,
0x4a20b2d909800038a82b0b693d905a8853338e50b5c5513f189f107c4459204640a2428f75348fa46122b5962cb54be0000e2a0ac2da4f6416a214eed23f8c748f64751b28ccbafe44d22884e2b9965abe957bc8923071b1114c6dd90f18452ca99d4c2a5f91548ac44eaf4918484c0001c541585b49ec82d4429dd8c0523e,
0x6332ebf912c2715eab2c5f4abde308a59533a9854be2298dbabd247f22649e911a448ae6596c84c0001c541585b49ec82d4428e30cce602920acc15d229238f15883e42d8785ab2597e2c9230918ca8c6e75a939d8042ad756194c961425673bb21a43423457a2be24484cd57ab21e308a59533a9854bec8491f910488d1b7,
0x590923f909800038a82b0b693d905a885333180888b2438c748684b6b0a56b9b9e45a46353b49055eabe957b88a636eaf4000071505616d27b20b510a38c333c90910aac08db1a78cda3d62098f7997e49724d48b451f19d5f0463a48028d2881898186ac54bf24bd258b865c10e2d7e4e147090baddbe9b54da2dbc5d31b2,
0x54bea611eb00010564f64429f40eee38c1f319705b488f44c982dae611044349115d323b5980f6c5243de2b146505b0277564c8e44ea2c92309ba434eb528cc8cf8aa25463739b9a26253254e269934896319d39d80500212752b5d90cc95561ac284acdee73bc868468af457c48923064cd8dbabd590f18452ca99d4c2a5f,
0x64260000e2a0ac2da4f6416a214718602305c919906e760ef418ce1e21d0cf2b94e7c6dd5942bc95aa2885a5ac14d302b51278504d8505a7e03d3d90f18452ca99d4c2a5f64246757c0af757a484c0001c541585b49ec8853bb8e3072827c225b65cbf85fe0880e4912c3eb3bc0e40715245442ab0236c66d76fc6c94cea59,
0x57d723b91e48e48c26e90d39b9cdccad75584910d3c3b11ed8f587a841321c0ee87bcace56c2c3e3071b1266abd633722a5f938493689b55b78bac5d31993238eb633abe0147c63851a626061ab1525e92c5c12e1871697e70a3b7e364ebf91fc89a45109c9122b9965b18452ca99d4c2a5f5f4abde487242114c6dd5e8b2c,
0x6332ebf91348a248709c57aabe15fcb2c59dab9965abe957bc8923622298dbabd190f18452ca99d4c2a5f64248fe485213000071505616d27b20b510a38c3014921bcae9a1d899dc7ca64a32599c4ce4a5952f800110a7da1c6180911e60a1c90e182232475601a8510a14b922b0f83591bc0d98a5cdda6cb59811a0882ae9,
0x5ceec81561b9da0c60ff0ba8454cb86c13360f25580acc4442979734b99563482248e26d15aac49696ab056d2bc95ae6f439f9b9e46446e262118582123690a2fb248c2a412108ea33abe08c70a34a20626061bea158a5dd323a5f92c292f49624ad70cb821d68e2d7e4e142c6b8485d6edf4f8a75536a9b45b78bd45d31b2,
0x56aa7761c7493236523a75fa9dd5aeb0a12dc6384530fd5f4abdd4c2a674a6089d5e80000e2a0ac9ec82d1c6180889465c3bb0e38c0924b56646e476c3ba49ca4dd26c9315c92e457200ea924c8fd4bea59530a99c0001c541585b49ec82d442c92a320512147ba9a4912425962cb54be0000e2a0ac2da4f6416a214719249,
0x5de443d222c7792dc968925484c0001c541585b49ec82d1c70f98c0924e12c86b631d1bc12d86996149413742b5c96646273827853c124c0be089d7d2af791225a12dc22d57a10f43046cb222c77959caf5925000038a82b0b693d905a776926a5063524b3506a796496a674a6484c0001c541593d905a38c3011128cce65c,
0x4dccad712c2c280001c50b68fb96aa3f01f31de47c04475d8c93d5ab186582c64c4921ac2a01b99cec01e56bab0d61425673bc86846918e1469898186ac55f925f925e92c5c32e08716e12175b85136a9b45b78ba5dbec870bf08a632f1b28c243f55f0b2c5f4abdd4c2a6791208b55e843a0bc05e43046cb5672bd590924d,
0x4672acb2f12dcd57e63a606021d98eac57d231a6442521277c8817d825912dc93c542260114abd161cb3b59e29854cf2244b425b887a4440c11b2c88aace57ac935820c265d30ee876898c54186ccdda46a33927d47c71de9252b6161e0000e2a0ac2da4f64168f98c0a3361c48cc89ea44792846f03581ae]

def c_S10 : List Nat := c_S10_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg10 : ∀ a, EntriesSat a c_B10 → EntriesSat a c_B11 :=
  autoCheckSeg_sound c_B10 13 c_S10 c_B11 (by decide +kernel)

def c_S11_0 : List Nat := [
0x522c91516b8af88d4c26608128a352e233392b19ec03ba82328353ea9c34e12e99740b9c1f18ed249cef25872ced5b0b0f5f4abdd4cf2244b425b845aaf421e85e02f218236591163bcace57ac92990924d909800038a82b0b693d905a38e1f3494a43c36590f8dac6c600041593d905a38c1c70cc86707d23e89f6cb5f251,
0x55eeaf4530a99e4260000e2a0ac2da4f6416c95231c22990d096e1fab0a82338789449a44d1a6752812525f4abdd2d022d57a477a49524d909800038a82b0b693d905a38e929aafcc5863a064b31d58b22192886d82fc1ae8c986b0dccad7634ac2852c2a2131096e31d2508d115796600300d9aba55869123769c7d50697a,
0x49ea2da19b0cc067032e2d216b0b5d2569132f19c2893d8c211194b2a61533a9a99bf21300023cd05616d4160e30c0438e333a2164aa626288030d96aac5205a5f925e92c5c32e08716df470a488de6625913008a631d21a12dac29282ad7259a705ce09e14df844e4a724d22210f488b1de116a5b92d124a9122c3965abe9,
0x631c24d5828d886baad52fe9b7557e1a22f23ecc10cac579c31a43281b757f2c397d2af757a299db90ef24a62a0e34455e0182b0d22c91215f2d7522a97a16bb8514d4cdf909800038a82b0b6a0b071860222519707cc3361980ce16beb611f7c95d7ecdad7092b2d808bf969da9859beb712f2021958aa67535000105682c,
0x522c91215f2d7522b21300007142dab551f80f989ea55016d0f807dc44792dab294deb6c5b5c84c0005503bb9530fa22dd92d2af8b3c87c1812aa5c24e826d6a53150600027a8b68fa27db3e90b505ac2dc92cad814da5872bd011c0800003e89fecfa42d592c1bcc382ada3042c486df03f79f09606c92561258980480229,
0x45b47d016b0b505b925e2ce0c0957cbf22ce8114b0005a0200000eee77913e9f48fa02d592e9678604abe56515e90fcb625b081064b325892d2531506e54561a4592242be5aea45642600027a95405b47d23ed9fecfa325c2cf0c0957caca2bd21f96c4b61020c9664b525812cc93c4c0236114abd15f0b0e4a62a0dca8ac3,
0x4d76e540180095ec09f54e1a70974cba05ce10b87c63c8561a44a36b184541a5e92a094c48b24556ba2d715f3bc9b90e1457c2bf961cb3b568abfd5b0b0f577ad0d7d2af7530a99d4d4cdf116abd087a182365911559caf592ac9515ccb2d909800038a82b0b693d87186021c7199c7cd25f53f8bad552e126d6a5300004f5,
0x465c32c19c2a864c31974ea27454c2a6700020ac9ec38e3021f4e4c0b702e62b280f6b6c5b5c97a4bad6f1b798204d6b1256d1bcc37d1bc0bf49707423441b50d924ac3621ae98e4bd25fd302aafcbc80d0055823c10cac579c31a454426212088e231d25b92b883cdac6ed39c468889c46a613304097c55e2a69968ce4ac6,
0x4fe65af9322b15a80c01601300e04d2621932b293669b15b4ada16ce05d530a99d4d4cdf909800105682c3e81f6906a84d3e91dd85b7263440ab1557ec6d2f14985c16cc56a98e6cc043661b10d7467c3a21b50d8d4c2a67535337d3a4f97909800105682c3e81f6906a84d3e91dd85b65af9312b141160880000cd0664776,
0x604d26470927f13aa9b54da2dbe32f26366d29a99bf1b48d8a99d4c326000020ac9ec82c1c709f89e860442aa0dd06a84d4182140eed26655f98c8bd40cf04880010aa83005b0cc64ca39f441035158a63a440aafcbc5261705b315aa639b3010d986ba33e1d10da86c6a61533a9a99be000415a0b0fa07da41aa134fa4776,
0x56d0b6702ea9854cea6a66fc84c00082b4161f690aa835426a0c0fa42db9342afcbf88820542b15c16cc5932b54c7366021b10d7474436a1b1a9854cea6a66fa749f2f21300020ad0587da42aa0d509a8303e90b6cb5f267561807002453b297aaf5b4209a0723310be4648565a269984b81562c994bbb2616a9aa31516bf9,
0x58d2a6700020ac66485541aa0c067032c1970cda4d4e77640ab0dced06307282a01326462fe17c557e882562b82d98b2656a98cf47366021ae8d4067c3a21b50d8d4c2a67535337d90800041593d905827e27a1f40fb485541ba0d509a8304281f48eee7f33ee09f0b5f269562b501802c02601c09a4ce32656526cd362b69,
0x64d4d535462a2d7f3026934afc9c2458d175a7c53aa9b54da2dbc5ea2e98cbc9a24cd26015a0a7454426212088e231c22990d46c6368b4b59c2c2a08caf2575ab5c94473e393a9dd33a99c4a0086c3f725f116c9555f0afe5872ced5ccb2d5f4abdd5e8a61533a9a99bf254000071505616d27b0e30c0438e333c9ae4caac5,
0x528093f49ea4f1762bb05d7886438417a936321e308a598ef49ad5b6b175732cb55e2b49530a99e4a9213000071505616d27b0e30c0438e937463495e48a18bab293669d24d92da56d0b6702ec84c00066632b1960cb4dbe6f61970cc82db936c89978ce14535337e42600047985b505838c30113d07cd26c44133094ccb81,
0x53820f152fa82940c9f44f0a6fd37c9bd5cb2e5572816409f044c1d726e57c2bf97d2af757a299d4d4cdf92a484c0001c541585b49ec38c30149c158a88143faafcbfa35e1ae29a80003344160ce066c0b619734664de0392b82b0d57ace1547338d9b44c122892288e24ad220463493c9fc8d946664da44439d9be5284941,
0x557e61b2f502f41232561b10d906bb26f79c46584fe24111c096a31c2a75922cfd5c6aee3849ccc90a4bb3489ad880442a2da174157cf262db0c4c654a6f70b0c5d552e5617339560a91a22120f6c81255e2ab2b31ca8030016101d5869127e1aa0d2f49504a7253122c91516b8af9c2894121e92cd844c29222c77845a3dd,
0x454426212088e231d21a5a5ace1614b125792bad5aeada39f9ca0dce6f426292a48c64708c808a6410c20613c9823625121479b08cab1b05631928d5c3dd1da3a994ec9934c926012dc93b49d24e574ab9f5cdae5c86e41e1eb8ef076727057c2bf961cb2c596aced7d2af757a29854cea6a92a000038a82b0b693d8719271,
0x482e3cf204108c76cacc114b0a18426ad8dcc9823631b41dd04612720eb4c8a6412fe96849ba4d9268933498a4c1724b915c8057029811207549c54d525457c2bf961cb2c596aced7d2af757a29854ce0000e2a0ac2da4f693949a57f2bf270916345d69f14eaa6d5368b6f17a8ba6332ac579c499a4d0f396348a744d62b4,
0x550400019a13dc7183333e9221472888630549d4d3c41391880010567764168e30fa07d2442a26472888641f182e4e8de65b0b5c53f69fd90980009ee7f02a949cc53ab389352bad7f2f3839449918d24a915109884822388c84638a2428f3509040ab8e1216b275536a9b45b7ab26332df374835b157aa8e671a72c44ecda,
0x438a82b0b6a0b471833393b9a2c7ff23193aa99cb363014e6985c6f65b270d172a1583151ada489b44325193a7393f631418ba73c6232731a5a494aa62d14f7ab2c72892866daa094c2b795bbade12560894be82e400082b27ba0b4718333442a20472888693b2b1a42cc1960c48d9ee0a075048af857e99a4d1a695b44cdb,
0x57c118e32113d84e03aa2cd9834ba6e1a1b9172864a31518a0cb1d763271808c5e4e635b1a5ab2c4526033230e512570ac6d1269534699a4bea4a124a9225bcade16ee0e206e02d015808958b2c5d63eb425672bd57d2af7530a73539c9cf4fda81d412cdb2b68b753de22757a33855869ae489a6b05969af7462a0a4e4000,
0x54eead75850a344b6b2c4e82a0857c2bf4d60b2e4260000e28cd09ee82d1c60cc8c0444993c110631a6cb5dd85f232621a2614694e7c73f617abc958cb4b0b484b42542b535e1a00d8522c33f8ec47b63d91eb0f508623f221c0ee87bd23c91cb2d48c245937486c034e6e73732b5e336ab0916c9da3842ad13d89c445b19d,
0x46283071750c7462ef9f6ec8e8472036f1b50d6c6a039d1c58db46ce3571a6273939e9d04fd952859a9ef7542a0a42600027b9f44b5e5a993d3a95d48a7853bba8c62a31456b8c1c5d431758537644b226f13009015fcb0e58b273d3f62be15f952859a9ef7542a0a4260000e293dc7183323011f4cfa244793cbaa5d58a78,
0x51323e632e20f910c60b93f167c0b2abe7093c99d4831518a0ba8602bfe18ba73539e9fb7542a0980d27a5c300009ee7d33e896a466255393ec67e450444223250927abb15d82ebc2f40000e2a0ac88882d1c6111910a3941f3c9f244cbc670a484c0008f30b693d071833230116a07cd27b03d9731c24abe7523a8cb7a315,
0x4b0e0482dcaaf8b1c04d6ecbaa150406f6b8a7ee426000712a0ac2da4f722220b47186022241f4cfa2446225a23d10a8991f30cd867065c2d716b10aa83e16e1548ccf27f7a6a215ec91c05601a787623d93368f587a84131dd0f794ce9cd503b36d5042be15f952859a9ef84e282642600041593dd05a38c3011f4511e885,
0x42da82d32e19987df2815f5c8e48be4610d71ba43601a73739b995aeab01f849f87e6bde000389505616d27ba0b47186023e99f4488c44b447a2151323e619c1970b5c83e4219fa0ccc60b94047017d466d2038f70814beb0c486ac3186e865ac651edd27e22f918887e49791691189349cd4e7a824a942cd4f7932d7bcbdf,
0x580c0b366197a0c7cfa83112b14bba34019e0ce24f49a64bf25952c292f496a4b1256b865c10e8c6be34119d49ee4f909c14788e845b19d5f02f7d5eaaf85962bdd5ccb2d530a7353f6a075048af857e22757a49e14ceea854149e64ef272909800038a82b0b6a0b47186023e99f448972823751b9a34e1b05e2af11786000,
0x47bc9cd54100010564f74168e30fa088544c8e5107c886305ca1231d28293cafa55ee2275412bd24f1277939299c0001c541585b505a38c3011f4cfa328355819bc228fc556348204da2a95892cfd5b4aee56b9bd0e666e723712e88c2cb5940c91d8212367b74a024fe5d12d7169557c58e03e81a00c204d6b8b7664fa60b,
0x4682622496a5946be9cd530b01958a92c497ae0867c33a5c349ee4f909c50488b631cbe957bc9e14ce229941889d504af493b8af857f2725732cb40001c541585b505a38c3011f4cccf286442b045eeaac6503bdc182000027b8e30c047d0442a29c7285a9198a218c143861c94a1645869e1db8ec47b266d1eb0f508263ba,
0x647245f23086b8dd21a73739b995aeab01dbca107744cd9408001c4a82b0b693dd05a38c3e99f4088c44b442a2647283e619c1970b5c83e333182e50effe2cd84346026675f52acd742b9e0d5ca14dd119491b3dc250846221f925e2d722d223126939c9fb29fa7bc58e4cb57aaf7c51eb2c1522ced34c33c661a5f8670340,
0x43d06a28c9aacd882c40622ae7a50aab00f22b5ce306e724b918596b236943ca06337286661988958a34019f0ce134c97e4b2a4bd25a92c5c32e086be34119d49ee4f909c1520a3c45abdf8c708a6506af55962ced5ccb2d5f4abdd4c29cd5048af857e2275412bd24f1277939299c0001c541585b505a38c3011f4e510beb,
0x64ee2be15fab9965aa09939484c0001c541585b505a38c3011f447cc44b333ca2d10af687a7bd2d40ea8200020ac9ee38c447a21514e3922fe17f8c006060894a29d463141838c5dd4add992c09bc4c024011b2be15fcb0e58b273d3f62be15f952859a9ef7542a0a4260000e293dc7183323011f48fa23e632e111e512150,
0x5ed83ed1e899f0ccb28a1368ed47643d55890ee07b6ada5f59bcc35a1c15e4c8c8dd0cb56083dba32927e24b918a2d722d24d2bd53f6a0793c3aa1504ac57d42584bba92b5c1144198727a5338ce067492f1a00d04c4492d4b2ae186be9cd530a4b25129a69442f7845a28f5960a916771c28ceaf815eeaf430225f86cf27b,
0x55a2aff56c2c3d39e9fb4fe94e458a54a16694fd3de2c77542a09f509612eea4ad98697e19c0ce868034131124b52ca35f4e6a98580cac5496299d25eb8293d2e1a5132885ef46757c0af7116abd051eb2c1522cee337281945a69a4f727715f0afe4e4ae6596c84c0001c541585b505a38c3011f447cc44b305ca31ae2f9f,
0x535e2c34f7b01970cc108e118112fc36750480009ee38c3011f480b85a92d70cc511e885457982872438643d154e51ae12751b1e862a3147b60c1c5f6317729b76489846836b1bb43221b58c991b63166f456d2c4887826d2214670cf8beb94548f2472461374869cdce6e656baac07623db1ec8f587a927e1f70ee87bcaf5,
0x539aa0915f0afc44eaf493c49dd4cf28e7542a0a511272000071505616d4168e30c047d11f34a3d57c5a02c7016c09ad716eca7ee42600027b9f480b85529470f94cecde508fab01542ac632bc821bc72472c2ba8d57ce1279331e862a3147b60c1c5e02fb5ff0c5d39e9fb503952859a53f16394d0030ac34d7244d3582cb,
0x561cb3b5f4abdd39a9cf4fdb36ca942cd4f7889d504af493c49de4e4a67944000038a82b0b6a0b47186023e8ca415b4b1237a09b48dd28d65ac8d9edd2818e14a3251623a116c6757c118e94494419866047d4188958a5dd1a00ce24f49a64bf25952c292f496a4b1256b865c10d9c6be34119d49ed5f0ae6596afa55eea61,
0x505a38c3014a4a50b21691b49d15042be15fc2714129a66618cf94ce97e19c0ce925e3401a0988925a9655c30d7d39aa6149600010564f74168e30c047d23e822151328a71f316a466288694896816e005e7093a8c4c118e15212ce31a49d22111112849414a024f5762bb05d785e9d48fa19478c546283071750c5e51cea8,
0x550527257a484c0001c541585b505a38c949c6f02f86cb220c6717d63db1ef48e632923c2309ba434e6e73732b5e50319b55848b6522ac519f269925e92c5c32e0867527b93e427054828f116af7e31c4cd114ca425112785962ced59caf55732cb57d2af7533a7ed3faa0915f0afc44ea829392bd24ef213000071505616d,
0x55869ae489a6b05969af7462a0a4e5213000071505616d416ca50b40b7002f3849d463141838c5dca6dd992c3aa04d4259130090046c2298c7096d614b1256bab68dce6f423191c23212082890a3d58c64a32aba994ec9804b724ed2749395d2ae7d7363bc9492be15fcb0e5962cb57d2af74e6a73d3f6a072a50b353de227,
0x54d4fb866fca524260000e2a0ac2dabb05da1f448947d394b49be32cc6d2feb5806783381b20cfd4cea6a7dc337c00082b3bb1111058bb03e89128fa65af94aab5cdceb0a231896e32118e27b89c4d002297770ee15984171dd24e54c097f49ba4d92649314982e49722b9009603aa526b1658bafa55eea0966d889d5e8ce1,
0x4c0434019e0ce06d434519fa9a9f70cdf00020aceec7804161f44fb47fb42aa0d50605af94c16816e005e0001de0fa455316eca5c6d2605565adc557ebf67091791ae2c045fc82ac10c35d69dc9aa4df26579c4659a8129514e8a884c424111c46384b2af857f2c39676be957ba9854ce9ce4fd952859a9ef113aa0a4e4af4,
0x462f28e94b08b64ab18d2213ee1d50af857f2c39676be957ba9854ce9cd4e7273d3f6a072a50b3444eaf429a00615869ae489a6b05969af161a7bd4d4cdf5d7aec1762b0a56bc4e128417a22224f493a94066daa09670aeb39387ee4d82be15fc9ca528ae6596c84c0001c541585b47186023e8ca64c0a0ae636c9a998ad53,
0x466e36419f29854cecdf00020acef07764161f4109a0b61971f4d9be05c2d7ca6dd7727325791288a64724e6a7393f6ce1561a6b92269ac165a6bdd18a8200013ddb74dea6f6378cfa066394d2b2d7eebf45fb0d764d526f79c31a5a8129814e8a884c424111c4638b0a26055f3a8de4ce1294bba9062a3141838ba85e0fa1,
0x539a33719f00009ee7d041aa0c016c7d22d78cb653cb6356516016c4b61020b5c53f69fd90980009ee7d02a94a74afaabe01fbc99c24c045fcc9a9a76d408134a6cb3631518a0c9c602317530a99d4d4cdf93280010567783cc9da85b47764161f410aa835426a0c016c32e3e9954e5385ca55f382d13726f55fb1b46c25fd,
0x571329f94f0cf94d529c94eb2999bea824fda73d39c9cd00020ac9ee82c3e8215506a84d4180cb8b5f2a0636b318bc526a930a99c00082b3cc9dd866485541aa13506032e68b0cb067129f70d17199980777090e694da633751968957e36a43fb3153f6a8217d94fc58e3072a50b353de31418a8c5d39e325193a73a52f29d,
0x604d2a094bca7253b26579c329853a2a2131090447118e116c95631b29a114ca65670aeb24e9110e4e6f94a1250528093e49ea4f1762bb05d787ec38417a9362be15fcb0e59dab6d62eae6596afa55eea61533a73539c9cf4fda81d9b62be15f952859a9ef113aa0a4e4af4535337e5280000e2a0ac2da38c3014a84bfe0a9,
0x652f28e94b3aa15f0afe5872fa55eea61533a73539e9fb66d952859a9ef113aa095e8a6a66fb08184eac649dae7d73693a5d28f747af2945852b5cdce46353b2ce15d6728254c640a24b2d147ba9940f2725961ab930041e950800038a82b0b68e30fa32a21b4ab2cc0abf65b8aafdc245e45fc82ac10c35d69d49aa4ded40,
0x64105121479ab958c64a1ee9955d4c9804b724ed2749395d2ae7d73641e1eb8ef2542af857f2c39658b2d59dafa55eea61533a7ed40e54a166a7bc44ea829392bd14d4cdf94a000038a82b0b68e32546acb5fbafd17ec35d93549bde70c697d18a744c424111c46384c0ea32e0b84957cea47930c546283071900ba9f42317,
0x572015c09604481d52a35354a519c2227561a6b19b6e8c541282535e9ae4898b2e4e4af857f2c3962cb1759dafa55eeaf4533c84c0001c541585b654836956598157ecb7155fb848bc8c045fc82ac10cd3a1aec9aa54126f79c3ce58d226b14e8a884c424111c463a53a2299512ce1624aeb56d1ca0de84a9238464184ec20,
0x654d1b44f3a78c9344930f3a23e3271de0bfc6c14c2a674c0b638e34ae659685dc3026cd5672bd430a1863694606548ad057c800038a82b27b1f4654aabf657329e4d526514eace15d6f3839431a49522a213109044711908c713dc4e2680114bbb8770acc614308482e3ba3568461272ca94bfa4dd26c932498a4c1724b91,
0x6548aec59e000038a82b27b0b69b9a55095446c94b2fba116c6757c0af7530a99c000baf41593d85b47e2225ca9c35645d374a23d5af19358543c84b645f8c7118888b1de116b6fa3069d45f4abdd4c2a674c0b638e60aec59e05dc3026cd5672bd430a1863694606548ad057c88a654aaf400007150564f64168b688887d3,
0x430c6d28c0ab415f222957a133654aaf577926053052a4909800038a82b27b20b47186023bb4aaa496a0d505caa254e45d0d5a23e3261ad374ab5d61523a12db6382ee181366ab395ea1850c31b4a302ad057ca53254c22757a3bc9302982952484c0001c541593d905a38c3011dd88932a92314779b7d199530a99ce61181,
0x53ae1e9448464c2fb2aa77929854ce9814c13638e34ae659685dc3026cd5672bd430a1863694606548ad057cc84c0001c541593d905a38c3014aac7b6a961ef442d96a496223111092643f0f3a23e3262054eba75644b19952cbee845b19d5f02f7e31d2a9953089d7d2af76c71c695ccb2d3982bb16781770c09b3559c185,
0x479e4082118ed95984468dc8ee81d69914c825fd2d093749b24d12669314982e49722b900a603aa556b2c596a9854cf2ac952861830a6d25682be43026cd8c0ca9159caf500007150564f6416980a55ae418c9c62952244121e469634c177366c605b1c981000237c2d83ee1f10f90fa0dcb956465d3ce9e324d477a332495,
0x53c24b325708151211930bec77929919970a3721de4a61533a605304d8e3982bb1678177535337e55b2ae9564a9430c1853692b415f2181366c606548ace57ac84c0001c541593d87192af8c8144851eea622324c52dcb971d9acb165a0000e2b728c072ae8c8144851e6a120815705acac96f9b5b157aa8e671a72d9b4417,
0x559caf55682be55ccb2d5762cf00001c5415cac63205121479a8482055c16b2b25be6d6c55eaa399c69cb66d105c79e4082118ed95984468dc8ee81d69914c825fd2d093749b24d12669314982e49722b900a603aa55f2ae9564a95658b2d530a99c3026cd5672bd430a1863694606548ad057c800038a82b27b4ac232e9e5,
0x44572b157a29ad4e321300007149ec6021c605b4fa282d959c6d13c3046259928928294000013d87187d119a16a8cce3e7959384809007003c960cb785c955f17296e02f018e8c9e53a2050c522803d217f29a464c030203561a6b13f69ef4e8273935e9ae4898b2c5872b00c306143021773981c68da46cd8c0b6393032a4,
0x495b18d258a7f93b294866d0000eec65632c1969b74dbe6f61971bc6de5331199866b2b41ec0f7a309194230bee95ae4622352c29b7c6ed12c87f436725c92d898231d18c8d11578060c8348925e929c94c4a5a4556ba2d715f49ee5641820c01b2c88b1de116c6dd3b89d85872b395b0b0f5732cb57d2af74aea58899eaf5,
0x56f60ba053258899eaf5115cac55e89e1259c7780001c53010e30fa282c6f60fb91088744409f48c0833595b00e4ae0ac355eb38551cce326091c4914451256c634962a004eec6d256844652fa965290cda22100009ec7d13bb1958cb065a6dd3729b7cdec32e378dbca88595a80e4ae0ac355eb38551cce326091c4914451,
0x656ab0a39d9c14df21804a12b5d28294049fa4f5278bb15d82ebc4321d20e105ea27126c113a5315b6b175702c815ccb2d578ad257d2af7267abd44572b157a4ace4260000e293d8c0438c0b69f44eed2b774a83c11108893282b014b668b3598ee07603da1ff909c7723dd1b0b2d55966152588d8d3749f24eca6d96fab7c,
0x447519d5f02bd55f0b2c57babd14e2a5993da4f488c9624aecac55ccb2d909800038a6021c605b4fa282c442999c66a44b95c995d8aa0f4000221466a8af1ca0e2e570ac607603c110a8844449941580a5b3459acc8423b81d80f547fe4271dc8f7596a4b130b27cd3ba37a8da4ad93c304612c91fc9664a222bc63a3bc22d,
0x470c63b18aab2e27430a18baaa47089ba7a1b1e18c29f24dc2df56f8b7b0532b395eabe957b88ad5e843b21e2a0ca9a02592d39514e2a6b8d11578060c8348ab2112242be4a5a5392f42d793da4f488c9624aecac55ccb2d909800038a6021c605b4fa282c3bba214cce33595d2bb967e73315492ee0132b880445ae45a28f,
0x4f1433841e96b865e44b43a0e50fa64463311f047df2bd34e8535580f4e52f80007188853c5223d132392089045a578beb4448f71b083dd00020a905888519c20f4b5c6bc3e99118cc43ec44b182e5771930ed083a31670f3992b695caaee0d706b1624b2859fc61cdcc26a1420a9d5af18e55ccae4b54abe79316d98f23a6,
0x6562a5f4a5aa0c0b319d5f02bdd5e825c80429640001c53010e302da7d14162214cc84f53c50ce109a83441e96b865e548169912d10c8746e61f4e57cac644422151092bc3328f387643b11e88ee17d6c0a7b74aec52eb305749c7835c1f40d7cac54b2a5f5ef46757c0af757a0a3d6580000e2980871816d3e8a0b110a766,
0x4b5632f225a2190e83943ed1988fe47c01f7cb05f8015f08a9ad0cd80001c60e38ef28a74430e5112c3921c30441b245fe2fe044e580beb4448ee1b083b95c3c0e52ba33f19d80010547d144296acd784463310fb112c60b95fab00ca2ec46d529714b64213258ec07aa3e62138ee47bacb595ea9b08be2592cd133d5ea22b,
0x488c9625732cb467e33b5c3aa112bb2b15c1a9c40001c53010e302da7d14162214cce78a16e16ac65e548225cb0a14a888442ab025803cc2118ec87623d02120ee248ebeb6053dba57e2975982ba4e3c17f0fa06014b2a5f5c3c0e52bb2b119f8ced7bd19d5f02bdd5e82a459d898161c0000e2980871816d3e8a214f32779,
0x1574acc0e3e297251420d4b6a5c3258ec07aa3b91eeb2d65825952e42af88d059e92ccafa010462235c5ae45b19d5f02bdc99eaf5115abd14b2a5f221a54133c9dd65840e4604a8317da52de4c31518ba5380f0e125fd36b64f693d]

def c_S11 : List Nat := c_S11_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg11 : ∀ a, EntriesSat a c_B11 → EntriesSat a c_B12 :=
  autoCheckSeg_sound c_B11 13 c_S11 c_B12 (by decide +kernel)

def c_S12_0 : List Nat := [
0x634525a2af1558a9ae5401800b004ac834893f0d50697a4a7252d22a2d715f49ed27a43c21d911961cad8587ab9965abe957ba5752c422b958abd14d6a71959b21256ea5952f800038a4f63010e302da7d1442999e588dab52da97084264b1d80f5484e3b91eea97c00082a3e8a0b110a4f54269fbd0e88864510e50c172c3,
0x436f00823d92149771935e9918c358700384c62ce661a037006648af1873739b995beae356d2bb8dba6de56bac6d648b1259fab5561427613e89a854eb058cb16c0b685aa2e8092e4b8abe5360980b0518e8c64b080d8046793384862a3131950c28604bfa18baaa5b5aac519faa119609f34eea6f1376b875c18cee3692ba,
0x49ea44b305998e59119310d076835c1ac0d39cf8e1e6e65792b955aeb4b5942c2856628412c800038a16d1f80f98ef27d33e29fdc7dc447963910cd971a00c02f1559caf5958800038a16d33319707df2c68c692c48804424a1250527abb15d82ebc2f40003e89ddcccc84d1f3cb15e9d0c185fc1fd814f6e96191a8ddad1a,
0x6008a5f325cae000038c3e89ddd10a3353e9a23d15ed702ff1818c103944434b258a8dab154aaed4b900859faad55dcad73999b9c97245f52ca97c74c63b89d29c53e4acb1c226e13740a65beaded6f919d5f02bdd5e823a57c0f547b83dd7a1a5392c464b1dccac48424274ecc84c0001c53010e302da7d14161ddd10a335,
0x6570a5f962a76633abe057babd0474af81d8192c0001c51c605b4fa2777442999866a65c3bca124fa644b6b8363db2e5fe3031820cc4394965aea632718d10d130897473e39f9ccd5e4aee5a5acfc56a2a93611ae23372c600007142da6661f3197109244b6c7b65ccc41701f10fa87d8658330044e594c545632aede3ea5c,
0x58f238672a320d22ac844890af9296aa918a8c5d4dea7117931e129aacb1c2253a4f72c54eca5755ccb2d4dc26e814cb7d5bdadf12c52b104a27c94b32130000714c0438c0b69f45058777442999866a44b305cb34cb00fb5590000c04604425a29472b2cc7a6a221112ac096511748b21ae0d6069cdd26e73732b5d56b2c9,
0x522ac844890af9296aa918a8c5d4dea7117931e129aacb1c225393709ba0532df56f6b7c04a27ca58c99e93dcb153b29624aecac55ccb2d909800038a6021c605b4fa282c3bba214ccc335225cb3a5963dc1ed0f565904382160ee47ba99e541c4e9e866451d7976866a57417125e81c72cc11f2bf0bd834b2c52af8b6cf26,
0x56fab7c5bd82995ccb2d5f4abdd2ba962115cac55e8a71642466e4260000e2980871816d3e8a0b0eee8853330cd659eb3f5770aa4e6701432b92e958cde365abdb9836c1a966cae259828f11f08e95f0afc596133d5ea22b57a29654be3a631dc4e8abc03016b96145e05364bd0b08bd834b2c52af8b6cf2663c8e19ca8c83,
0x488c60833123c25a32c31278aa560ab3f5582b555dcad736f1cccdce45325c917d5eb2b100007142da7d1416221509a4f52259f4cf827ef3058e50cc72d08c74b3a58f2c62ed2af9e4c5b663cc68870c55e18aab2dca803019aa9bc62eaa91c23d0d90657448931e150699e4bd25392969151710b5c57d27b962a6e93b29b8,
0x5b943e04704b50d6a1625590000c04604426a29c72b2d37a6a22110a8896c20a5d660ae9968cb414bf2c64cf2f787aa3da5418f707ba3b01dccac4842427000071471816d3e8a0b110a66619c213507a5ae1f313d48967d33e09fbc88c60b1ca4b497d723c91c9c843dc4a038f1c7c00016d3330ce107a5ae1f319707dc6bc,
0x5676a590000714c0438c0b69f450588853330ce109a83441e96b865e3e62a4336c5a6ce36738188f1444b3e9cb59598b8f5c6ab187b83da08a99b4cd81533534af1542a5952f8000c0438c4429de4f1488f44c8e50fa660a1c90e1912c88608b4b5435d0f93734ac48ba45f0bc9b2d59caf500007142da82c1f81de4fa6dcc,
0x510a66619c20f4b5c3e632e112c7287da305b5e8c1011696bb78c2026573304b55560ad796a0a5d660ae90d99c7cdda4a0234910c8c0c0a65abdba5a52c72db9614bb45d05362af8b34ad8587933d5ea22b52fc66d5065364bd0b0a58c99e93da5892bb2b15732cb40b206e8ceaf815eeaf411d2be048ab02147acb25a62a4,
0x65b2daa442220cca32d72108ee07603d51f3109c7723dd958a97d33c0000e28e302da7d14162214ccc338426a0d107a5ae1f313d48963943ed182e5b11bb8c9c68ce424a061f30e9870c399689c78e3eac657484802340e90742cc0cec64f14bab01b08a5f8cdcb197bd19d5f02bdd5e8260587192c7732b1000071471816d,
0x596af6e96c1720b6cabe130167a4b32d69698a9233abe05ef2c39676af75672b6161e4cf57a88ad5e8a5952fc66d2a03025418ca9f872c64cf0cd4ae82e217814d92f42c27930c5462edad4a749ed2c495d958ab9965a07870930154e20000e2980871816d3e8a0b110a66619c213506883d16b16b865e3e62a40b50f1444b,
0x5b5b27b602cb1558a33f54240e59609dd4de26ed70eb8319dc6d259f19b962297d4b2b0e5732cb57d2af74aea5884572b157a29ad4e32b36424adc0001c527b180871816d3e8a2165b4f4d442a2215812c0202108c7643b15580a5c8124241dc2b5d660beb87caba436c1b30bc9c7cdda442365917648e4a0234910c8c0c0a,
0x49664a222b9c156149414a024f03a4e1e9362b81640ae6596afa55ee95d4b1133c4572b395b88b55e818036591163bd2da5672bd656321300007149ec6021c605b4fa24f496dcb1cb6e5da92e2af84c05828c746325b31a22af01b808cf260180cd5c24315963320cae89125fd0c5d552a834cf25e929c94b48a8b885ae2be,
0x470c3844dc2df56f8b7b00016a0ed47c42d50cd65bae125362fe9552e826d6ab1536c33f54226f1376b875c18d8067725a72a320d22ac844890af929694e538a9ac0003323e89ddc9ea7db3e016ae5b8e950782221112650560296cd166b31db0ee07603ff2138ee596a4b130b27cd3ba37a8da4ad84b318e4f0c1188ff21a,
0x510a8894430e407243943bb20b4c172df33927d47c71b496ecb7050824b5943ee960aae52352b54e1e6ed8c3076836725b130463a34455e018320d22499d4bd253929691516b8afa5b61820c01b2c8744458ef08b65b4c8495ba9c54d6b0e5672bd55b0b0f5f4abdd2ba962115cac55e80000e293d8c0438c0b69f465bcacb,
0x638e36690f17e86ba3371b50d8c67c95d8d8a7713b000041513d8fa038e3021dd905a7d240f21310785af9708234bc6ac555fb809b6c6381930d88744aca4d9be5d3a49b15b4ada16ce05d4aea760bf521e19b8cfa4260004151f4105a84c2d7b460b4c32e16dcb8246a101441998158064b3368f587a83b91ef000105438c,
0x54b83e11ea992c7603e51ed8edd7d702697091789404b1247118596b2df8d8c60d3b89d84b1133c99a93f4a0250430017e0bd0915604fba8ceaf814b2c575582bd5886c4b22308b527a1c6138c63a434b0a56ba9dd7d2af7115cac4452af458b07080001c527b18087187d01f39dd905b2e29308234bc6abf3168e5a3652e0,
0x47fecb530b12c59609f34ee8de899eaf5115cac55e8a590000714c0438c6f60fb911e885440a2187203921ca1dd8b572e462a48d5e9aa5c3390f847c03cc1dc8f987a4cb530097d09632b84f9276415a09f267abd44572b157a3ee94b20000e29808718dec1f7223d10a8af4430e407243943bb0cd65c6ac033b220c235235,
0x400082a1c6221514e8861c80e48728776416213107e60b97380e4ae0ac355eb38551cce326091c4914451256c6353f849e8cbc6ca4dacda00013d84fc65632c1969b74dbe6ee37b0cb8de36f28e38c086663bb0cd0b54664973465d3a89d100013d871c60419a16a8fa72e556019d910611a91aa970d163fd1fe0fec7cc3b9,
0x438a4f63010e30fa027e1f3b78dbbede54451dda5d4ac609584041ce681330194400038c442a22513a38e1c80e487281179748f955986765c5046958c41d0ad84407b43d53571ab4cd866d5603ee80006021c6223d10c88a3020e407243943ed1828ef211008b4ba15806b4441857646a40e20a10994b864b1d80f547723dd,
0x5814c25607c65dec0f979744b9c92e4b197346c65c92e3971257575ebb05d8a4f127e9404a0a50830017a11d2be04f6b1f1522ced4b2eb31ea99b483a6ae5c519d8234ac60ad9ab422066c7a74ba5896245581315d560af5621911927a1c6138ac5838422d7dd46757c118e90d2c295aea775f488ae56222957babd2426000,
0x64f6c8757c2c0962cb3b56dac5d5ccb2d578ad257d2af74aea5884572b1114abd099b2de57ac84c0001c527b180871816d27a4bb493d1b28c6c9b40004f632b1960cb4dbe6ee37b0cb838e30219986686602d519925d8c0a1f32b159609bc4ddae1d7060001990e5070ed7b19a16ae5d6acc6042fe47cae12562a6d5368b6f,
0x58111978d92b15f2eacc605309581ef6097410989632ec1f2c6c65d644062a4ba8d686765c50574234ac620e856c2203d53571ab4cd866d759bd3a5d2c4b621b15c38c44652cbee853cab015209c448a23a116c6757c118e90d2ce1614aeb56b9cece4e71837c85f9284a774a0a50127e93d5d8aec175e2190fd879438417a,
0x53b21770bea5324260002d40f987e02da27aad516ec3e21f20cd65deb702e62b280f6b6c5b5c979adf25d1b78e846c8db11cf0db86c119752cbee845b19d5f0463a34455e72a00c1e48c8348935a151aa834bd254129c94c4a5a4556ba2d715f4bb44532de5f4abdd2c422b958abd24260000e293d8c0438c0b6cbb952c49e,
0x551a97a4a725312969155ae8b5c57c73038d1b48d9ae147794605b1c9824c0cbb961cace57aab415f2ae6596abb1678be957ba5752c422b958abd24260000e293d8c0438c979465d4bea5900013d85b455019a16a910b2f11c7b6c43d217f8c90e300003323010e307cc65c1f813d56a8b685bb0f90b572f08c985fc40ef24,
0x477017e8de05f0d9644365acb1986519b35f1a0245a2b1138ac59690ace267abd44572b157a04b02e0b905c8ae49260931499a4d12fe9904d3a6a14c0a00213a77526ecda0000714c0438d0b696aceec44b979ab5d61510412cc64e4b818a13008a48c518c8c7477845b2f16df4bc25df1a22af00c19069120c306142fa177,
0x551cce320b902079e4235660ee045318e979889d9b4b2d56dac5d5deb435f4abdc99eaf5115abd025814c0b52e41722b9249824c526693449b25a12fe9904c8a800c823a8213a77526e6090592b15376ca09792e0d70e95d958a6f13e60000e293d8c0416d2d59dda5e80392b82b0d57ace1547338c7de4081e790d4846acc,
0x53229a74d42980d8297f0b927714005ee1a6a7cc7704255660eda5e89315c8909d3ba9335c82e4926f2f200007149ec6020b696ac8972f673bb205586e76831a64132200027b0e345007773bc1e0cf3827c97aab0c06ece12b60fbc85e68035e11d497c6f939c071042acb5221911a3205123509040ab82d6564b7cdad8abd,
0x42e02db97c118e3206e72762b5d61521a8c74bd84523b85660eda5e84274eeafa55ee22b958abd1720b915c924c52669375304bc80001c527b18082da5ab97bb204024dee00a4bd443a19187cc6f02fc6d62571100d9673e22692c4886af265a9b9d6972c661a30ca336ad715ac8b5560ace568abfc99eaf5115cac55e8990,
0x55d71a58d32ce258cc34619b0ca33629e916c63844eace57aafa55ee22b958a69d350a60356a5fc2b822957a000038a38d0b69f40eed2fa8c985f82f80001f31f40eec3f01f00f887c83ee5aacbe48866cb91e46a23261ac7cbab395eb2b18cdcb1a4260000e29808bf85fe30035c0c08d921f319702da6661f00f887c8b56,
0x6378a960bf1cb88e46cb23092c08e84435672bb167895d958a69d9404cd57a83b81d52fa4ea96c86209f1000071471a16d3041f40fb47d219c213107881a1f80f807dc843413b730aa27e33f419965f8b0a56bc868dcf18e231c8b55eabe957b88ae562af400007149ec8870b69118ccf2fb8c690fc882443365cbe494c728,
0x44f627158b2c7d59caf5568abfc2581373568570d8297f0b946c65cb037642109c8343d35660eda5f49315c8c6e526c9375c82e492611a661a469658c9a861930ce3372fb114c6d25eeca007583a9266af4530269e5e40000e293d8c0416d225cbf558a8817d9aafd4c8db630b18b46cc35d19e88086f63a21cb0da86c633e,
0x47cc3f00b898207d884d97fac289d921a8c8463a5fb2fb114c6d25eebe957b88ae562af4499a9819400eb0754bc80001c527b18082db2fe36b06448992f58c68874358a578c9c8f25f85ab5f9019cb1ae12175a7c536a9b45b78bd45d31b28cc129a5f073e3941ba55e4aeb3739b987fe3f25a5ace15ae68c3400ad453cab0,
0x400a27a3bb4c0957e6382fd0e886c6beb0d7a2857920000b89fccc103ec4261f4872444635e0ce16ae3ef980a2465584435672bd65621850c31b4a302ad057c800038a16c3e8372e6004ac44792c484719365aab3040e42726788ae562af43982bb1678177366ab395ea1850c31b495a0af90000714c045fc2ff1800c08d92,
0x5678be957b88ae562af4909800038a4f63014c102fb30200e14ed57ada14e608703561920f3a27e3273013a02bc8dd2b4b56b8ad55606d7568abfce34ae659685dcd9aace57a861430c6d25682be440a7305762cf00001c513f13d07cc8874558fc02e27f33042130fa43922231af067044b981ab0c02452f66d00004fc280,
0x438a4f69838b695925655aa2af4a62013561cc15ad8dee00013d84fc4f41401e64f427880021dda60cabd299a1ec02e0003d080109dc279982ac289d921a8c8463a60644698040dc99a22908b46d23049dd97f881484a7306514605b1d2fe36083ad940a604d3a64532097f4b424dd266b925c8ae402e41120754bc95eaaec,
0x4b02b3003c011807eae97093a08e3cc050fa2b1467f25854240e54009bc4dd8cec5662598da29c54d6b4b5850a844c0236114abc95af2fb39f9b9e3024c5231a246340ea1613b08196644321e2b18d843b94988ed255ca764d4a64d32498049da4e974ab9f5cdae5c86e3b39822be161cb3b4ae933d5ea22b958abd2426000,
0x64f696215f0afe60e95d958ab9965a0000e2980871816d3e8cc25d46e121920c1e52e3277d0c961bb3279130090231918e57f2c397d2af74ae88ae5629cd4e727eca949ef166889d5e8ea85414c1e4260000e298087187d12254c21586e7673bcc1a0c6dee1900cd45de3021932b286642fe2e09618b965da2cf2af96bc294,
0x55984261f21ad0cec6565c505742340f256305c483a1101ea9b04d5c66c336bd389632e98c6b12d886c570e3111856a29e5580a904e224511d08b633abe09841109d50af557c2c0962cb3b57babd139a9ce4fda81d41254a4f78b34384baf5d82ec527a9414a105e893a94066daa095aea7759c2bace4e1fb5a5abc8e7c21b,
0x488c2b55580a904e2245116c6757c118e94d08a6612b4b5792b5c93a73e39c1be5284a774a0a50127c93d49e2ec5760baf10d884038417a93dabd5604b1659dab6d62eae6596abbd686be957ba5752c422b958a7fd40ecdb15f0afc44ea82983abd00001c53010e302db30a751b84864830794b8c9df4328e92c0f707ca3bf,
0x44806e78c646388c722d57aabf961cbe957b88ae5629cd4e727eca949ef166889d5e8ea85414c1e4260000e2a21c2da7d1333cc31c289824c0cc292ba9629588af857f307909800038a6021c64c2d57e64030717801b60b10432b15814c25607bd8084c6b40aeab182e211036099b1e9c4bd23992c65d318d625b10d8ae1c6,
0x652e9cd4fd8cb251d30d7544be950456d4f78b7660e0000e28e342da44b6e5cc3888718d365aeec2f919322f86b959d2b18d330d234b2c64d430c986719b9864be95053074d39b9cdd26e656baac15eaa602531ca15d6b3814f1ab52fe15c000071471a16d2259f4e61ae12751ca5e4b032412c8c1c64efa158537655ae260,
0x482e93666daa0a60f213000071471a7d141e207907e3ea33020b106a33805bcc4157e6092f9978c16409b043800105482e4218cbe61e73810912f232718d83b10fc886ace57aabbd6872b18d330d234b2c64d430c986719b986298134e4a63942bad67029e356a5fc2b85d503fb849d482ea55f3c985fc3011920c9d39cfa1,
0x48349361e9a4c08189341e5a4d634cc348d2cb19350c32619c66e6192fa5414c1d4c09a7000071471a16d305912e624ac50678350c6463755f978e4c2fb398825765629ce4ffaa0a60e0000e28e34fa284c41e206903c83f1f5198105883041a8cb86713110573ec8c0295d4b14ac53fe54a4f78b3444eaf4265abd41d80ea,
0x59b6a82983c84c0001c530105b66265ff5c482a550cb85988cc3c8d26ed254118436d18d8de468c2f8442365cc39d46e127520c905fc2ea1838c9c602fa194bca3a61a4a63942bacdce4131f92ce15ae6a13400a7956028f138ac59658ace57aab6161e962958a73539c9fb50095293de2cd0960530d5a97f0ae3aa084e937,
0x5b1c6fa56dac5c2ee6cd5672bd430a1860c41b4a3033135682be4a68018561a6b92269ac165a6bc5869ef983800038a6023e8cc51d46e12192496252e307193be844b2dd958509804804ec8c6463a3213129862b30770ea897d2bf961cbe957b88ae5629cd4e727ed41254a4f78b3444eaf45c82e45724931530105d26d30b,
0x5260b925c8ae4025930b58b2b395eaad057cab6d62eae6596afa55ee22b958a7353a0a0966d889d5e8ce15413a30a68018561a6b92269ac165a6bc5869ef983c84c0001c53014c5632027128d1a015d24461f91c848861c50f9a24483519356605fc770b16958a824258b905c8ae492629684b5a5fd34e41749b4c2d9b6a82,
0x40001ca98b88a66191818c7467d122bc3147ba85d4c44321e10ed2632ae53b26a4767315113aa0940f307115933e562be957bacb15eaaf4000071662cabe2cd96f435a1e9450464c38a3f25661ba5ddcad73402ac04e231d180c63a53a22998a062030c1850bb9c68df46d2366c605b1d31320ba98134e97f49ba4d9264931,
0x662d21300005b4fa24f6415cc955af323000389a649180990cc5e64132200023826470d298b800088f3226ec4c5c00044b990b60662e000222cc8167d3170002f4663eb3398b800178131e597cc5c000bc398eacae62e0005d14c7161b3170002ec2636b0898b800173d31a580cc5c000bbb98cabde62e0005d7cc6230b316,
0x4668604304044e656beb19fae1c6773220001f44cc46bc1f618207245ab995134631ec50567cc5c00088446fcca559d1ac55ca53242732198b4c900002da2d413d466b3288c709698a11b736511166433229904c6c00016d3e893d8ccedcb993c6e15d0ae44bc25dd2eb316000197664c72c6df8a9a35ca67530a9ad4e331f,
0x484c9e14df36d265b32b1dc0ee499cace0bf9b266533284b129c663f32198b4c8c00016d3e8a0a8cce88433113d4c0860b9972b00cd48891eeccaa33c9dc98bcc800007d13311af07d860b3040448b5732d231918233c9dc98bcc8000066733296ae65866d4f026f5b6932a077993499cace994cc8c0007d144219887d84f5,
0x4060ac348b244857cb5d48aa5e85aea719098000c0416d3e8a0a8cce88433113d4c093312880a3a35718e5738a98e2e72d24d12cd3c69e198ecc5a6432139914c8263e0000b68b68cce78a1c7ccc0e5820715332d6322ccb12d4cb13ba9dc98fcc8662d32298d8000c0416d3339af0ef260430516ae65e2a68c89cb45464b3,
0x471816d3011f449ed33470a25ca665329221111a64e95d4b14c9664d213000180871816d3e893d8ccf3332880a3a35718e5738a98e2e72d24d12cd3ce9e59989578060ac348925e922c9155ae8b5c57ca7198ecc5a6432139914c8263e00030105b4fa282a333a210cc44f59994cbe30932e2672b3a652a83994258a66055e,
0x40006021c613d109933870a0af92c495d15fccd66692139934cd800038c30105b4fa33378dc2ba15c89744b9a5c662c0001f3ccd92c2dc010185fc302e143961b252e42a68d9c6b94e29ce15f0afdb44cdb5414cd264d21398fcc580006021c605b4fa282b99ac3f44b49e48c713ad7d119071c4cce6493209914c86636000,
0x636622c8d7299d4c2ef299bcc8e66d326909cc7663f31e98ccc5e62d318000180871816d333a0ae676e1203801e4b785c955f3c9980cbfe5628cf924692f5c32e086743242de80005b47d019a154d9becd11961528fc87f22d4cce840adc74ea9cb054d33698f80002da6672268fb89e884d2a8cce5c289664b04cda64d213,
0x435af5c2cd9a91c344a11ad9c815961f120c8e51bc4a6a4afa4a1244b795bc2dddc2933a2de88143d23251920bfa326e2918e8c9c6023b5101a6b253acdb541274139c9cd165b70e6733382020edcc9c3b21d8902c774df465ab6d13ca9e125986383021772231110e2c72d3961b557a66c93650a4454c298121a29db78be7,
0x451d1ab8c72b9c54c71739692689669e74f2c6126793302af00c158691299425e922c9155ae8b5c57ce144b12576676ef299bcc7662d321909cc8a64131f99b4c980006021c605b4ccf33d6d9371454c289453c6449ce3871d089686c8db14ee0e7870636098fcc7262f32198b4c926360000b69f40cce4f52d5ccf0dd0462,
0x42f32f13899b303582bf5722b3d5062be6e4942899e1b04ee2761c282856e709692c495d0d3c63a35c6ea453c605b1d33d99f3bca62f3239904c8a64331b98b4c7242732699b0000c0438c99fb6d13b89d870a09692c495d4f2463a35c4eb5f44641c70ef2991ccda64d21398dcc8664532098b4c900006021c6199a67c510,
0x41d425a1e9893231c8a78c0cd0926133f98d4c8264532198bcc6c0006023e8cd0e3204462691b2959d3419a025a267f32100018082db34244c463899ec50567cc5e64332299000010548df9a0afb03024445f39b24d9518e1dd46cc458931559221926733f990cc8a64131698c0000c0416d415cd0088417e448464c88a1da,
0x6692b9b9a200007233485cbcd1000038f9a38ef26880006cd4d1876734400035c268ac9c1db2a0a5f33430ed05e4e26ca53662b90a4334128506c050a24c15188b1b9c25a0d3c638dd48a78c0b63a68493199fccda63931a98fcc6262d31b990cc8a64132398b8000c05344211a7395990fd1dc2e41722b92498a4cd26e0eb,
0x66a93530000cd66acea69a3cd126a400044ccd54cab3469a7800115d3545634d4a69134c9a5cd2a68f3490000e2a6a69319a2800071b3521da4d140006059a8a9da6880004434d41301344000044a69e96e9a2000110934e4b6cd100008759a6a4ee6880001c4cd312753440000e1e696ba59a2000072b34a5cfcd10000393,
0x66bf35d0001afa6c025a98dcd7400082c9af869e6b80001f1cd7a31d3209914c866b60002244d74dd53239ad00016af35c453cc5e6b4000226cd6e30335800005c26b4d8e9ac00007e33598c811189a46ca5674d066af3219a700002db3588c811197d06ca8c746cc4593219a74c8a64131698c00002da82b9abcae269d34a,
0x66dc6cc9ad4da4000b549b6ab926d00004694db09a534e9b38000d8336b2884d826c400071ccdaa683361000237e6d250a9b24d80000e189b4133e6c336000038966ce1b09ae4d7c0003ef9b327726be0002d5cd9450b31c9ae800103d3641264c6a6ba00040d4d8c51d31d9ae800107f3621164c626ba000415cd85b9d316,
0x66f536d9ba80009ef37b21e4dd000065b9bd11566c737300019966f244f9b98000caf3780ed4dc00003e19bb92666ab36f000377e6ec4639a84dbc000dcc9ba911a69d36f000372a6e84569a6cdbc000dbb9b99c666b536e0002da26e41799b680007cb371389cd6a6d80005a4cdc23213219b58000ccd36f573cda80008f3,
0x49293769c0ce000013820f34dca6fe0003c54e063113369bd4de66ef35e9accd6a6fc0003304e023793779acccda6cd36d9be80007d537f220cdd26f8000331cdf82fd36d9be00007db37d8da4d1e6ad3659a8cdec0007d19be07a092d1938c485f08b8a824e6cdca6ed3369accd9a6ef35e9b8cde26f335a]

def c_S12 : List Nat := c_S12_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg12 : ∀ a, EntriesSat a c_B12 → False :=
  autoCheckLast_sound c_B12 13 c_S12 (by decide +kernel)

theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg12 a (seg11 a (seg10 a (seg9 a (seg8 a (seg7 a (seg6 a (seg5 a (seg4 a (seg3 a (seg2 a (seg1 a (seg0 a ha))))))))))))

end PEqualNP.Outside.V_meta_75396__k8.CorrectedCert

namespace PEqualNP.Outside.V_meta_75396__k8.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [4, 3]⟩,
  ⟨.or, [5, 3]⟩,
  ⟨.and, [7, 2]⟩,
  ⟨.and, [8, 1]⟩,
  ⟨.or, [8, 1]⟩,
  ⟨.and, [10, 6]⟩,
  ⟨.or, [11, 9]⟩,
  ⟨.or, [12, 0]⟩], 13⟩

set_option maxRecDepth 4096 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403814971080362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [witness, FanInTwo]
  · decide
  · decide +kernel

end PEqualNP.Outside.V_meta_75396__k8.Witness

namespace PEqualNP.Outside.V_meta_75396__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem cofactorRow : ∀ r : Fin 32, rowFun 5 Core.g r.val = Extra.g r.val := by decide +kernel

theorem makeUnique {b : Bool} {M : Model}
    (ex : ∃ d < 6, M.op d = (if b then 0 else 1) ∧
      ∀ j < 6, Core.readsPin b M j ↔ j = d) : Extra.Unique M (Core.pin b) (if b then 0 else 1) := by
  obtain ⟨d,hd,hop,hu⟩ := ex
  constructor
  · intro j hj hr
    change Core.readsPin b M j at hr
    rw [(hu j hj).mp hr]
    exact hop
  · intro j hj i hi hjr hir
    change Core.readsPin b M j at hjr
    change Core.readsPin b M i at hir
    exact ((hu j hj).mp hjr).trans ((hu i hi).mp hir).symm

theorem endLower : ∀ t, HasCircuitSize 6 Core.f t → 8 ≤ t := by
  rintro t ⟨C,hc,hs,he⟩
  by_contra! hh
  have hs7 : C.size ≤ 7 := by omega
  have h := valid_ofCirc 6 7 (rowFun 6 Core.f) (· < 64) C hc hs7 (fun r _ => he _)
  obtain ⟨N,hN,hpad⟩ := Core.existsPad h
  obtain ⟨M,hM,hn,hpadM⟩ := Core.exists_nf_with_pad N hN hpad
  obtain ⟨W,hW,hnW,hlW⟩ := exists_nf2 ⟨_,Core.valid_trim hM hn hpadM⟩
  have hO : Extra.Unique W 3 1 := makeUnique (Core.force_reader (b := false) hW hnW Face30.unsat)
  have hA : Extra.Unique W 4 0 := makeUnique (Core.force_reader (b := true) hW hnW Face41.unsat)
  have hFull : Valid 5 6 Extra.g (· < 32) W :=
    ⟨hW.op_lt,hW.not_eq,hW.s1_le,hW.s2_le,hW.so_le,hW.w_eq,
      fun r hr => (hW.out_eq r hr).trans (cofactorRow ⟨r,hr⟩)⟩
  have hnopad : ∀ j < 6, ¬ W.pad 5 j := Core.pad_bad (b := false) hW hnW Face30.unsat
  have hex3 : ∃ j < 6, Extra.reads W j 3 := Core.pin_reader_exists false hW
  have hex4 : ∃ j < 6, Extra.reads W j 4 := Core.pin_reader_exists true hW
  exact CorrectedCert.unsat (Extra.aug_sat hFull hnW hlW hnopad hO hA hex3 hex4 CorrectedCert.rows (by decide))
end PEqualNP.Outside.V_meta_75396__k8

theorem PEqualNP.Outside.V_meta_75396__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403814971080362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403814971080362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75396__k8.Witness.upper, PEqualNP.Outside.V_meta_75396__k8.endLower⟩

