import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70886__k8

namespace Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f (x : Fin 6 → Bool) : Bool := (18369882640270158506 : ℕ).testBit (tableIndex x)
def g (x : Fin 5 → Bool) : Bool := (3937060992 : ℕ).testBit (tableIndex x)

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
    have r := h.out_eq 34 (by decide)
    rw [he] at r
    exact (by decide : ¬ (false = rowFun 6 f 34)) (by simpa [Model.sv] using r)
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

def pin (b : Bool) : ℕ := if b then 1 else 4
def prow (b : Bool) (r : ℕ) : ℕ := if b then r % 2 + 2 + 4*(r/2) else r
def pf (b : Bool) (x : Fin 4 → Bool) : Bool :=
  (if b then (60136 : ℕ) else 51328).testBit (tableIndex x)
def ps (b : Bool) (j k : ℕ) : ℕ := if k = pin b then 4 + j else if k < pin b then k else k-1

def pinMod (b : Bool) (M : Model) : Model where
  op := M.op
  s1 j := ps b j (M.s1 j)
  s2 j := ps b j (M.s2 j)
  so := ps b 6 M.so
  w j r := M.w j (prow b r)

lemma pin_lt (b : Bool) : pin b < 5 := by cases b <;> decide
lemma prow_lt (b : Bool) (r : Fin 16) : prow b r.val < 32 := by
  revert b r; decide +kernel
lemma pin_pbit (b : Bool) (r : Fin 16) : (prow b r.val).testBit (pin b) = b := by
  revert b r; decide +kernel
lemma pin_bit (b : Bool) (r : Fin 16) (k : Fin 5) (hn : k.val ≠ pin b) :
    (prow b r.val).testBit k.val = r.val.testBit (if k.val < pin b then k.val else k.val-1) := by
  revert b r k; decide +kernel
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
  let p : ℕ := if b then 12 else 1
  let q : ℕ := if b then 14 else 17
  have hbits : ∀ k : Fin 5, k.val ≠ pin b → p.testBit k.val = q.testBit k.val := by
    change ∀ k : Fin 5, k.val ≠ pin b → (if b then 12 else 1 : ℕ).testBit k.val =
      (if b then 14 else 17 : ℕ).testBit k.val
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

end Core

namespace H4
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (51328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x84c0961282484808e0002304508810c000420821001f80007c0f4000000000f01d83a0720001c03706c0d4000000680cc190000620c01782e05a0b01582a0520001402704c0940000004808c110000420800f81e03a0700d81a0320000c01702c054000140260480880002003c0700d01802c0500901001c0300500800c01001,
0x87f0fc1f4000000000003e0000000003d8000f41e43c0000001dc000760ea1d000000000000000000001cc000000001c8388700de0003706d0d81ac35069000000000680ce19800000000000328640c6188000000000003086000017c0005e0ba1702d85a0000002c85800015c2b000000000000550a814c290510a013c2704d,
0x800172000000b80002dc5b0b51682cc590000002c4580af15c2b4560ab000000550a9000000540a714c0000000014a290000a31442840000014027c4f09d13826c4d0000002644c0970002584a80000000000094126000000001240000009112023c4708d11822c0008a1122204388610a0004200000020c4108100000000080,
0x8e5000000000e41c600071000000000000e1000000700df1bc3746e0db1b43646c0001ae3586a8d400000069800000000000d21a2000000d019e0000000019c000668cc00032c00000000328000c919000000000000000638c618a310000c3000000610c11802fc000be0000000000017a00000000000000000000002f05d8ba,
0x800216000000002140000000000042400108000000000000000000010720c0008290420600000000000408001012003fc7f0fd000000000000003f07d8001f4000000001f2000000001f03dc000f61ea000000f4000000000f31e4000000000003c400000000000780ef1dc3b4000000003b0758000003a8748e81ce39800000,
0x80025a4b000000000000000000004ac9500000000094800250000001270004980000024a0000012400048c911212400008f80023c4740011c0000000000000046c0011a2320008c0000000008b8000000008b00022a00000000000000000000004500011300000000000000000890002224400010f000438000000000008690c,
0x9642c6588b0800000580000002be000000002bc574ae15b2b4564001582ae558aa9542a6000a91512a053ca70000005340014c296528a494828e518a2944286508001412804fc9f0000000000013d0004f09d93a2720009c0000000000013726c0000000026a0009a0000004cc0000000000099000000000001312604bc97000,
0x9a000067ccf19d000670cd99a332000cc1970000000019600065400194326648c899031e638c680031862cc518931061c0018630a000c2000306000c11813005fcbf000000000000002fa000000002f85ecbd179000000001782ee5d8ba974000000b98002e4000000002e25c00016f2dc5b4b60002d65a8b49682ce59800165,
0x800000754ea0003a6748e88003a073c00000000738e6800398000e59ca392000e41c738c714e200038600000000000000000000000000000038470400000380000df8000006f8de9bc3766e8dc9b836e000db1b5368000001b33646c4001b035e6b8001ad3586ac000003546a40000035069c00000000698d29a400068cd11a1,
0x9fe000000000003fa7f0fd80000000000000000000001fa3f27e0fb800000000fb000000000fa9f43e67c800000000000f89f00007bc001ee0007b4000000007b0000003d6000f5000000000000000007a4001e83ce798f29e400000000000000000f19e2000784f01df3bc774001dc3b6000ed000000000ec8003b075ceb000,
0xa2400088c002224428810fa1e0008740021c00000000000000000000004360010d00000000000000000000000004320010c00042e8590a8000000010a213424000000004220010800000083c00000000000000000000000000041c83506000000001058000000000020a4120010400040e81902a0440600101201400000ff800,
0xa4b000001250000000000024949091c0000048c91522000486908000004829011f8000000011f0000000011e8000000011e23b000000000000000011d2394708dc0000046c8d51a0004668c8000000008c4000004608bd17000000001168000000000022c4568a8000000008a51400000089c002260000000000000000000225,
0xa7f4fc0013e8000009f13da7a4f29e0002770009d93aa744e6000002724e29c137a6e4da0013626b4d49a5340004ce0013300000099532000000000000004c698930a600000012fa5e4ba97000000000000000004b6968000004b2960000004ae000002564aa9512980000094928a500000000024f49c0000000049a0000024c,
0xab5568acc002b25620000000056000000000000abd5700055aab000000556aa954aa800000153aa654aa9000000000000002a3000a8800000000a84002a053ea780000053aa7000000536a694ca9852ea594aa9400000149a92522a4147a8e51a0000028c516a2800289000a200000050ea180000050aa1141800000a0940a80,
0x800000bcc002f25e2bc177aee5da001762eb5d4ba574000000b9c000005ccb95722e35c400170800000b816fade000b756e2db000b696cad85aeb596a8005a800169ad25a2b40002cf0000000000059cb35662cb59400164ac858e0016300058ab1161ac200000160ac057eaf95eabc0000015daba000ae55c2b756c00000000,
0x80000000191800000c8990b200000000031f63c0018eb1c6360000031a6320018c31762cc558a313000c4800311000c4187b0e61a00186000000c2d85309000000000000000000030860e0000030660a0018230360400180b00000bfc002fe5fabf17dafa000000000000000017c800000000000000000017c2f75ec0017aaf4,
0xb4c696d2800000692000003480000000034768c001a2800000d11a1b4200000000000000001a0b400000000000067e0000033e67acf0000006760000033a000000003396700019b800000cd99ab3400000000333000001993316600000000065e0000032e65acb000000000cac00000654ca59400000000193800000c9992b24,
0x8006d400000000000001b4800000000000006d000000000000d9db3000000001b2b6400000000000000d8c0000000000000362000000003616c000000000000001af800000001af35d0000000035c6b6d69acb586aed5800000000000000006aad51a9800000d4800000000d45a80000000000034f69cd340000000000000000,
0xba4746e89d0ba073ee79ceb9c00000000000000e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2c0038a712e21c3b8670ae11c1b82702000003806fedf9be800000df1bdb7a6f2de1bbb766eadd1b98006e4dc5b80006de00000000000db800000000001b680000000000000000db000000000000000006d600000000,
0xbe07bef78000007baf71edbda000f65ec3d77acf55ea3d300000000000000000000007a4f45e83cf79cf35e63cb79400000000000001e4bc878e000003c678af10003c3784f05e000000000000000000000003bf77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab00000000000000001d53a9750e9dd33a5,
0x80000000000000000000000007faff1fd80000000000000000000003fa0000000000000000000000000000003f97f00000000000000000000000000000000000000000000000000000000fdc0000000000000000000001fb3f57e8000003f37e4001f8bf0000001f7bee7dafb1f5bea000001f4be87cef99f2be4000f8df13e1,
0x80080f0180000000000000000001014004048060000000000000000000000000000000000000000000100800000000000000000010040000000100000000000001ff800000001ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081d0360640b0000000000000000000000000000000000000000000000000000000000000000000000000040a81302000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x800000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xc176bf8a207800763059af62881e001d7c156b98a20780075b051ad62881e001d5c13705eee0700056b049c0fbb81c000d8c11701eee07000147041b7fbb81c0031440f6af889ab30e455895ac0066e0d0937e276b3c79c183a6eadd963e296b5d49c206e6f6ea98ef8670a289bfe1b6b7875aee1f6c1885b262b6cc003ddc0e,
0x9ab717c79c1f52708eae098a38206c608bc6842eb60a7bb81c003c3aa7846dbb1440f000f221136dc5103c003c6842db31440f000f161036bc5103c003c383edab1440f000f020f369c5103c003bf83ada31440f000ef60e367c5103c003bb836d971440f000ee20d363c5103c003b7832d8b1440f000ed60c361c5103c003b3,
0x9a77846bdc79ad71a6adc5f1e707d49c22a78466c608bab827eee07000f0eaa6128ea34401e5ab2734af004f00335ee3cd6b8d356e2f8f383ea4e12dc1f034ef08d4bc4142c96db1eb363045d8c16f7703851c1075f054007875522921231e95e35c5200334401c4fb50142c84d4bc334ef04d2bbfb9e876da1e835ee3cd6b8d,
0xaaf7186adc5ab171c6b5c6f1e706acdc81af71fd49c21b1822eae098a3820eee0dbb8834ad609000f0f09c039a71b2695f21a37c72b98f0a400627da30a165a6a5e2dc94296e8fa9af71e6b5c69ab717c79c1f52708a9e11aa984a6c608bab82628e083c083cece0bfbb81c003c3aab84c01cd28d8346f8e5731e149090d4bc4,
0xa7b7125ddc478784e9fe1517b8520003816e2e05c8ba2724e89d93c71f85802d58bd055ef3d56bce556f3554bcc54ef2cd73d456b04bddc0ef0f09c002b2856dfbc3c270009fe1537df0f09c0017b852df3c3c270001be14007352368d3be534af90d1be395cc7852003142cf44fb38b8482ae0a0555802d55c2655309553c23,
0xbd582e8c8040000068a086b98216e568b92000edc887b73001c7987b1300882906c3045d0500800800041802003450435cb90b728425c951723e01db910f6e60038f30f62201105c2f010844a020f27e8349f20b27a0010953485c0293ebbe4f6ef53998c4ea6353b98e4f263d3fc2af0f09c00070afe5e616bbe4f8028bc006,
0x8062f30b509b7421edcc03b72e3f0b13c98f4ee6393a98d4e6630ba88d2e6230b888b2de22a4cb14914bd2412dc8fcb3a3e2c9afcb123d2c30d400836b162f70a437c28000ddc383796f6dfdc3b94b3b0c80210b03e41dea9097ad06d1d80800000d1410d73345c908076e443db9800e3cc3d8b80441483107c310084240a907,
0xc21056430021077aa425eb10b7ae1c5f73852032f59d38620d2f99f0a47a282c91d1924883492d1b24c83c94d1f2541be143bb836aca15fbb81cee20d00035e439089770130cc0210d06041dea9097ac42debc234960200000345145c9121001083e18a0d86082e178054cd4d21732d1a8c785d316146c484b310124c3847176,
0xc881651ec4586f850001bb8707085c61b8020dabc435ac39102c63d88a0df0a0003770e0e10b7c360149f5df27b77a9fe1578784e000382724e89d93c17986a0108580e2120348380c8248a486b9a00800004c330068a18708e00edc887b73a2e488001afe3c8463d97786800835af40dabc6458ba9102d98fa4b63891e11030,
0xcbe67cdf8794b665cde874cb264cde071cb06441c5f70a47a201db910f6e74d2172136e81be1417b852aca15fbb81ceb60a3af82aece0bbbb836f22113b8834f020f00035eddf8f21187400836b010d6b0e480c48f623437c28000ddc3838c2eb0e40106d5e21ad61c881671ec4606f850001bb8707085ce1c0020dabc435ac3,
0xc3c00000d328094570c02341301801db90054cd4d2172136e80038f30e65841e1d8042161208484720e11a18a6500400002a5665a351928c6932c5648b010d800835ac321ae6a3dc340130ce961362ec018bac3971a44662b482e70e0b8c372df0d9c290197ace8bcc354f277d3b9de4ea775399dcb3b0c9ca91e99ad55c3106,
0x8034880152280000d084045256391000106b5921b587c7d12525868b1145cca931c140210bc2106f850000383797245dc8380987e02107b9941ae6105b97426dd00071e4204361f39641c02004a2b41ae5505b9482603909b74001c790830e2170f4000034ca02515c3008f04c068076e40153353485c84dba000e3cc3996109,
0xa2962c28d8708e904b723d2c30d400836af19102d98e440a484be8b92141c02106c41416e4404c3f8400a20980c00edc909b740df0a0003770e0de5bdb7f708e48bbf1e42041e2143000a8a58909661c23a3f2ce8f4b0c350020dabc6440b66391029212ea2e48003b720df0a0003770e0dedc2177e3d04a1080841483620800,
0xa43310904c3a3f30c0edbc1456f2925bd000ea4c51963606935a222ba92840141eac128221c9f88627a2149d88428ade4007526c091e3244486201514b16146c38474825b91e96186a0041b578c8816cc722052425f45c90a0e010835c98076e484dba41301b08014a0b7241be140006ee1c1bfb842efc790810901110e18805,
0xc2b001c783827d212c498a32c8fd2024348e35f124029410fe4fc3f0002885089d13c8c1120029410c84f4310002885089d13e8a311d3bc4b0b00d80094200a0f56094110e4fc4313d10a4ec4203b6f0515bc800ea4c49b034707119223005282f709fbdb27af689dbd90780041cabf2862223244406e9faa895648c02522989,
0xd6888ad58e334e368d18ceb483496497ed8a5d7609695845b2d84f106c0056761906b59ce548f38a218e18833821f6df87937c1dede874b781c6dd86fccd6ab309a24be67d2e99b4b665d2d1954b264d2c1914ae63c291e883b6f0515bcf537061be143c8844efe0ebbb836ede0cbb382eec60b3af82aeb60a3ab827eee072b2,
0x807352368d38d934a360d18d735afb4d5bec95cc78d8c1175704c0003d0126b852c4b00c5d61c9738705c61b96f86ce3488b85202dd86fcc56912f59d4ae63c291e897b852f020f3b8834eae09fbb81caca158002ec1c0bc1af894014a087527e1989e85a8b6aa229a9489aa0c1e001276fd81babe28622232446072b012398a,
0xc4e00a5043c93f0d44f43493b0d117557455536d6087b501fe6b0039ab899311a2cbc66e278018a16366a46d1a71b26946c1a31ae50df48a58966c608bc083cee20d0a3820eae0980007a510049ae95f1340210d07642c1510905241c1410f6e70a52c421491c7dc5b2421cc707ecbc66f311a2bc083cee20d00001227cd5c4c,
0xc161470400017813c9f3a93495611440106b6181b56649719d1f04886f850001c98706f05be280062ea2d0b98a72e2268b7891910bba42ae3902b5a3eacb0d400836acdb106bec21a5b0065cbdc290df0a0003852ec1c0bc345692d35bc37c7009f6278052821e49f86a27a1a49d8688baaba2aa9b286fa400009288d45ac83d,
0x9ac8a878d573e761c36cd5007352f98d3be534af90d1be395cc78d8c1175704c001ae54caa1552acb646b052c533c6ab9f3b0e1b66a8039ad1ba6a5f31a77ca695f21a37c72b98f0a400628594db83e4d0cf2ab08a26c608bab82628e083b182c000bc1ae54caa1552ac13d6c93e752693149940a00072d0770a57d06b1e9bb1,
0xc5348a5a1209534ea682ac296aa29fec2ad606c0051fb9b6fa7d01ea706a081edc9f1686795583d3900266420a5b808253c9b9b18bbc1db78492dea2384b8a01849d00527b004a085c27e16ca1c0a072a01a4c52ea6dd8a285eb66799bbac38f62293fc2a5650addac181470400017835c5bd392a60d6aa1552ac13c9f1c2c4d,
0xb5195ec6c5000314acaa5a8ed3591501ca8069314a3188088e12c9d0052870289ec01076de3a9b7628a178a085c27e16d54a1e55687d56a2013ed42d99e66eeb0e3d88a78d085d5c13147041d8c165650ac0017835c5bd392a6b9c1ad3e38589b156002460129e8052432bc9dcd5d5551362571b4d3f4e04fe5bd662280018a5,
0xc044f4028350024f300d3bc020dab41230094eaeb139bab8fc25122975486584b8006abea92aba902df00520b9d8b41ce29065492de93fc2a0df0a3c3c272f70a400178ea4de9a73562ec1c13e1742e40f01ba3e27b15c0083756c0e53983d4e118c404480a511c25800074d09a235f2771580083756c0f53835e230d0c6f4ca,
0x8062e302cb7c0a2f70a400178ea45d93e1742e450e2d80948eea522ba8486e9d20ba62840149ec5747e60ab32b706c0041db7828ade524b7a27f160a0c590005e3a937a69cd59af93a2ec1c13e1742e40e01e45a00c5c60416f80e5ee148002f1d48bb27c2e85c8a0c5900c5c60316f80a5ee148002f1d48bb27c2e85c89fc58,
0x9070284342290b08842421c164630bd3200021ccad890098bf0f908b9a001c780410d8bca5aac9696a03fd8e9bb978ce6c6af0b82821dc41a5650ac001ad9120dd2386b1429edc245d0020de2b8394f40f54623f7391282b45188e4f0029438b65062c93f8b00edbc1456f2000bc75268cde9a634e6ac4e8bb0704f85d0b945c,
0x86b8c60210892241e4868b22900800001a2741ae4d05b928260348400420f18485c6000edc887b73426dd086c5e0000238f30f8c40210892241e48506920a2c8a40200000689d05b9182603003b72426dd000008e3cc3c83c6145345c910040008400400344e83dcb20d72a82dca41301c01db92136e80000471e61e42e30004,
0xaee708822e033872488ee73502f70a7c3c274ff0a95942b78d085dc41a0009f0bc09f2e49e93b06b8ccf4d589f735a3c6ddb2d96ecb1d9c170009f3a91786962863280527ef6c9ebda276f640014447c909201402840f632003142cb44fb46b747e6e4a186fcb75c6aff90428a488c3147041d9c177810795942b00161cb98a4,
0x8150000198bb12010426348062e2f78b7bdd0e000835b000dab7d3a9992eeed8babb2b2a72ac31a6b0666939c672f70a437c28f0f09c0017871adf8b92778d0b80383aa906280b70062eeed0babb02e2eafc3c272f70a4001786fc5c939c6700c5ddda9717589d0052733b09e4dc96f19c1c57997516966986d8c5df25986488,
0xa226be465583e8996d49e342100173c529ad8da00835aee0e2f82448b40df0a00027870a1b0bac6c0041ae020717bc5e5def53707c7dc486f851e1e138004f69d12393d4f81b0b8c6b00a4edfb93d7f04fdfc94374e505d1a42012515bca496f5d4dc1a3f2b0904aca452b60038f10b42354d2346a00000d1c80546106c0f416,
0xcae63ca9d0e9b1822eae0980035d73d542aa55829637c62012fb38fb8b61c36cd500735b1b4d4be634ef94d2be4346f8cd7bee95cc7852003142cb556a1513ece155a0455280d53a02b747e6e7224b92862e0a086fcb81c931171ac15c2af3906282440b192030a4b8ce363045d5c13147041d9c177710695942b0005bc38c6e,
0x86d5af25c674801321be140007261c1be16f8e4e4c840044180208583a41e4d50593c4224c08384285095296255a6498a9224385c98487b73426dd086c5e000caf8f00864ac7401c7100842c1190903241c0841d4790651ac154580008710c620c618a0058e118804bece3ee2d870db35401cd6c6d352f98d3be534af90d1be3,
0x940284d309d47400841c0c10b04c4240ac1946b07d1fc17460010000038e24362f3151d8c6c7cb131ccca88bb2421cc707e8098992d593cbb6672cd91cca69f311a2cbc66e278018a58de43db98076e4aa5e371f71628592bb182cede0cbaf82af1a10bc083cee20d0a3821eee07000b9e6badbdbfb72ab1551ab8e600835b0c,
0x9444849018924468c4e81ec770084341e90904a42c119070430ad2d41f47f0751e00021cc618d32600b1d80083756c0e54503d4f918c404500c312c2a800074d19a635f2771d404a472a290cbc2452d153d3cd605555614b0360020e53d24173a8fdce44a0ac0f54613c00b1462383b6f0515bca496f4003a93516b2d198993e,
0xb0e00b1f00210d08a42c221090860008710685d1ec000034c20252400546b0bc214200510600c00063acad8a00620f1e80106d5ec1ad770715b52285cc891692044e06f850001c2b7c70c5d63c8bd91ebe8b80060d4008b7c722f70a437c28000e4dbe38a2f05d8b9174b261b0384780b050802c4a4f8505ee13f7b64f5ed000,
0xdb6b7cac63f0000071c402c7c61f18886c5e0129921747b20f1e887b7300edc98a9a3654765921cb6467158e1bae3ee253d00a4ef1a2ca300b18bbdc6218708822e4346b80ce1399d84f270d3fc2a5650ade041e771068001782e41aecda746fd612c927c13f1f61e90a0088449a10906b4ad28c274a043db9800e3cc888310c,
0x90f6e60edbc2496f5d4dc1a753849e4e1a7333e6be252a941eab5085c7424e2d7caa73df6e4f9b7d5aaf020f2b28569fe153bd838ede0cbb5830ebe0abad828eae098a38200038f592b0966cbc1762e45d03806b6ac9f0b8c7f8b84ee3ab4f3fed1cf6b4d3f4d791103b6f0decf72b2856003a91782ec5c8ba0706ac9f2de5cf,
0x8fa69a3d9a38e868a389a18de358f4d58c7e21b17804c5f6266718a9a36547653d00a4ee6cac5ae8b06b3dc1a016f67ba60b3fb7ecd65db34972cc2dbb25966c9258b2095ec6c5000314b1bda4c525567d6e7224b7a7ec4fc7db767e2d99e6724c39c0ae16feb71bbac392c33e440b290c2ae428a69062863f0948f622c03b72,
0x9efb727cdbead54ff0a95942b2f70a40071eb25612cd9782ec5c8ba0700d6d593e48068f7250c4c521ee3580359555654e5d612f4c9638b1c3740080058c5de01638311298e122eb192be91804a452e290caf2412a757550d55513535395514fe0d800a3f7360e53983d4e1160394500c31302cc480a511c2593a8b8d548434f,
0xcc521d584bd2b2856f020f0004fa0dc358a135691d9248100000d308094a40151ac2f08509c1a4180304180210d7f442dfb9097ec91e00315346ca8ecb2338a9e805277371635783858ab1302c93a00b73d1193d802e4e394881625b8031718fe50e2d93f8b05062c8076e443db99456f3d4dc1a753849e4e1a7333e6be252a7,
0x8a14fa1acd6d8c908862e434771ac026290fb2a730d60076b2aa8d5c81ac25e8d18e0962c80d28e4966c90d38f096ecb0d490297ecf0d7bd114ac7a57b1b5650ade041e363047ddc0e75704dddc1b76705dd7c1575b050000a106e9f435a4764920c000038e201db9000e3ccad92b1d00802241300718862ca9ccb90d1dacaaa,
0xb5939a68c704b1640694724b364869c784b76586a4814bf6786bde88a563d2bd8d9b1822f020f2b2857eee073ab826eee0dbb382eebe0abad82800050a7d0d6c92ca486012905cea3f7384f00293f0f090cbc45c553581551456f2925bd000ea40dd232442805081e13a6b32159cdc14112f47fb855ded44debb8834aca15800,
0x9456f2003a913a2844f120c8a8e0c647ab111c2c54764b16412d5944b9660ed60c3b182ceb60a00021c2848600535722404a4174c8fdd2a496f4003a9246484910a1c8800842dfb9097ec4ea4283d53650c361410d6914b445452b5614b10f6e7d4dc1800e3c0dc8610648cc71acb5190e01cd590e35a43e62347b92861c6b00,
0xbeb0e0008bac6c2f70a437c280000f5c2a744f09e93b2720d41b2474350e2f893cbbc4eeeed3abba4e6ee4bc3d3f0f09c00752358ac13e48d1bedde1d1ae00e6ac6d9a91b469c6c9a51b068c6b9b18220038f30e4226b257c8c00627da98a16373348e4ae1bc295f68a3820f22113ab8260001eb436c06b645805282e889fb9f,
0xc432ed128bcbbe4f9235c29016fc3c9bd0e96ec37dc991a0e2fb9bc0e3562f4085c3d35c01d08c8c35636cd48da34e364d28d834635e65b5297acea5b32e964c9a5832295cc7887b73ea6e0c86c5e61f18bc3c27f77038d8c1178d085dc41a76705dd7c1575b051d5c13001c78041ac14b23c031777c25cdef9717bc5bdee979,
0x90370e836e1b3b5650acbdc2977706de442278d085e041e77106bddc0e001d48d61ae356c384fcbf07a50e49803142cf04fb3797c40a5e8fc147041ddc1b771068000a43532480189f68a285964c521b2d8780a3820f020f3b382e000521a792200c4fb4f142c826591696038051c1078d085d6c14000290d1c9000841e21109,
0x9791ab2598849060722d7b49862e1b24706b6269ecc827931e9dcc727531a9ccc659b3b5654e659d3c35f8c9a7c91aac503b61584d7d5db5955cd454db424e119044c621071703d4540db11c27aab78eab5e431c1fb2f19bb844117019c32421d311a2b8c431721a332a22f329a7b92447739a832c237331a9b9444d741aa31e,
0x9c1b1ebdc3648e0d6c4d3d9904f263d3b98e4ea6353998cb3a786bf1934f923558a2528ade555bc755af22e7350708822e033872889ae83545650ade4422771069e3421f77038007523586b8d5b0e13ee181e942686d824a473b7c806dc1f4b6c7b9c12e96f8b5dbd2d090c2ae4009a8fc250b80062de338b98c32ee2ecba8b9,
0x84e27e1349e84c27612e23270687251b0ac28c9254a1c9328ade5c3a0db86ced5942b77706c007523586b8d5b0e13f2fc1ec9600a5044393f10c4f44293b108000a21428c925639dbe4036e0fa5b63dce097537c5b0de968d8a36b610d2d8233cd3949b48504d193e4530cf1342e44b0ae5000293f0e04f43793b0dd15950353,
0xb58556d414cd5a2df598c2d602f7560b538741a5ee1486f851e1e13ab2856000d675263ae1592b8d656e4ee131f646e281ca47934018bb8b62f22de44af32e6f7cb8bde2def74bdc29000c75c2b514ec9c93a1740e32640083757c0e55f8000755a41e4656c126004a47316914c4a43310904c3a3f30c0012432dad125c02941,
0xc9d9321c0011758d81be1400063ae15a8a784e49d0352760d9270029417424fdcf13d7384edcd9456f2003a903c2848fe4dafab2471dab2a6abc5de470bd2e0018bb8bb2de338b98c3916bd64b30c920bfc350022f2ef838c992eb1b036af74ea6f9399d84ee7293c9b9b1c706cd1dbb28736c61bd4f923558a0b6a4a79af2b9,
0xc8515314c33c4d0b912c2bb4d51050002c5188e50c3693f0d44f43493b0d0aade3aad790515bcf53707c7dc59af7a22959d4bc1fcf1a108a3820aca15bb5831eee073b8834000d5b1d0e25e41bc5493ce91220092800152396a48659d2096647e594a186d27e1a89e8692761a2aca998aaa60a2b79492de80075263ad401e039,
0x83d7d65e003351932aade3aad7900edbc2496f5d4dc1f1f7166bde88a56752f07f16f7ba5c5ef1737be5dc5b4895e6f1a108a3820eae09ab28565ee14fbb81cee20d000356c75c2a744e49d83897493ed42e7c7313c00edf201b707d2db1ee142cc5c12ec6f8b69bd2d3b787f2438b090227e3f898700b99a7a8e6929f5a3a77,
0x8c48f6234ba49f14acea5e0fe147041e041e75704d5942b771068001ab63ae153a2724ec1c65035013c00ee7c73142c72df201b707d2db1eeb6479dc12ec6f8b69bd2d36ecb22438b090227e3f8988f6241a7a8f6929f9a3a786869aeab962aa2556a794fa965112200948e5a9219674825991f965ab2a5e2a49e06c0041cc9d,
0x83e20d1f216a5d0092099491464642987c6221b1799511764843a64b4c986d0404c4c994d3e6234513c00c50b3db98872e3213b84835c8309714bedc32f69142e6470be9283338fb8b14acea5e0fe78b081dfc1d78d085e041e147041ddc1b5650addc41a000c74ba9ab0db2840189f68c2858e5c94316c8f3b8d60add964490,
0x83421606a14a5884c94a0c23701129087b73000c778f3146440108632594a02106b93416e488400420f28d079352160e908930a5895614254a4890c0100000edc887b73426dd00031de3cc500210c64a022521274180228ea34416e460c018426dd00071e62802001a1041c41e51c8201317c87b73000c778f312008c9595ca2,
0xca8001c7987314634c898eb280092a49d5314b883a51c2c07c4180210994e42e1ea1126149121802000026530076e443db980063bc7987314634c89940042192a09620e01148d1f20d72682dc941e04a84dba000e3cc6804003420426538042120a48383421606a10a4884c94a0c237000c748731464443004ca60084241c907,
0x81b21929a0c237000c748731464402655ca900b1d99491464e4499190a6363e58c8f562a3b1878dc992d3663b4a986d0a5db34972cc25ab2895ec6c5000313ece2e0a0870b1b036ca114ace887b739783fb8fb8b78b081e1c1f77f075dbc1976b061d8c1675704c51c107710695942b000c74baa783572a9158088bd04c0790c,
0xbfa216fdc84bf62752289eb9d4800251fc9b492de803b7221edcd09b742872200031dea5c7994a464889081e4af9144edf913d73a90004a3f936925bd143910003a971e48c9112110741e0f25748848aea121ba7284f4ba9b830005d8d571e55c9e9234ad61b66ced392446d7c8cdce6a2aca15bc6842000d686b1429f6654ac,
0x8a3820ebe0a9b1823eee0778784e0038f03d35964ec657f4ec9e1392744f72ca251777701c5f71ae8965e5def8784e0001ea7b01229658c8f01312c52003142c844fb50b687a4d7bd0b9e88851c1075b051e3421f770380071e07ad15af1ac5632c0000034b6015f85312728300420b722025242117e883e574200504180210d,
0x9a9924ebe0abc684228e081b1822aca15fbb81c0038f2463589e8048a42ec6aa598062eefa8b9bdf2e2f78b7bdd2eb1b0380020dabf035aef71684dc2208b8ed06e033813c00c50b24984426590e434801cd58dc95f134d4c9234f244d1c9035ef4452cb1011189871902f2ef4a2b79ea6e0cbdc290df0a15942b77f075dc41a,
0x8a16492245acb21c85da599a400e6ac6e4af89a6a6491a792268e481af7a2515bcf53706aca15bb883428e083af82a6c608fbb81c0038f24607a6b2c62764f09c93a27a012c3d8e0a496a0108580e2120348380c0004388641396917d899ec654886dbb23b9cd404f003142c92590e455d2b4d200721edccd7bd1347240d3c91,
0xbdf2e2f78b7bdd2f70a40003d4ec9e1392744f41c65ccb563a9218722b14b2d80071e48c0f4d6595b196213b2784e49d13d4128420265c02820c0108582a2120a40010e2190825b8020dac0835ae271a445c00f70e2fb8d744b98ad225c3320df0a1e041e76b0600003db2b620048a596cbc83648e0d6bbdc2208b80ce04f003,
0xc9214b23cd8c1177f075d7c151470415942bf770380071e48d54c861acb189e8040706392f17906c0052245a86b5de5da56aaf40ce11041ab1fb7019c4bc66e1be142b2856ee20d000e3c91ac627a0e0c704fcbb00e6ac839a51c93059fcb36486c608bbd838ebe0a8003586b8d11a6350c8450cba00c5ddf09797d65d5f0173,
0xb42976cd25ab28966c9087b73363045e2c2077f075dbc19763059d7c15001c78861ac61c6b8d11a6350c7450cbd06b09d27908008c8c851070626a803c254986947232197530da14b36482800189f97642e3552a2694a09921001083c97a0d25c82c968020014962000548a01db92136e90825b90f6e66bde89a392069e489a9,
0x8748ae1c22a06a8a018e2685b8921522384d6baad49f0058c11209ebda276f65b0ac200edc887b73aa4568a0ba347e522a694a482536a794e8c9254a1ba728ade7a9b83363045dfc1d7630595942b0df0a1e3421781079dc41a147043ddc0e001c792324307b2fa54b1b1f2c5476005912c8c853292286a8039a51c9325a6cc3,
0xcc468b7019c09e0062865eb1c9781c65c9a992469e489a39206bde88a591ec3e310099710825bc139689ee5927537c9cce9a7939e9dce758935d5f8c9d8434b634de59439b648e3d8e383664eb5973a29f246ab19606b645b5f576d6d5835855ad5953b52540d454db4d51ad21413444ecd093810d7f91884145e0f71743c45b,
0xcc391a9f4deab142ed414bb59554003a9559ac1154d65c9b180de6100527a1a49d868000510a014227d152608010729b81ba6b0000eaa503c88cd0e6000527a1309d84b000510a014227d11e5fc7c20f1e8024a565445d9210e62a3b19190a35401cd28eb986d065ab27b8c84edc1f4714bf1be2d80d800835aef7088226534f,
0xa4314827cd5a780729f58d4c48ecc9c8931b1f2c647acc76932ed99cb965f7290cdbe3ff6f0fd2b091a9f4deb5a55ed3145b4e524d424e8380020de6110f6e60edbc753707721a3004904ca88bcca69ec90874c468ac707ecbc66e026263c383eede0cbb5830ee20d3c083cf1a10800e3d556abd59ac158c1e45535827cd5d8c,
0x90f6e684dba1456f2505d194374e4fdd03844117019c392447739a810d8bc0124132a22f329a7b2421d311a28098985d65535093a0f65f31c1fb2f19bf53707618d4b4a50d548ad58835ed3145d542bc9d4ea5983aed715a5642fc9ccec59a3b6d795cd66306aca15bbf83af16103b5830ec60b3b8834f020f3c68420038f246,
0x93d98a334bb4782f30d4b9c6392ac2038c990d52713b99ab2471ec119e71684dab2a568c9eae3b410dab962d07389415a6110a722871c09fc278015912516fa7d2e6b4cb7acbc9dbf5a544d2dcb279904525c0f54200225a0ec6509758c23c416e458a47a8580fa0e02120c0110792c41a4ac8582621209691a4083e8fc03b72,
0x800ea5530a014227cd085209f3569e01cb516be9f6c5d87b129d1c14b998c018b88ab2ee2a0b7c502f30d643ae82e718e42ae36f2b2838c990d52713b99ab0467ac099668c9e9a2a7589415a24853708822e033872488ee73500daba8bdc295650ade34217710680054c14827d8ea782e80e5a8a7db1761ec4a744e4e098cb80,
0xb4a50cd394935e572d715a000ea5532a9d55aaf596b39402844f9a10a413e6ad3c4b97049f5a883998e018b88ab2ee2a0b78a52f30d643ae82e718e42ae30e32643549c4ee656c01976891589d00527b315c09fcb7acbd8c0f4076de0a2b79708822e03382eb2a98e0fd978cdd399d8b3476c36aea2f70a55942b76b061dc41a,
0xdbd65eede0cab28566c608bb5831eee073b8834f1a10bc083c0038f24613e90e5ca7db126b2648b32e401a44af32e2f78b7bdd2f2eecbbbb60e00093b49c0d6c01399c8718862e43462eb1b1c2208b80ce0bdc29f0f09c37c285650addc41a7810780009f4e89e03631d6a3652644c64ea752c41afb0c6a6c51b5b3075da628b,
0xb1d994cce5d0f9b7c8058d4c470531c1c00106eaa9ac1ccb29321a81bcb1930d8e0fd35401cd48fc34e4366234534645a6534f35ef4452b3a978cdea694aaa456aaa15eaac586ac167ac25e2b117cac85fab31838a9305a1cc088f2fc9fba0286e9ca0ba328ade41ecbea9650c1db78ea6e0cd28f34ea6a93c9ac0dab95c09fc,
0xb27192c9062b2a1a0c645431b15ecb06997600c5c45596f14b24d834875d05ce31c98625259864905ff2157197986a1aa4e07193243db98a56752f19bb8c431721a3392447739a839444d741aa2753545d63606d5ca9e4d63844117019c17b852aca15bb8834f22113c6842f020f000e3c27dc05896a29d93958bb0f65dc138e,
0xae54f26b262345994d3c52b3a978cddc2208b80ce2a694aaa456aaa15eaac586b0978ac45f2b217eacc60da1cc088f2fc9fba0286e9ca0ba328ade41ecbea9650c1db78ea6e0dc09fcb7acbc37c285650ade1c1f76f067ddc0e76b061dc41a78d085e041e001c792309f4872e53ed89996124864b78629a610a4801120802c76,
0xa8baa857837c285650addbc19363045e342178107bddc0e7710680009f4fad338f1ac35490d234cc0041ad770717c32245a97695a9ecdd31d9946ae63b8f434e0d00dcb6936fd99d963a531889d86353628dacba1f4d6957b4a50cd39492733b09dce5038003668edd9439a0dd5558c37ad788c35821ed407faaf7926b26486d,
0x9777c2abd0327b3741c00131d9901b57558a36ad39484520ca4f00286b6009d4e493b0c29e4dcd9539914544d8c984d414bb59555152608360024fdd003d97d7019c38c431721a303b6f0515bcb834036fd99cba1f0690039a91f86bde88a56752f19b9a721b311a29a322d329a7d562c3560b3d612f0505d194374fd4dc5039,
0xb516b2d7da403c9a13213a9c9000c744fb514f01b2ca4cf08a4325bc2f4c90852400021cc759580999c90e929300040010843d00b1f08500421b17883c7a2131a404c5f6465dd8e16962a55d8995161e5199518462c571234ccacc60eaf974ab059ea915aaa2552a794ea9650c03b7221edcc0009f4fad338f1ac35490e66cad,
0xbb182c000509762f05d036cd300e6ac761a51d668c8b1a721a6b47f9a91f92d593cca69f311a2cbc66e6c608bb182cf1a10bc083cee20d0006a0c56dc9ae13f348031711345bc4c97b852000bb1782e85ca404d100a5043593d0b44ee3a93f0f11514ac4d4fed1d3c45c5520d8009437520edbc1456f2003a9247aa3539a6038,
0x97b852001392764e89e0bb1780e3354031737be5c5ef16f7ba1c00106d9a65d63cb844101ae425c0673634de4bd1fedf4fa5b9652e1d06dc367a9d4ccd8333ad1c744b36485ee1486f850aca15bb8834ebe0abbb836ec60b00035a9f5392761425d8bc3509a8288b94d1906b7a40ad76fa7d2dcb296fe7e6ddb2d5650add9c17,
0xb5f4fad45acf1e624021238389b32fca185d27e1a8a086488c9c2262828aaa6e2828c000d09a434c288d458a03d9b11dc1e4d048a5552195428ade49dc75076de12094da9e5400075268cd21a635f6a2d65892470715466ba1871ac02e4347b2a7326290f5650ade041e000284359ad4fad626b0062eaf80b9bdf2e2f78b7bdd,
0xab38a6a441c4d928ade49dc75076de0000a10d7d49a1346690d31a73566b8d7d3eb516b3c798900848f3695255e2ef16839b228f84f0029078f4012511410d6c70b493f0f0ca8c245452b5614b45c5535995bb249060d8009437520f66c3152af5466b9456f24ee3a83b6f001db910d8bcc3e310001421afa934268cd21a6356,
0x961aa857aa915a48402522cdd4833711fc9b076de0a2b79492de8a1cdb001d49a3348694d31a73526b8d452303c9bc0041ca9e06ea5aad16eab25a000352074d441e2459ba9fe2605906c0049d48a0729ec9eb9daa054ea714d076de00075268cd20a103c4833724424575090dd3800ea4918a1cdb75250a2403d5264f432c61,
0xc479c06bde88a57da515bcf5371a01db910f6e74d2172136e9eee072b2856000d6f1e07b3863130e09e025f494200a5042713f09a4f42613b096000a271e07b11e704c127e1a8a08648aaa6e2828c079378a1cdb28ade40075268cd21a534c69cd49ae35148d37e2413b0c24f432c6156514544c535200d80083950d590bf556,
0xaff2e51e0350020e33553a9be0dab453c99b4ee66939998b2471ec71c1b04679c6218b90d19c9223b9cd4037c285650ade34217810780009f68ed5dbd37c714d4cba1762f09f671cbf2821389f84d000510a14479c412218a65214010010002130f083c3b00a9999688961f18886c5e28525404c4d8cab0a570de6c122da1270,
0xa7a8cc5c0031438b72026893f8b05062c96f19c5cc618715e65d45a4966192417fc885dd66986b844117019c38c431721a3392447739a823f2d6904b62432da515bcf536ee924b83bf83aaca15bb182de1e1397b852f1a10bc083cee20d0002ec5e04fa7c4ecd4c1cd5b0d73940293d0b44ec2c8002885009f14289939061c90,
0x807561234d68ee34a3acd7bd1347240d3c9135324a5e337988d166534f77706cd8c1178d085e041e7710695942bf77038000a413e9f1a9f526932d27300948e5dd22975abea99ab90b986d06e3213714be9911c4b251f6c2ad66fa7d2dcb279683b9a4280899390d648d56282ee1a0c70ebd1bfadc4eaeb2470bd9162e2418a1,
0x8020dab5dbe9f4b72c9e5a4e6690a02264e427f160a0c5928716e404d1708822e033828ade4bdc290df0a15942b763059dc41a000290bb17813e9f139353073d48351742e539e1ea11262428025274924240cb1f2090651a9078f40124130f8c44362f10f6e601db94bf676c547632a22ec908731c1fa0262671f717709059aa,
0x9720d81aa74c4827a1949d8618c2ace29a918a2a29ae91569e3e9a68f6992d325db33972cbee621cb7c806de1fc720c25c12e9700b90360020d6bfc38ada2870324a0cb92230e430ac90829e4089b28ade5c6218b90d19e2c2076f065dac185650ac37c287810780027c073d484fb7c35a5e0b9ce81645c0034895e65bdee870,
0x9799d60149e86f2761ba2b29fab73953b9cab28c00354e90dab5ca1c5b901344b9ce828ade49f85b282171c6218b90d18bac7970e836e1b3b97c415c2208b80ce15942b771069ddc1b7810780027c073d4a268a413ed4dbe1ad2ec5e2750062df1b8b8bab0e0009394e72f70a7c3c270df0a00027c073d485209f6a65d0bb178,
0xb19012fa8383b8a690b93d00a426dd087b7300edc93cbb74eeed93abb54e6ed38fb88f0f09d3fc2a0009f1ca9779db3909fc58283164a1c5b89b3a8a2b792e73a0bcceb2eb1e5c3a0db86cee5f105708822e03385650addc41a77706c0027c073d485209f6f86b5a99769d90d438be24f2ef13bbbb4eaee939bb9f0f09c0027c,
0xa08b80ce0bcceb72488ee73502821c62ba9d6a73b0bbced72889ae835414acea5e33777f0755942b0df0a3c3c272f70a5dc41a791089e34217810780027c073d484fb7c35a5d2778062e22c8ba89c912bce402da2df1b8bdc290005e1c29766f85c838cee0910c53290a0080080010987841e1d8054cccb46a30f8c44362f499,
0x93d0e691cbb90a00916d52d5f54c4240cb572170651a90d8bd30da080490441e3d00999c43db98076e571909b15346c90e5b1c374ca8ecf1f712e297d3223889ea335928fa9de345855ad6518058c5df66986b7f5b81a8012757592385ec831421b56b97000c50e2d93f8b1202689456f2e310c5c868c5be390719dc5ce74384,
0xfbb81cee20d3c6842f020f0004f827cd60702eb3c43993c8904ec3e45b54b18559b57216d748acc3683325a65c64277310e38a5f6e418486c8d850e06a797672506648e17c5d2778719dc5ce741799d6515bcb844117019c1779dae51135d06a8efe0ebc5840aca15f8784ef22113b88340013e039ea427dbe1ad9e00149dbf7,
0xc1e0009f3a909f359130384f300a50e2d93f8b05062c9799d6515bc93b0b24f42d0004f9d48bb44c2e85ca7910934801e61b413572aae32136386e9c52fbb18bc83646c4f40293cbb34eeec93abb14e6ec2470be9122d0d48fc708822e033834e4366234534645a6534f35ef4452b3a978cdcd8c1177f0755942b4ff0abc3c27,
0xb2421cc707e809899c7dc59aa00e6947c4c76932ed99cb965f7290d5be4036f0fe38e60ee0974b805c81b00106b5ff24863c911872185648414e5ca791759e26a47e1a721b311a2b8c431721a31a322d329a79af7a22959d4bc66e5de76b9444d741aa1b1822f0e0fbb7832ed60c2b28561be143c8845eee073b8834f1a10bc0,
0xb4f35ef4452b3a978cdcd28eb96ac9edc1f46f93d1dfc1d363045d8c165650afddc0e771069e34217810780027c073d484f9ac9ea26cb94ee900b68384f389aa01a49f2561234d6cf0b727ccbcceb708822e03382ef3b5ca226ba0d515942b791089dc41a0009f01cf5213edf27a47600920887b7364e4498d8f96323d595117,
0x8702eb3d80293f7f290a5793b7ee50c3b13d0e691cbbc5b54b57d533284bad5d08a1087b0b0205c7682428024c22144240c83d54050438a452dcc8a3e41946b15d4ed5b53c41e3d004904c3e3110d8bc43db98076e4d4e733151d8ca88bb2421cc707e809899c7dc5b483e26a803ab091a515bc9a91f869c86cc468a68c8b4ca,
0x8ee3593d65ab27b707d1be4f478b0815942bf0f09dd8c16791089dc41a0009f01cf5213e1c27c34cb9887264115720c25ae2b30d800a304480d6b50a1c0c92832e4089b2f33aca2b792761649e85a89aa01a48ee3593d65ab27b707d1be4f478b0815942b0df0a1d8c160009f01cf5213e1c0b9cf79549e5d9f8784e000d5b1d,
0x8c42e62ccb889a922c1644af3902b6cb7c6e0e13e1be4f42ef3b5ca226718861c2208ba0d52e4346b80ce0bcceb2f70a55942b791089e041e7710680027c073d484fcf96993208adcc438d7159b906131822406c8d850e06a79767250661749e45ce7b9799d6515bcb844117019c1779dae51135d06a84ec2c93d0b513540349,
0xab2856002dd37fa087d15942b0016e1bed033dcaca15800b6cdee811ea5650ac005b46f3404f3ab2856002d9377a007995942b000ddad9cff0149fe150004e49d13e2764f09ea7f007363044001a2348698d71a83586aa7e8062f70a4001742e45b8bc1762e13f0018a38200004f0a41413ec0106f8500003806c0d53e803175,
0xd1244caca1580072974688a235650ac00392b9f4410e2b2856002e6391a1e8695942b001729c7d0e430aca1580071972686a135650ac005c6717431072b2856002e2389a168355942b001709c3d0a418aca1580070d70e84a085650ac00384b8342100ab2856002df383a0e8015942b000e0adfd063f8aca15800b78e06829f9,
0xbb182c0004fdb996b479933af82a002590a5a3ac95d7c15000286dbd1c648ebe0a8001432ce8db2375f0540009f9676de8d32275b050004b014b46590bad82800050db5a30c81d6c1400028658d1763eeb60a00013f6d658d1663ceae0980095c2968ab1c75704c000a1b674518dbab82600050cafa26c69d5c1300027e57db3,
0xc19000286dfd2b668ede0c8001432ee9533376f0640009f9776fe94b3176b060000a1b7b4a1983b583000050cb9a4ecbddac1800027edecb9a4ccb9d9c170012d852d2565aece0b8001436ee9232c76705c000a196f48d95bb382e0004fcb7b77489953b182c0025a0a5a42ca5d8c16000286dcd20650ec60b0001432d68fb27,
0x80014371e9c34277f074000a19874dda0bbf83a0004fcc3b8f4d9a03bd83800050dc5a6acfddec1c00028660d3467ceee0d80097c29699b3d77706c000a1b874c99e3bb83600050cbfa62cedddc1b00027ee1cbfa60ce9dc41a0012f452d2f672ee20d0001437025e52e670ee20d000b8027e96b37771068004bc13f4b19abb7,
0xdce995515a83c6842002e709fa88d3de34210013284fd4369cf1610000143736a134d78b080000a1993505a63c58400004fdcd993501a5bc383e00050dcba7ed29e1c1f00028663d3e692f0e0f80013f72e63d3d690f020f00098a2969e347781078000a1b913129db46781078005c813f4e9a2bc083c0026209fa72d0ddfc1d,
0xd52763e1e138004ea5d6a8bb0f0f09c002732eb541d7f8784e000381734ef53dd778784e0013a973a9ceb7c3c270009ccb9d4d759e1e138000e09d4b8d4c757e1e138004e65c6a5baaf0f09c000702de9cea5355791088004cd14b525aa3c8844002e809fa90d4de44220013304fd476a4f1a10800996296a335178d084000a1,
0xfbb81c001588a435b579e4fbb81c001579adabaefbc3c270009f438179ab8ef7c3c270009ecbcd5b775e1e138004ea5e6ad3b9f0f09c002732f3565dc78784e000381774f7561dbf8784e0013c977aaeedbc3c270009dcbbd5676be1e138004ea5deaabb4f0f09c002732ef551d9f8784e000381754f354dd978784e0013b975,
0xd5f2f33aca2b79492de84fcf90009f01cf5256358c04a47888914bca432ce904b323f2cb1955fd615575654cb6123ad64883512006b2b0ccda933169e4bda5e925bd000073d48d70a5ac523c04bece3ee2cd54fd352368d38d934a360d18d795d454001ac35c296b0bd15650afddc0e000290d7d607a1eee070005626beafbca,
0x83d5044f42d13b0b2904a9a3f2a42827dc4d501545408a57d0d26289ac91aac6b189f9f2925bd1456f25e6758004f80e7a9564752918049429c850438a452dc904a6a3f2900f54393f0c090cad45753b56d4f44d50153d3dd4d4e913d42d5350cd4d05b493e4d1cf6b453d2d2e32dc3a656e6905b7a396d68c0a09f6296b11af,
0x86d5d324461c861591fc4a8006f4e09c6973ace7293b466b28c00354fa0dab5c38cee901344bcceb2eee213db89709422e052d719436e453a0009f38f89f6f85d0b95664dd52ca3c470a2d0937a486ee511bb03a6ebd4ab20004f80e6b2ba948c024a144848a5b92195a8c2aceada9eaa6a19ae9156a6415a5c659935065fd31,
0xd6914b5aa250717dc6bab08a4ad05ddc41ad71bc79c19799d60013e753ad33c4ba5660e33b8b9d67719435c250870741dbed036f740ae453ab814b6dfd29b7347adbd1a13d3ee5d0f89683ae590e41432e8d24fd353248d3c91347240d7d602f33acd6b8d2eee20d5b8b64093403370e3ce0c0027cea6292b42d30e13e835aff,
0xd27b73482dbd1c96746c504fb69314523b874f6e2558d5e14b5aab449765899c03370492de8d7c4a2eee20bcceb8c9254a2b7906c0041db780735951fc9b286e1ba9d690009f03871f35a0f04f56c012914b8a432bd57550d55513160394500c20012424606e8f9a63544804eeb5c9807afb5b091d35958666d490000ea329ae,
0xccaa873129ccbca5827ab60360020e6b283b6f1d4eb494370c91dc38004f81c38f9ad0795b67f277a9e9d6a7273a9a5ca2e13bad69e4dcd8c5de1aa7d06d9a65d63cb84a11702974bd1fed466fa419b8d748ab57216d5484387a14d4c82b4f1f4d347b37da06dee813471d0d2e32cc9a8330e9bcc1a6970e994bfa632ee954b9,
0xcb41d72c8720a19746927e9adadc6a6491a792268e480a5ad55a24b9af8951924ab2c4cec81269ab7165ddc414370c019b81799d60edbc1456f2925bd753ad20013e070e3f5be45b424e0d856103cadb1924ac479c450dc31456f3d4eb48004f81c38f9adadd2149d8802821ad229688c4ada2a295ab0a59af1186b043da80ff,
0xa226b085dc650d556851a820755a814bacf18993cee8548b9d512e453ab814b4bcceb0735941db7828ade4d1c9034f244d4c9214b584d7d5f561237a9d690009f0381ac8ca5084fd719f41ad7f86d5bd24461c821440003838d6fc5ceb85672e5599c650d70741dbed036f7408bacf1b914eadfd29b7347adbd1a13d3ee5d0f8,
0x8a5ac26beafab091bd4eb48004f81c0d64652855ca7e9a51d66ae39cb5a3d6da815bea0f6e281b7a5a0e0974b7c5ae1b235a7a9fc9e601a75a9921855c7e1289de341709f920268a738ce5ceb837fa096ecfb34b5085be00c4f0be91a4293c00a4ec402452d11895b55852c0d80083d5845de769410b84fc2db6044ae5288b5e,
0xc76652451939126464298d8f96323d5878dc62a3b01b0013553f41ea706ba86da9a0b69e7fda69fa6927c9a39ed34a391a19e5697196e6d4299350663d3e9874dee1d32b7f4ae5dd2ab7b4a25cd27b734825ad1fb6f47259d1bb6745257d131413ec4fd7188f388bcceb0735941db7828ade487b73e3f5bcd1c9034f244d4c92,
0x80107b3878fd6f076de01cd6588f388d65728c9254a2b792875d09fc58283164bbd73ea75a4bcceb0009f0381722e89d6bb4fc2df528b8d4b0005e0381762e45d139d758b65ce0617581a5e675f53ad20013e1762875d27f27bab09e6aba77aac9d6aaa73aa80013e0702ef5ccb4d5852c91a6fb5040f702974bd1fac7654805,
0x943ae85deb9f1fade0edbc753ad20e6b28004f81c0b91746be286bc5107271e1c5d0c6fb40ee75450db34ee3d38b73480504fb13f50c001780e05d8521722e964e655778a227ea1b489b932c8c240012d7d5b3474ee915ff2437fa91dffc6310112c2a93a00a4f60096e9f85c6a62496f48fe4dab1abc2968acaf1bad0d35036,
0xc032e13f1a9a9c2df0062b86f2780149d8808c4ad9af1189955dec91c314b456578dd6869a81b00107b3878fd6f076de01cd6588f388d65728c9254a2b792875d09fc58283164bbd73ea75a4bcceb0009f0381722e89e6bcc5a6ae42da78fa6f740a61d379774aadbd1c2f33ac9d8808c4ad81b00107b384d65728c9254a2b79,
0x9696546109e00548d2149d88048a5a2312b6accadeb02aaab0a59af1186b043da80ff99550e625399794b003b7221edcc1b00107b384d65728c9254a2b792875d38fd6f076de01cd658993c89fc58283167a9d69901344bbd732f33ad3ad760009f0381722e89ec4fd7a90a9166eb5821ed407fcc4a732f29609e9f6286bc247,
0xcc3a6f6e6900a5a2b2bc6eb434d40d80083d9c3c7eb783b6f00e6b2c479c46b2b946492a515bcf53ad250eba4809a25deb99799d60013e0702e45d050d7b8f841e3d3232eec54abd5f5495453fb57216d24774c3a6d2d68f5c6a196e281b8a5f6df16b86c8d72385eb0f8c44362f1709f80124100999c5be00c5a0e6c90bd31c,
0xd5852c9da7f35e230d6087b501fe9eebd4caa873129ccbca5827a7d8a1af69e6bca75aec9ceba9418b24fe2c1799d62968acaf1bad0d350360020f670f1fade0edbc039acb11e711acae51924a9456f3d4eb4943ae85deb98004f81c0b9174af8c35c9510b37202e7545b275dec2ad6996460354fa6ae42dbed036bf5e036cd3,
0x9846485e89e005899392e350c6386e9234852762009f878714beec62f22821ad229688c4adab32b78b8aa6b02aa0d91b22a295ab0a59af1186b043dc25086a03fe655439894e6e052d9794b0a2b7900edc887b7307b386448b491c2f800752e3c508d68372ea9e13d89fafb3f0b7c012e30089e00548d2149d88048a5a2312b6,
0x800ea5c78a11ad06e9eda40a10d6c899332848e5018eb5faff1f0024a920f1e98d96462a55eaba90aa29fe2906589816803b7221b17987c6201333887b73001c781bb4869cc899424763acac9ed7ea3d2d0775b8a06d213fb7c5b1540abd84346c523d1068f8c8cbbd5f548d5c85b0f8c44362f00490516839cc3a6c0266732a,
0xa6a06c0041ece1e3f5bc1db7807359623ce23595ca3249528ade7a9d692875d0bbd730009f038175b00c02ca9cb71943592c82b914ec02c7698a43d8d96463257dacaa9aaea42aaa898ba1e2290668a018c9f00527b5f804cce6546109dc56accadc1db7821edcda1a6a88f388a2b7968a38a58d1769a3da5cd2769e3ea5dd2a,
0xd9961165d835935f57068406a9f4e163c86d5ece4687b5d22ae3e8738ba18e1e8535320ad3c7d34d1ecdf681b471d0d2e32dcda85326a0dcba7f71e9c5c3a652fe98cbba552e693db9a412ce8d8a09f6d262889fafa9ea7f279aa69dea9275aa29cea84941992486448e17d2285c9799d601db910f6e6ac6af0a5a2b2bc6eb43,
0xb1a6515840213eaa091ec14620132ad874a921edcc0071e634ca00231463ac8ac0d3b98a43ee4d0d6b2aa9c6b00ac25eaca9cb64b29402c7c20f1e98a957aa29fe264e427e20987c6221b17a31ab801333ab3185654766cd30d725442e7545996461afd7f6385a4a086b48d37e2a295ab0a59a80ff652755939d06467165e52e,
0xc8615922059c9218f25065a73a9a9d6a7141813d4eb49799d69dea7972af85d6c00004f81c04f5839040266732a3b366986b92a2173aa2ccb230d7e2b13a00a4f439c5b549578bbb22b02c70dd58c5dec54abb242f4e122e83b6f043db9b434d511e711456f2d14714b1a2ed5c85cc3a6e003a971e2846b41bc8928028435a7b,
0xb08b2ec1ac5ae8b12b8dc6d70483370354fa72343dc7d0e6ae42daa90870741dc0d0569a3d9bfd0468e3a036cd3b9b50ae5d3f9874de60d34b7f4aeded2897349eddd2496746c504fb69314524b7a21edcd1fc9b56357852d1595e375a1a6a06c0041ece1e3f5bc1db7807359623ce23595ca3249528ade4a1d742ef5ce420a7,
0xc094eb53939d4d92230e430ac2e55f0bad8006c0041ece13595ca324952875d0bbd73426dd087b7300edcb8fd6f2f33ac1cd65076de0a2b79ea75a40027c0e161039c5b5484f002d5e2ea4eeb5a4401291ec15514ff1327213f0f090cbc0058ed17154d60554ca4eab273a0c6cd9b1935ad6087a7a9fd3129da7939f72686d99,
0xa0b722c523d10600883c9620d25642c1310904b48d2041f47ec6cb25575200124110d8bcd3c7d00999d2ee94b2a308c70b4b242f516839c520cb6fa83a4690a4f002b825d31327213b1001b27d13f0f0914b446256d5995b86b5ff17154d605555614b35e230e3286b5821ed407fccaa877229d4c4a732f29609eb069dea7941,
0x8044224ed0793a4164e004a5f21a1048584020e0fa98a5e85a97487b73426dd00071e00aca2c34fc2ea310b98b32e22ca48b05912bcdc650d709422e453ab814b4bcceb2df1b8385840009f0bb09fb0abf2c91c37174313c4feb8f4d93d9a398442ec2ad86aca91bed03abc5dedcd1e6449465a0eea544d1a427f420022a8157,
0xd4861f18a4c318ba344404bea72b3b78fb882ed62038584492de8a2b79076de3a9d690009f2c480107afb41ba6a684374d656135efba575151493ec50d14b65401bb2c88f761c4fd8588f388a1d740735941db7828ade7a9d690e16100027c2ed6227e17511a5cc461711165e67596f8dc1c2c20004f85da3dd8772683004108,
0xab13c96ca80343326dd96457f3211ec4742096ec3e3110d8bc025f527a7c201db910f6e74d2172136e9c7dc427cb12000bb871b1efa0d648f001c78042b014b639bd753b1400124d8d6f3d4ec500028b631bc753b140001dd8b7149f2c4800ea76284494292b196b51af7dc2927d8a1a296ca803765915a24bc7b11ccb06989f,
0xd4407762d3e5890005dc4fb42b66c708310bb22e809f4e4484024a08714825351f94848e518a18508aea7626a80a9e9eea6a74a969b623a6cea7628a2d8c4936340034261e0f1a2346690d4922039b2012218a65214010010002130f083c3b00a915968d463a2da4cb19912bcdca511709422e8548b814b44f4fb14b63850d14,
0xb785992285dc8013d1f84bc7c126c792531446ec4918b1045b08c17c1903505c0b4150246a47e1a721b3129c9a322d32aa19afac029697cbca586ac6e4afa2443415c2048ed40de58c5e52245ab84a1170296b5e3b5669884971a0cad3242e8f643db98088c4c384747a58dc7dc406c9f41ad623769ff5fcc9071b1ee4a885ce,
0xb4b1e2d4c82b451c5d4ec5249b1a516c603bb16001a13516bf2c25b4be0793201c94248c6b6c998448d21eb32b7001c798e10c6a24199535f6b20dec918448d21eb32b706c0041cd9048b375a99056923b9a38e868a389ac10f07b384d64fd34a3925fd3096b47a59d1a96345ae150ab7140edb502b69405c32f66f8b5dbd2d0,
0xb8ca1b7229d1a322d32aa1b92a2173aa21afac029697cbca586ac6e4afa2443415c2048e0223130e11d1e96371f710d40de58c5e52245a86c9f41ad623769ff5fcc9071b1ee12845c0a5a926c6f53b149f2c483bb16516c60002ee27da15b363841aca39d4800249e4484865691f9488c2acea9a86a9a9d122cdd277159ae915,
0x946286142a5a6d88e9b01c00106f64a64d4007b13a5fd3096f48a58d16b9943dac1ccb8542add504b69405c8309b28c0dc32f66fcb79bc2cc928336488c59142ee410a48f824d9425f64a9618f24a62c8e98822d85a0fe140398460ba0d81e82a04484004217645af1dab34c424b8d06569921747b21edccd48fc34e43662539,
0xdb363965804a3f936904a6a432b491ca31430a153d3dd5350d52d36c474d8926c6f53b14001a130f078d29a324407365404a452ea90cb0d5f54d55d492419b8d5ce3b4f36ad24d2b4733d64d7e58b5d56156c5835a2e2e86383a0edf681b7ba0571e9b5bfa536e68f5b7a3530884cba1f12d075cb21c86927ea3f9366b6c9a47,
0x8a48fc25d96a6964a9618f24a62c8e98923186011a140388460b60d81d82e050835946a06f2c62f29122d4d48fc709422e052d34e43662539719436e453a34645a65543729446e854835f58052d2f9794b004462e3ee20d58dc61c23a3d2c60d93e835ac40e363dbb4ffafe64a57d12ea76281dd8b28b6313e5890005dc4fb42,
0x9431111514ad5852d5995bc64579d4ec5000654cb1afb596c2d441e13a06f65e4293b10050435a472d250c4446256d1514ad5852d1915e0360020e6caa459bad1c7434b1e2d4c82b5e2306b27e9a51c80f6274bfa612de914b3a34d80f0b5839970a855baa096da8159c62f65181b865ecdf96f37a5a126469c9118b2285dc82,
0xc2807706c1041903705c0bc1502725c6810c96ecae67421490c72cb1ab1b80223130e11d1e96306c9f41ad624afa24dda7f90f6e7c7dc4071b1e6a47e1a721b3129cb8ca1b7229d1a322d32aa1b92a2173aa2394a23742a41afac029697cbca595fcc9145b19d4ec503bb169f2c48002ee27da15b3b31214a086b48a5a123984,
0x85089aa012259589ea1623a6c0700041bd97277159a48ee68a389a38e86963c4d64fd34a3901ec4e96f489a84d296b47a59d1a963459b01e16b0732dd504b7140edb502b69406ce317b28c0dbf2de6f8b5dbd2d06f0b324c8d3922316410a490027a3f0978f824daf1da65a9a592a5862c8e98a2376248c58822db34c4218049,
0xd2f9794b13e58907762c0009f6a21b4d503c072916cdac58f423c364fa61c8ac35b0c82603e4b8d02192dd95cce8429218e59921edcf8fb880e363dc2508b814b5c9510b9d5100017713edd804d9a11ec3915c7b58b04e5a06c9f44341586b5dd08123c8916a43db9f1f7101c6c78002eee15bb009639666721417484fc30143,
0x809aaea4920cdc69e6d5a49a568e67ac5aeab0ab62c1ad170741dbed036f740adfd29b7347adbd1a9743e25a0eb9643911fc9b493637a9d8a4f96240009f0da5081e039488918d2d9c9fa694849ad20b30e9b4bfa6171a865c2a14e297e3865ef648e3d8e382d59533529bb578ba9a91f869c86cc4a7268c8b4caa866beb00a5,
0xd8233cdee813461cf6de8d27cb120004f86d35b2cecfd026f4b46dbd1ab0467a590e868c9eea714d48002521d9d3593f4d2d9c3523f0d390d9894e4d191699550cd7d6014b4be5e52c47f26d3e589493637a9d8a001c784f86d3545081e03948891acf4cbb106be5c0f6698a2eaa15e4f96240071e13e0e5231ad487674b0a42,
0xcba1f12c8721a49fa6b6d013b1011895d56730891acf245b360e00083d4e111e711a91f869c86cc4a7268c8b1afac029697cbca586ac8bccaa86516c627cb120eec5800e3c27da10366a21b59535f28568687dcda80e41854c822b660ebb5c5671822413d0ad12d3d3471d12cecfa7cb12516c600013e1b4a10392746b6d02d1,
0xcb3b4876acd3106bf6864b8d0725442e754428768987c62013669bbd00b676638fb884f96240017713ed081b3510dacaad1a70078ea62384f48d22122ba8486e9fa9d8a000d0987143b44014a087527e1989e8568b6a9629a918969e9ab9c769e6d5a399eb26bf2c5aeab06b45c5d0c70741dbdd02b8f4dadfd29b6f46a61109,
0xb2b357694029410ea4fc3313b0b316d52c535231354035738ed3cdab4934b64d7e58b5d56156c38ba18e0e83b7da0771e9b5bfa536e68f4c22132e87c4b41d64f42b1a49fb12d3d1ab1cad1ccf31312f60d68c7f5a0dee815b7a346a47e1a721b3129c9a322d32aa19afac029697cbca58516c627cb12000bb89f2840e4369ac,
0x809b34dde805b3b31c7dc403bb16516c60002ee27da10366a2c7436da8a02de166db5a2d600cbcb01c49f2c480013e1b4d6b45b4e390d24fd967690d48fc34e4366253934645a6554335f58052d2f9794b00017713e5081c86d3546b2d350fb9b501c83099904524a0cd6516180248264843b8fb889894e40017713e0218e86d,
0xb4e5244fdd0141747558b08076e443db9f1f7109f2c4945b19d4ec50002ee430a103c072c7435b2b00adf1c1243b572bd2398148a5fd2197eea76280071e078c7594d64b5543ee6d40720c2264115b3075d3e58900027c35c9535ad76d4c566bc461a2da7275680d65a6357695955a399550c1c00107a9c223ce228768987c62,
0xf53b140eec58002ee27da10366a2c76d71c76aca9ac9afaabc5de470c06451f083c7a62b6b003b7221b17987c62e3ee213e5890005dc0403963a1ad958056f8e2923dad34ad2140d855ad540abc8013c9f2c48002ee0e435b7c48ec56d600420f1e8858262120958a89e83e8fe40ad66362bec21a590eba1a4280b146d6264e4,
0x8f89683acd24fd35645264d40b9943dc830835b6a6cc1d76b8ad2b25aa92833594586009209950d06483164b30c920bfc354fa0db6a003b72426dd038d8f3523f0d390d9894e5c650db914e8d191699550dc9510b9d510d7d6014b4be5e52c21b1781c00107a9c223ce228768987c62013669bbd00b676638fb884f9624a2d8c,
0xdc0a5a50ed130f8c4026cd377a016cecc71f7100eec58002ee27da10396396bd48b4f36b1483358b5d04fa7248615f1354031a480d24d2d222596156b20e0112004f21126883499a0b722c523d52b4a241a3e32318123d7d59238ed5953141749578baa4495e91ed6a43b56e2e86383a0edf681dc7a6d6fe94db9a3d30884cba,
0xd00b676638fb8806d6c18e5af0005dc4fb420721b6d90808c4ad89d5a06bc4626554300027ca10370721b4d6db1b5cd424eb1cb5e0e00083d4e111e71143b44c3e31009b34dde805b3b31c7dc4753b140eec5945b18000bb89f6840dad845668b69c9d5a06bc460d65a60d93e835aee3563f6448b50e363e5e52c99550dc2508,
0x8788c4ad8024828b8aa5af1da654341920c56b0732cd30d92cc32482ffb2933c354fa0db6c8a086b8a8a55a849d6396bd3cd570e363dc650db914e9c9510b9d5101ea7088f388a1da261f18804d9a6ef402d9d98e3ee201b5b028b6313e589ea76280017713ed081cdb3b4aca88b9aab4c6b6d8ccaa8650ed130f8c4026cd377,
0xd3a28768987c62013669bbd00b676638fb88276202312b66bc76acd30d725442e75442821ae2a2956a06f2c62ef709422e052d06d6c13e58928b633a9d8a0005dc4fb420d66aedaafa717432c91c7b8f4d9ab2a498442aaf17791c3013e5890005dc4f8370d691e2d9ab6476d158b5c5691843ed64b544f00293b100ca2c313f,
0xdb734ad213fd855ad540abc8013c9f2c48002ee0dc35a4789adf18adb6a06df16b5b9a3d610d2b484ff2d0765502af2004f3148f441a3e323b6801db910d8bc91a57a432f1581552452d15614b328b0c0124132a1a12598632418b2417fb1c16b2217703d4e111e7144c9c91683993c00a4fc3c45c552d60e6594600e3286dc8,
0xaaa48a5a2ac296651618024826543424b30c648316482ff6382d6442ee07a9c223ce28993922d0732780149f8788b8aa5ac1ccb28c01c650db914e8a1da261f18804d9a6ef402d9d98e3ee209d8808c4ad9af1dab34c35c9510b9d510a086b8a8a55a81bcb18bbdc2508b814b41b5b04f9624a2d8cea76280017713ed08359a5,
0x83d4e111e71143b44c3e31009b34dde805b3b31c7dc4036b60516c6753b149f2c48002ee27da106bb73432e3d36714bea6110bb2471dab2a4abc5de470c04f96240017713e0dc35a478b66b591db838ed59525935f5578bbc8e180c8a3e1078f4c56db38ba18df681dc7a6d6e68f4c22132d0758076e44362f24695e90cbc560,
0xcfd34b6dcd5db58b41cc9e005899391234af2762009f8784865e0a086b48a5a1945868c4ada2e2a9ac0aaa2a295ab0a58024826bc769ac1cc6a06f1950d06483158e0b5b34c36ca300b18bbe4b30c920bfe442ee00edc8d48fc709422e052d34e43662539719436e453a34645a65543725442e754435f58052d2f9794b086c5e,
0xd0f700b91be2d7720c26420a8aa055e4009e9283358c23c6288d5945863523f0d390d9894e4d191699550cd7d6014b4be5e52c28768987c62013669bbd00b676638fb8806d6c01cdb30d93e835db90e363e0c018838087a9d8a07762c0017713ed092390700b6ea8f4b41dd6e281b484fedf2db5502aec523d1068f8c8edc1ac,
0x83bb16000bb89f684c7523dbd398d6555594607584bd49118a9f2c48002eee341b86d48ec92de1da6beadecd310ace6124b8d04f9624001777260dc36a476556ee3a13f0f0c4a6b93b8acd1c7445c552d347b3491dcd16d3cb3b3ed788c35821e504359ac9fb1514a9a51d66ac8a4b9a4cd42694b5a3d326a05bca0b6e281dcc,
0xda76bc460d64fd34a42661d36b8d43264d40714beee650fabc5de470c0720c259147cac96aa4a0cd20f6e994586009209925bc357695955bb3523f0d390d9894e5c650db914e8d191699550dc9510b9d510d7d6014b4be5e52c21b1781ea7088f388a1da261f18804d9a6ef402d9d98e3ee201b5b00d93e835db90e363ca2d8c,
0x9a322d32aa19afac029697cbca584362f03d4e111e71143b44c3e3171f7100dad8247b7a6aed286c9f41aedc871b1e026cd377a016cecc145b18000bb89f684c7595805b7f2bd2197848a5a2b02aaab0a59ac10f6a03fe5e52c9894e7a9d8a001c784f83c06ec752332935b6f83993c89116d524615644ee2b357216d748ab45,
0xd39719436e453a34645a6554335f58052d2f9794b086c5e07a9c223ce228768987c62013669bbd00b676638fb8806d6c0364fa0d76e438d8f48f6f7a9d8a4f9624a2d8c0005dc4fb4263acaee047c20f1e9918c062a27a47afb902b5dc5d0c6fb40ee3d36b7347a611099683acd24fd35b6f99458600edc8d48fc34e43662539,
0xb2200970a429410d6914b445452b5614b35821ed407fcbca593129cf53b140004f9420780dd2313a35b706429410d6914b445452b5614b3501fe6b27e9a51f12ee94dbea0ee0974c8615ec6a5393b7ec4200235839842e1ed9460641c2121126124462c2e4c349121b2590400800005b7e6aed28076e443db99a91f869c86cc4,
0x8a5a5f2f29610d8bc0f5384479c450ed130f8c4026cd377a016cecc71f7100dad806c9f41aedc871b1e9f2c4945b18000bb89f684c76e18732780162daa4282e92af1754892bc9f8784865e22e2a9ac0aa9ac1ccb28c0e488c565160592ca421b17b8fb8828b633a9d8a4f96240017771a020a103c06e1b58ea46274c518d356,
0x800e3c27ca103c06e1b4d524448c4eae201820d1f20ca35009709918c06ae71d8d8af62a27a47afbb26bf243ae9902b5dc5d0c70741dbed03b8f4dadfd29b7347a611099743e25a0eb3493f4d6dc1276202312b66bc76acd31035645e4b8d065770123dbd3523f0d390d9894e5c650db914e8d191699550dc9510b9d510d7d60,
0xd00b6766003b7221edcd09b74e3ee2038d8f9794b1c2508b814b524d8d4f9627a9d8a28b6300017713ed0ae2c478a0a209fba069933521009483371a49a568e67ac2ad8b06b45bed036f740adcd1eb6f46a5a0eb964390d24fd35b704d48fc34e4366253934645a6554335f58052d2f9794b11fc9b28b633a9d8a4f962524d8d,
0xb4348c0f2e3c8848eea52294448650ca14bf07a9c4a084e27e136a526b88c9a8a2d8cea76280034306f71804a417e890dfa90600842dfb9097ec4eae22472d2914b455852c8400435037883c97a0d25c82c96d8c5e46ac7ed258812245ab1db861b27d06bb720dad823f9360f5384479c450ed142096ec3e3110d8bc026cd377,
0xa44b9402108bf341afbd07bf1416e4404a4820c012104b7216fdc84bf621afe89d00527af691f00921edcd09b7428736c9fbdb4872f8a0bdc28b63124d8dea76280071e48c0f52231d481726322412848fca0945b18000a103d484502a5dc8012914a2243286904a154a9808fe4dc479c450e6da49b1a0eec5f53b14516c6000,
0x8818b81dc9e005276f651f948a9a525205c96392eec69bc6a2a6e2a4c1282f7003b7221edcd3dd583523f0d390d9894e5c650db914e8d191699550dc9510b9d510d7d6014b4be5e52c35b3849fbdb4872fb8fb880d93e835b13b3a785b0ac207971da15c58c9254a1cdb729446e85480e363d3e58928b633a9d8a0005dc4fa46,
0xaad40b702969a721b3129caab4297229d1a322d32aa1b94a23742a41afac029697cbca58d0ae2a7cb12516c6753b14000bb89f48d72e3e1078f4c8c6031513d23d7dc815aee2e8637da0771e9b5b9a3d30884cb41d66927e8049046aed2b2a1a0c9062b0f8c5259884906060252459b3b5654e642096ed7d5db5955c435fdc62,
0x91699550cd7d6014b4be5e52c48d72c0017713e6b036a45b993f4d28e43571ce59d1ab7d41edc503b6d409c12ea6f8b61bd2d1b146d6c21a5b04679a7293690a09a327c8a619e2685c89615ca04644825351f948a9e53ea694b489728364fa0d6c4ece9e16c2b08d6ce14872f81e5c78c9254a1cdbe3ee2038d8fb9d510d48fc,
0xb1513cc4c4bc875d32056bc7f5a0e0e83b7da06dee815bfa536e68f5b7a352e87c4b41d72c872246b96505ee245b981b27d06b627674f0b615851924ab94a23742a4071b1e6b670f1f710516c627cb12000bb89f07a508d2dcda6d71a864c2212e297d9a49fb238601ab1fac88bb31d2d5578bad592d06a47e1a721b3129c9a3,
0x97713e0f436dd0b4ac707eb2a22f2f2964caa86000bb89f0101b4d5dcfb4ac707e809898ca88b9aa9fa696e686c9f41ad89d9d3c2d856146492a1c6c79a91f869c86cc4a7268c8b4caa86e5288dd0a906beb00a5a5f2f2961ad9c3c7dc427cb12516c60002ee27c1e942b9d1912196147e5492094daae58ea8956a9e5418d8af,
0x97713f7494dc540dad40de31c16b63177c885dc1aa7d06dba050ae7071b1ee12845c0a5a9f2c48002ee27c1edd18eed1ccf31312f60d68c7f5a0dee815b7a352c8721a49fa6aee79a91f869c86cc4a7268c8b4caa866beb00a5a5f2f2961ad9c3c7dc424174c90dd3a45750025f493b7b28fdd2942b9c516c627cb13d4ec5000,
0x9770781ad8eb51354026ea1099874dcd24fd1413ecd4c9234f244d1c9014b5840009e3546b8d65d399cca86831c16b259864885dc1aa7d06db4c6b46f4afa256ca80376b346ae260088c4c38a2d4a98111e711437520e00083dba291ae5837b8cd0ae2b92a20e12845cea897029690f6e7c7dc4071b1e0eec5945b19d4ec5000,
0xa7cb12000bb83c0d6509a880835b754008379060e6c82469be9166eb5d22ad4c82b4f1f4d347b34b1e2d24773471d0d14713431bd326a0cbfa632ee954b9a4f2de91cb5a3f2ce8dcb1a2f2be898a09f629697cbc2006b2e99af866c952c30e456841ec42807704c0790c96f0852410f6e7c7dc409fba40eec5a7cb13d4ec5000,
0xb8813f748001770781aca131d6a26aaeb47427e1e0a086b8b8aa62a29506c0041ca7ba9c545894da277159234df6bc461ae9156ae42da990569e3e9a68f66963c5a48ee68e3a1a28e2686379ac4d69952b264d419874de5fd319774aa5cd2796f48e5ad1f96746e58d1795f44c504fb14b4be5e100e3ee204fdd2ea76281dd8b,
0xb51bac6aeeb89fba49f2c483bb17d4ec50002ee0f03594263b766421acba62827d9afac09f2c480013c1acd558c149762548058ecca48a327224c8c8531b1f2c647ab151d8c3c6e4c9a8331e9f4c3a6f2ee954b9a4f2d68fcafa262827d8a5a5f2f07f10f6e7c7dc409fba4000bbb1d35775eb01aeba6296479adbaa026ea71f,
0x86b8ca6a852ddb0020e55f837b8cd84f13423256761957e588e548f38620cdf87937a1d2dd86fb781c72ba8acb0a332ca8ecb6a4b2fa99ccda920eec5a7cb120003803c0d7194529afbb53f4d78df35a374d48da34ef94d2be4346f8e57515149761bbac4afe64955a0455280d53a0268771ae0d0806c005c2aef073276c69bc,
0xb4d1ecd2c78b491dcd1c743451c4d0c6f008baad40de4c9a832fe98cbba552e693cb7a472d68fcb3a372c68bcafa266b2e9d8cbb02827d9afac0296ed90f6e7c7dc409fba51924ab1dbb20eec5f53b149f2c4945b18000bb83c0d6508d55dcb8c0d800b421ba0e6b11acba66beed4aea2a1c6c789fba40eec5f53b14000bb83c,
0x945b18000bb83c14ac3c861afbc1189870db012fb257515001c78529abbbeea52348848aea121ba7ea76280003c28777a3130e1b6025f64aea2a2927d8a1a5d2f47e9aabb9706843855dd2245ab1dbb3c7dc409fba4000bb83c0d650aeed900700058722b06ea5a09cb4ab25a48682b48d37d22cdd84091dae9156a6415a78fa,
0x9aebc2692c22d96931164089d62a8e20c0192100108583a85095eb4c9865a351928c66c278a4cb15922c06cec3220f0fdca91e71a445c31066fc3c9bd0e96f83bdc991a6f038c87b738c9256585199654765a52196d4965f53398b4f265d4699b52404462e3ee21bb2c58f423c364fa0d7774a1dde0e363d3e589ea76281dd8b,
0xc1396801db910f6e684dba000e3cc399032264c0118e10cbc92d086c3e8248ad08c8c01163987de235afa158d5f35d784d5ddf95d45487b73e3ee204fdd20005dc1e0a5bc70f8865e04230cc0446221edccd75e135777f8fb8813f7480017707829587de2b8c0d800b421ba0e6b11acba72ba8a83bb17d4ec500013c0f0529aa,
0xb7da06dde805cda8572e9fdc7a717169adbfa576f6945b9a416ce8a0a09f6296f186c9f41aeee943bbc43db9f1f7101c6c789fba4000bb83cbcc8ac0445e82603c865e4000c399032264dc780231cbca0108583c2120d48383185696613a4f84a93297137a544d2941324200210792f41a4b90592d00400292c400128ae104b7,
0xa2b4232300448f95d45487b7335b3841e5e6e3ee200017761c296f44ba1413ecd4c9234f244d1c9035f5804fdd235b3841e5e6e3ee2000177642292f3de563b60402c76652335938c9646301908bc6362bd8c8a862a2798788f92ac2649b0791ebee46af890eba642ae4902b5e3dac572343dc7d0e717431c4d0b70741dc0d05,
0x8258300660b0150e363c0446261d7a78fb8835d7a93e5890005dc84deb1b92be269aaba627ee91ad9c20f2f30088c4c3af4f1f710516c60002ee6baf55e563b75d9190a00b1d9939126363e58c8f598f4fa61d379774aa5cd2735574d90de71413ecd7d6014b7a087b7313f748d6ce107979b8fb880005dd875e99684361f412,
0xbee4f9624bbdec0006bc52ded9f41b58086b5b924063483146c912bb174770a41d41a03e42802109bd641e1fb93234e3488b7e1e4de07190d87d32ea34c5a792da92cb0a32846198a4ac06baf50088c4c3af4871b1e43db9f1f710000bbdec89323c5fc8715d2044ec7f12ccb534b234a6c6d21315470c4d1943008f0981ac1e,
0x83752d570b95592d2d426a24695a9dcd32733289ecc8d87351604cb57f324d548434b1e2d14713431bc0f670aaf3c66ac6e1ac9753069a4b7a472c68bdb3a292be8983bb165def627cb126bef7000e3c688d31a861ec71909781437c2f089fa580f6259abbbf2f6979afbdc00004f1e14b7bef68a4ac0000d7dee8945e6ae071,
0xd02b8f4dadcd1eb6f468bac6c98442e5a0ee9643a036da76aca99a428168c9eda929e6889d2af177aa055ea7151ab45bea614c48d2b41c0014f66e93c9b906f64ac61bd6bc461ac10f6a03fe5e52c9894e66554370942157a06b814b4bbdec4f96241dd8b001c788631c20cca988b1362ac7d9197813e6a81e1adbe20041caa2,
0x83bb166bef7145b180038f1a234c6a08630f63841995311626c558fb236581c04f9aa0797cd6886c8d89e4c7d8233c5d271d7e326d59533464f6d494f3424db578bbd4e2a3568b7d4a28c91a56a7b3c1670f136057ee12845c0a5a9f2c4977bd80038f30f626c7d91b2c2f027cd52ae8cade9be38a0737ca71b8ba18df681b7b,
0xd8c35f7b800009e3c43187b1c20cca885870be82f8ba4d191ebee40ad70d93e835aefb1a6f1a8a96ab25a5234ad4f6646bf9926877181b0010737c8b9d67717431c1d076fb40dbdd02b8f4dadfd29b7347adbd1a9844265d0f89683ae590e43493f4d6df18c9254a1dde2f3571c250855e81ae052d719436e453a2ef7b13e589,
0xb83a0edf681b7ba05674f0dc7a6d6fe94db9a3d6de8d36158530884cba1f12d075cb21c91924a9a49fa50df49ad9c20f2f9b94a22e32869ab899742a45c8a7427a7d8a1be05e6ae1a392069e489a9924296f7b1045b0540931246305c0b31446f0640d31e49508c17b2049d09419b224a509c1b32d4d30c024177bd89f2c4945,
0x83957e6927ed572c7192221ad1fe91a56b611acd445b83d7d69eead9789f85d4621731665c45949963324582c895e6e5288b8ca1aabd03384a106ae265d0a917229d5c0a5b2f2961a392069e489a9924296f796f8dc0eec59afbddd4ec5177bd800004f1e638c683889fbea2f8ba4d191ebee40ad70d93e8b9d670d6c4dc5d0c,
0xac88f62403855c6ef401a18de2f17c0d64bab6745257d134f9624d7dee001c78d11a6350c3d8e3211437dd6447b120dde803431bc5e2f81ac9756ce8a4afa262827d89fbea1c2fa32049cc6d21425067078131a392069e489a9924296f79afbdc00004f1e218c3d8e10665442efb2ec90e2c1c1d0769ea3edfd2906c0065d0f8,
0xc4f690a01c0d056f3406264e4b7b49adad1627e1e25c0f6960388a086b8b8ab1a628b6889d22a29aac25eaaa15fa98532ac96948d2b41c0014f66e81bd92b186f4a1dde6bc461ac10f6a03fc1ece19794b26253999550dc250855e81ae052d2f35713e5892ef7b0a2d8c07762c0071e218c708332a622c659209f3541c0d6df8,
0x946ab25a5234ad4f6782ce1e26c0afe324954f9624a2d8c2ef7b00071e61ec719232c3541c1c2aae71adf1c138a2e45081cdfb9f41ad8006d5d5654e658a36ad655634e5231743c4520cc9f2c48000e0e35c1039ac04fefd4d1902b58bac6c0d53e836ad82f3570bbdec4f96240007070adf0b9278b0b7e68f5b8a072d07737c,
0xc7b347240d3c9135324852defe3edc58722b8272d18ea488412dc1dd8bea7628a2d8c2ef7b13e58935f7b80000921c430835fd17c5d268c8f5f72056b977bd8000bc37c7145c836dfc9f41b57e06b5df648e3d8d378d5952b515351683ac550d65000293fbf44f42d13b0b31354034934b616fca7931f5f8c9b424db584bd54a,
0x86a9f41b6fe173acee2e86383a0edf681b7ba0571e9b5bfa536e68f5b7a3530884cba1f12d075cb21c86927e9adbf05e6ae394a22e4a8838ca1aabd03384a101c6fa9ab899742a45cea897229d5c0a5a27a7d8a1beecb534b254b0c812731b484c611eb1045b0c023c280730941941e04b074114150224200210bbeccad3242e,
0x9a5212d58e34c3a6d6497cdc6a1868e481a79226a6491afbdc9f2c48001481ac4f9aa7177fc008394da0de41d4a28cd0c6f03d9c291a569acba66ac6e4afa262827d83bb169f2c4977bd86bef7000e3c29187b2455c1ad3d09ebfd7ec1c001286ea41bd9207b139234ad6bc769ac1cc6a06f13d9e0b34c36ca300b18bbece313,
0x9780da5c84f9aaab15a01be015d1628dac86156d39491709f85bc670380020f62703752cd40de175169558b25592d32598658c5df2217724695ae4a88384a106ae265cea897029689ebfc9ece5b583985cc61d946012417f8a5bdeabcff5bfa0c9f2c4977bd80eec5945b1800004f1e61ec718db242f0e09c686bc013f4d690b,
0x940b9050df483c0020df00839524914bfa432cf558b2569315528a3565301564b4a4695a6ae260a5bde0eec5977bd800004f1e61ec718db286585e15706d2e4d393d09fc04b5dbed03901346dcd1e2ea2d25a0eb910bc8d24fdb1a6f0d691c6a2a59b0abd347240d3c9135324a66547709422e052d2ef7b0d7dee4f9624000a4,
0x9afbdc00004f1e638c6d925bfc0a72eca4864f57f8504fb13f4eae4d0d71b800354fa0db80d579feb7f41852def2f35713e5890000278f30f638c6d923286581c1c1604bf8e2e8637da0771e9c5b9a402827d89fc049ecd9b4f36a5cc5658b5d521d748a5bdeabcff5bfa0c9f2c4800013c7987b1c636ca1961787041b701bdc,
0x9ab899742a45c0a5b2f2961a392069e489a9924296f796f8dc6bef7753b140eec5977bd800004f1e628cb1570712e827f03001072a481ba96aac592ac96948d2b53d9cbb28735a80ff69e3e9ac10f07b384d64fd34a3e157a069774a4d5c4c9894e6e052d9794b04f4fb1434acd1c9034f244d4c9214b7bc1dd8b2ef7b13e589,
0xe0455e7f9c1d07b7f81596a6965298192a586349058aa3886011a1603e8500e20f824830060835fd63a9218722b8412de09cb414b7bf8fb712ef7b0d7dee0000248710cc0f40edcd1e6f8b6a5a0eb90227cd24fd693116b4c988c9110d68ff48d2b5b08d66a22dc1ebeb4f756cbc4fc2e62ccb88b2932c6644af3729445c2508,
0x9b34ee6cac0996b166d0a1dde6923b9a28e2686379a78fa07b384d65d370741d579e3356372dfd2b9774aa5ad1f96345ed9d1495f44c504fb4f9624bbdec28b6301dd8b35f7b80071e148c3d8ab1b13d8227e1791605cc46171116d3c7d47a5906b2e9b77a006ac6e4bba556ce8a4afa262827d89fc0c5d456c865d85be37070,
0x94648d2b5399d84f672d3b9ca4f26e6cd1dbb28736c61bd6bc461ac10f6a03fc1ece19794b26253999550dc2508b814b557a16b914e93e58907762cbbdec001c785230f622c558bb1d648ca84f9aa35b825764871601c2ae1789a8d454ac550d65027213f0cd1353fc535200d8008394db558b25502af528a324695a9ccca27b,
0xa2d82a04cd4c9234f244d5c4c3472404f6086349060f8276288de0c81b61c8ae0980f21981c52defe3edc41dd8b4f9624bbdec28b630d7dee000024871720e182afcb7da065ce318719336e68f1758d81aa4e27531b2d07758434a1b6d3d863535f8c9b48502d113a34a50cd09368380020dd5bd502af548aed4c29959cc254a,
0x9afbdc0000490e2e582c0083756e0e540d502af59cc234934a91a5683d89d616fcb5e3b49ece5b58398d40de27937366986d946016317786a9f41b6fe179ab8e12845c0a5ae3286aaf42d7229d392a2173aa237da076e68f4b41d6e2e865c7a6d308849a49fa6b704b2b4c90b822b254b10a01db1c48f08415b1647506c10310,
0xbeb4f756cbc4ee912bce472fe0e182991a5384c0ddc2508b814b557a16b914e9bed03b7347a5a0eb717432e3d36984424d24fd35b82595a6485c11592a588500ed8e2478420ad8b23a8360818822d82a04cd4c9234f244d5c4c3472404f6086349060f8276288de0c81b61c8ae0980f21981c52defe3edc41dd8bea7628bbdec,
0xb83c1b41dc1567b7f4a4b960b6f740adbd1a9743e2590e43493f4d6e09719434d5c4cb914e84f60865699192a5863891d8d24162c8e98a2376208b58722b85c1161403b8420ae0f8278360820c81b82a04e0980f21981cd4c9234f244d1c9014b7bf8fb7135f7b80000921d8315183600357cbb03993a91a56b56182d445b83d,
0x8000125cdc6e0e0020e6d0037b824ee2b343b8e0f627345b4ed788c35821ed407f86c9f46b27e86b5fe6947c38ca1b2ee94ccaa877229d4c4a732f29609e9f6286958715db6fa83a4770e6adc59a392069e489a9924296b546492a50dc371e6e75a24bb2c4d10c42510ec19218564911860eec5945b186bef7249b1a00004973,
0xb2c4d10c42510ec19d4ec527cb125def61afbdc0eec5a49b1a516c60000125cf07ccf4f269da84d213d3eeca9cab0c69adc5031434713b3df6f8b6adb5020e13e9bd5670d6bfd8a2378320718e2478420b052d6a8c9254a1b86e3cdceb44976589a21884a21d8324089b92230c36ae9707836430ac35f7b81dd8b493634a2d8c,
0xe0c4f9624bbdecea7628d7dee07762d24d8d28b63000009705723084df6ba455a990569a3d9a48ee68e3a1a59a969e3ea64d4197f4c65dd2a97349e5ad1f96746ec3c636a1350d65d31413ec354fa4ef53cbcd5c13f4e838b04b93435c6e0e0daba5c1e0d4e7536488c390c2b123b87356e2c52d6a8c9254a1b86e3cdceb4497,
0xf53b146bef703bb16926c6945b1800004b8213d845764871601c2ae1789a89ccca277394d466fd8132d650e6b5d22ad4c82b4d1ecd2c78b491dcd1c743451c4d3c7d35821f3129dcc9a832fe98cbba552e693cb7a472d68fcb3a372c68b9acba62827d89fa7491dc39ab716296b546492a50dc371e6e75a24bb2c4d10c42510e,
0xd4813d8441dd8b2ef7b0a2d8c493634000097041c7092ec90e2c03855c2f1351399944ee6c9a8cdfb0265ac59b46ba455a990569a3d9a58f16923b9a38e868a389a78fa9935065fd319774aa5cd2796f48e5ad1f96746e58d1735974c504fb48ee1cd5b8b14b5aa32495286e1b8f373ad125d962688621288760c4f9624bbdec,
0xe12ea76281dd8b28b6313e5892ef7b124d8d35f7b80000970521f0a9734800252196148a5d6aba92abea9924d8d000919a735647c0e70a0808c4ad89d5c1286e1923b87001c7c4fb5f0786b41be13930d846b03d7d65e27e1711a45d456c996332197616f8dd5a24bb2c4d10c42546492a50dc371e6e643b06173c1ee5288dd0,
0x93b10050435a452d11895b45452b5614b0360020e70a23f9360f62735e3b4d5ce3b4f36ad60e635037966986d935f562d7459460163177b8bbff2385e86a9f45c27e06d5d25d45696f15491dc39ab716296b546492a50dc371e6e75a24bb2c4d10c42510ec185cf07b8ca1b72308384a1170296b92a2173aa209ec225e6ae071,
0xdb8a072d075b7cbf26927ed8434a6b48c3489b8d7d5b3474ee90004c6310112c2aa432f04ea42d6055491dc39ab71668e481a79226a6490a5ad51924ad6892ecb1344310945cf07ccaa86e12845c0a5a27b08871c248fe4d94370dc79b990ec186bef727cb13d4ec5249b1a0eec5945b1800004b820780dd3c244280d670b485,
0xd8d28b63000009704d430c5fc717431bed03b8f4dadcd1e9844265a0eb0d933cd24fdb2a730d690f6b3858a086b8a8a558e2478420b0d5b8b347240d3c9135324852d6a8c9254a1b86e3cdceb44976589a21884a21d830b9e0f9894e44f6112f357038e1235f7b93e58907762d24d8d28b630000097040f01ba78488d470bd1e,
0x9704f01b30d16848985eac2964f26e6c61bd6a18613e589000025c103c06f866865c7a6ce2afe4c22121b27d37da066927e86b5df6e6691ad1ff634de31446f0640e1ab71668e481a79226a6490a5ad51924a94370dc79b9d6892ecb13443109443b06173c1f2f296384a117029689ec225e6ae071c246bef727cb120eec5a49,
0xd89000025c161c01290cb0a412c155d49245b360e000837c328fe4d94370c91dc39ab717c79b990ec18d3cdad8b5d41b30d279373630deb50c305c455c87c2a1c709392a2173aa2384a117029689ec225cf07a49b1a0eec5f53b149f2c4800012e081e61b19c5ba7e4966185d63606a9f45e6ae177bd89f2c48002e4e15c9870,
0x9a992469e489a3920296b546492b5a24b9ab71691dc394370ccb13431c48fc79b9c310950841610ec180eec5a7cb12516c61afbdc926c68000138766093f0d450433c555371494983cc36d3cdad8b5d41b30d279373630deb50c305c455c87c2a1c709392a20e12845cea897029689ec2250dc371e6e643b06173c1e516c627c,
0xa80899390a1dde6b043e625396bc46265543013874a2d8c07762c0003c6a227cd6b56688d20a013ec3d1589d5a068b69c3649c070005399d868771d3c9b90d6b9d3b9b24ea6c41be13b3476c1ec4eb186f6c59b46bc461ac10f6a03fda78fa3593f4d28f87094225dd2999550e62539b814b65e52c13d3ec50d2bb7d41dc161c,
0x86d69c5b8ba1782e58840083954a0dd4ac5a0eb15435940c3c0eec58006a227cd6b566880f1a413ec400041baa9072a462e8788a41981dd8b0000f1a735927f87cbbb228f957d521078f40124145a0e6c54abb242f4ca8c231c2d24f002a46b82c3e3110d8bc01db913b8ad5453fd6656f5815571fc275614b343b8c0d800839,
0xe1f4f9627a9d8a013874a2d8c07762c0003c6a227c36b4e6b32e0d6e22c404ff0fb491dcd16d3b5821ed5c859ac9fb30e9b1ab8e72d68f5c6a196da815b8a06e297db7a5a0df16bc8e17b1f84a4809a25c27e2ad3fb73aa21a91f92f2961a721b3129caab4297229d1a322d32aa19a51f12ee949afbdc5def60000796fda889f,
0xd890000f1c1b5113e1b5a7623a076e68f37c5b12d07758434ad22685502aec523d10600842c1341f47ec6cb210902b55d4841746114832d4f2a00124113c00ac4e3a3242f4ca8c231c2d24362f10f6e601db91410d691ae0d6656f5815571fc271514ad5852c0d800839b404ee3ab471d0d347b4b3b3ed788c143bbd32aa193f,
0x9afbdc0001e3836a227c36e249040163b10f6e6c908732a22ec707eb27224c6c7cb191ebc7dc59aa9fa6b7114c7a7b2e6935caa1cd60e65bca0ae3983d94606e017249218f24461c8414e5cb109791605d45696f15521975d8b3686a47e4bca5869c86cc4a72e3286dc8a7468c8b4caa866947c4bba536fa83809c3a6bef727c,
0xa4069e0df12ad7901345bed032f3572dcd1e0e2c2cb98cb9683b24ab096291e9c8d0f20c012e6d40216098848259904520fa3f6516180248221b17887b7300edc8bacaa648439951176383f58d8f9e3ee2cd54fd35a3e9a76234f26e6c61bd3523f25e52c34e4366253934645a6554334a3e25dd29b7d41cbbdec4f962404e1d,
0x931717432e3d3698442991251a544d108008416e44830042160988482583e8fc86c5e21edcd0692b41e4b291a40426dd00248265445e655436383f65e52c64843a62539e3ee2cbbdec4f962524d8dea76281dd8b0138740003c6a227c361ac356c69a7e2601291cb1a432f0914b455651f5815555852c926c680047cd458d359,
0x89f35989c619728f1648e3c905fe5e6ae35654c1aa4e071941578baa753a891004a43989660eba47934d715a0380020df12a73361628daa3f93650eef0a5a5ee3286dc8a74e4a885cea885d636384a1170296a77394d60e659499e9e4dcd8c37a904bed64b54ca2c337da076e68f4b41d8c523d0076e570e984be208c7924d26,
0xd4d0e13e93949c0d6b9d3a9b1b166d1a7e266fb40edcd1e9683b18a47a20c010858262120960fa3f4ee72802482b2933c86c5e21edcc03b72648439951176383f58d8f9e3ee2cd54fd4f26e6c61bd3523f25e52c709422e052d34e4366253934645a6554334a3e25dd29b7d41c36e242ef7b13e589013874d7dee0000f1c1b51,
0xd5d355784d65611493ecd7dee0000f05009ec54400d656197b4bc524fb13f8a050d2bb7d41cd7dee0000f1c1b51c52358bc4d5932c64384fa4e676035ae74ee6c93a9b1b3476ec59b46c0471af11869e3e8d66270db891ca5119774a6e854899951e65543b7d41d3c9b9b186f4bbdec4f96240003c706d444fe289dc5e6ac973,
0xd40216098848259904520fa3f651618bacf60d93e8bcd5c00920838ca021b17887b7300edc99210e65445d8e0fd6363e78fb8b0d6bbcd54fd34a3e0d191634e435c250835a3fcd48fc9774a6655439894e6e052d9794b04f62a4ee6e13a9b74e66dac69bc6a38a450d2bb7d41cbbdec35f7b93e5890138740003c7078adf3aaf,
0xd8a0000f1203516b24f98ab4806f8ba7e179ab85bc650715d85cc5617115725584c875d25def627cb12001c13902e81b716cfc2de328b98ac2e22ae4ab0990eba4bacf60d93e8bcd5c0e328035aef4ee6e13a9b74e66d8bbdec4f96240038270a6ad8eb90b198b16bc809a2df6819731976e669495612c523d391a1e418025cd,
0x86a9f4d60e659499e1b7169759549e4dcb5037963316391a1f736a04c8228ca2c3004904ca88bccaa86c90874c4a73c7dc5b84a1170296b83c56c707ecbca59d4ec503bb169f2c4977bd80270e80007827cd61ab2f01c18d62f4ff540abc4c9c891804a432f050435a452d15815545452b5614b23f93650eef145b18926c6f53,
0xe2e6ae71ec9c78717431a49a5b8f4dac2df9984429bed036449458f249b7347a95134a4c4c65a0ec4200218a47a416e448300441e4b10692b21609884825a469020fa3f47f26ca1dde00edc887b73426dd086c5e4825f6b25aab87425c3af49162e09fe1f69e6d6c5ae890c2acb861a2e630e482ff719436e453a725442e7544,
0xe1f69e6d6c5ae890c2acb861a2e630e482ff719436e453a725442e75440d53e9ac1ccb2933c36e2d2eb2a93c9b96a06f2c662c72343ee6d40990451945860092099511799550d9210e9894e78fb8b709422e052d7078ad8e0fd9794b3a9d8a493634a2d8c07762d3e5890138740003c13e6ac3831b62b8c24d246c280e000837,
0xf53b140001e09f3586acbc070c6585123c9a709422e052d719436e453a725442e75446383f65e52c65445e6554364843a62539717432e3d3698442ba9d8a0008f84f9ac356d3ae132363ed581ce31748910049409c891cb22432c3135405575240e000837c5cd24d2d85bf2df681db9a3d2d07623f93650eef2412fb592d513f,
0x8b890c2acb861a6bc768b98c3b34c36482ff0d53e91fc9b287779c650db914e9c9510b9d51003b7221edcc86c5e61f1892097dac96a9ac1ccb2933c36e2d2eb2a93c9b96a06f2c662c72343ee6d40990451945860092099511799550d9210e9894e78fb8b709422e052d7078ad8e0fd9794b0a2d8c4936341dd8b4f962404e1d,
0xdc0a5ae0f15b1c1fb2f296177bd89f2c4809c3a0001e09f3586acbc63354916839d5e2ee4f002a460124ec402432f050435a452d11895b5605551514ad5852c0d800839c62d5ce3b1e49364d7d526262e2e8621087b71e9b10a00930885109032c8a3e41946a41e3d315c60c6b1793fc3f70e84b4f36ae1d7a58b5d12385ec8b,
0xd8cc58e4687dcda813208a328b0c0124132421cca88bb1c1fbc7dc5b83c572f2964c4a7332aa1b84a1170296a7cb120270e80007827cd61abc68348b84fc932c64b9bdf2df1b838632729446e85484ee72aca4cf0db8b4bacaa4f26e5a81bcb198b1c8d0fb9b502641146516180248265445e6554364843a62539e3ee2dc2508,
0x90987841e1dd3485cc3e3110d8bc84dba10f6e6c48a871f70e01d33a460135393c32d92e914c4a43310904c38360035a64c03957ed184c3611ad1f969c996321c2ae23f9371924a943bbc0270ea49b1a0eec5a7cb12516c6753b140001e3956f45e71aca00e15713ad5a4e7564bc6334ee72aca4cf0db8b4bacaa6a06f13c9b9,
0xcfa0db7f038cee2f38d4b9d67717431bed036f740ae3d36b7347adbd1a9844265a0eb9643911fc9b287779c1e2b709422e052d719436e453a725442e7544729446e8548013877a9d8a28b63124d8d07762d3e5892ef7b00003c13e6971bce42821d626a808b6a94a2d8c000509ab34827c0e71b22f82e0580100021401002a66,
0x80746cc8cbbd5f548c4e3a45a0e6d354432a308c90bd13c00b14623a460124ec402432f050435a452d0c571746256d5995bd605551514ad5852c0d800839c6c4ff0fa419b8d3cdab4733d62d7458359ed24d2c861571f84a35738f616fc9709f964e3c35e3b4d60e63503789e4dc97516966986d9460163177c885dc5be3906a,
0x9a322d32aa19a5c6e6bef700007827cd663a1fed454b1ac9fb564b49ab1fac7652005c704362f3232eec54abb242f5c7dc3a46012914ba9a91f890cbc2412a66bef7009c3a926c680047d2f4d31a23480deb0d50abd8e40c1068f90651a90d8bcc3e31009c3a0038f3146440171c47c61f18886c5e00928883c7a6385a78fb87,
0xc782e630cbcd5c6fab56482ff0e32643549c2eb1b036afc717432e3d3698442ec91c76aca92af639aa29fd3a9a04e667ec29a4709422e052d34e43662539719436e453a34645a65543725442e75444f26e6c61bd6a03fe5e52c2ef7b13e5890008f84f9a435a0deb0a7689ac762db48c773f4d5e343523f25e52c34e43662539,
0xc4c9c891a4293f0f09dce545c5535815559439a8fe4d943bbce12845c0a5ae3286dc8a74e5288dd0a906971bb60239332a3a79373630dea452d15614b1410d71514ab501ff2f29613b1011895b35e2306b31d4caa865def627cb12516c6753b140001e09f06ed671e8c3920bfcb95f90d53e836ad8000e15c6a78b0adf03863c,
0xdec000e55b0a784e49d93a071c7e358bc4ee932c64b9bdf0e18f1bed03b7347a5a0eeb08695c2508b814b5c650db914e9ca511ba1521b011c99951d3c9b9b186f5a80ff9794b13b9cab28735ac10f9894e4bbdec4f96240009f35ad271f0d62f13ba4cb192e6f7c3863c6fb40edcd1e9683bac21a56918ee2d0736385a49e005,
0xad5920bfc354fa2f357038e3f2eb1b036da02761653a9a089aa02c29a46938f81c0014ee7281be3db28735ac10f4e67613c9b9b3476ec61bd6c0471af1186a03fcd663a729445c9510719435c2508ba152266547b9d51265543b914ea62539b814b65e52c287779c1e2b2ef7b13e58907762c0003c13f9006b1789ab2658c977,
0xe39009292a89566485e8a086b6385a58ae2eac0aaa2a295ab0a581b0010738d89fe1f47f26ca1dde34638258d1734a39259d1b34e3c25bd231418a84fe4021b17b8fb8728b63004e1d07762fa9d8a0000f1a434e6acd712035197a91dace41a1971e9b38a8f130885d9238ed5b1b13fc3ed3cdad8b5d121855970c345cc61b7d,
0xe4148d37e5e1006a13513b9a6b0e6a120cdc6ba455ab90b6a6415a78fa69a3d9a58f168e3a0a1dde7078ae59d1b96f48e5cd279774aa5fd319874de64d416f740adbd1c6fb40edcd20717432e3d381418a84fe404e667da49a52f35713e589ea7628bbdec0000f2c207035b9083e13a00b1855913d0e7592d545b548ca2c355e,
0xb4b1e32de91a7937f63ce035320a6b321cbfa622831509fc805def627cb120001e584c8979402d8663b2f486c5e64e4499190a61e37194914e3ee2d90cba35574e57d139874de63d3e993504d18e096345cd38f096f48cd490297f4c45062a13f900d7dee0138740003c35990eb3972bf8e328686c9f57229d86b9ad31487b59,
0x9aa9fa01d269a51c8c865d4c9a8331e9f4c3a6f2ce8dcafa2668e481a79226a6490a5ac26bef7009c3a000d60a1c9147c504fb9683b84fe3e14afb41e646000d24d6e47c8a27f20000079918d23491dd613221acc872d68f8a0c549f2c480007827b22cd52f22c2432ec0e19093a9a04e667dc1e2b69e3ea5dd2a4ee69ac39a8,
0xd1eb7140dbe63c0e32e53d9904ea6353998cafc64da127088f38187c6221b17887b7300edc93b9a14f2688d1c9034f244d4c929894e665543709422e052d719436e453a13d3ec50e4814b584d6e4769069004e1d079918d7deeea76293e58928b6300058563bc7b24de500b6198ecbd21b17993912646429878dc6524538fb70,
0xb134ea775399dcb7347ace9e19683adb0ac23493f632495356e2d3db89286e193b9a14f2688d1c9034f244d4c92709422e052d729446e854813d3ec50e4814b584d6e476906901e6464f9624d7dee28b63000585e3f92a1e90a0088449890903349d24c1946a41e3d31f208012413151d92fe4b32a22ec90871aa9fa69475cb5,
0xe4e341617258004eb934cfd85c9600139e4ca06df31e5b9a3c1c65ccb41d69ecc827531a9ccc61a49fb5f8c99ab1fad093831dc9311e7030f8c5c7f2538ca1ae12845c8a7570296cbca5827a7d8a1c906a6491a792268e480a5ac26b723b483489e4d12773420f3231afbdc9f2c4945b180270e800b0b92d6c06c91cdf68186b,
0xd1d25091a56a100109ecc800200083c97a0d25c82c96d7e32601522d25880d093842096f11e7030f8c44362f2136e843db9f1f6e0abd031ab1fa01d234bca597029683cc8c50728945b1913327977bd80270ea7cb120004fb1cca41722664f0005072885b89993c0013fca0a081e6466939380044cc9e6953e589b0b92c00349,
0xdb9a3d6de8d4c22132e87c4b41d72c87238ca1b7229d179ab81c65c86c91c1ad77d8d378d454dc54ca6c732927731c9e4c7a7b3215f8c9b424e111e7030f8c4e12845c0a5a0270ea7cb120f323145b189d726a73c980004ff1e34b952609430da516c613fca05072880063b15329c64286175219674825991f96562a8ceac969,
0x86c91c5e6ae0719729ecc827931e9dcc757e326d09384479c0c3e311a392069e489a99253129cccaa8773aa22ad40aaad0a5c8a741ad77d8d378d454dc54ca6c7329384a117029689e9f6287240a5ac26bef7177bd80270ea73c989d72683cc8c9f2c4945b18000d671ecab7f0b9d67717431c1d076fb40dbdd02b8f4dadfd29,
0xe550d6bbec69bc6a2a6e2a653639949c650d709422e453ab814b44f4fb353248d3c9134724050e4814b5853e5894e79313ae4d079918d7dee28b630001accad40adbc736f4b42dc5038fc251be2d72e13f2404d12e632cb78cab7d41e4ab097058b1c8d0fb9b502641146516180248265445d9210e3553f4d2e542ea2d2442f2,
0xe5c5840f323464cb2001b0e5b9c4516c6143cb000223e5a92a516c6143cb00023265970dc7b2b8002879627083cc8c6b32b000e3d95efe179ab85ceb386c91c1c65cb8ba18e0e83b7ba049e4efdc7a6d6fe94db7a35674f0b7da0730884cba1f12c8723615856e6691a49fb1924ab1446c6adc594370c019b827b3769dcdc71e,
0x6459accac0f323342cb8d872d800cba9c01e64688f96800342]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (51328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end H4

namespace Augment
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def g (r : Nat) : Bool := (3937060992 : Nat).testBit r

abbrev Full (M : Model) := Valid 5 6 g (fun r => r < 32) M

def reads (M : Model) (i p : Nat) : Prop := M.s1 i = p ∨ M.s2 i = p

theorem sv_stable {M : Model} {p j k r q : Nat}
    (hbit : ∀ u < 5, u ≠ p → r.testBit u = q.testBit u) (hkp : k ≠ p)
    (hprev : ∀ i < j, M.w i r = M.w i q) : M.sv 5 j k r = M.sv 5 j k q := by
  unfold Model.sv
  split
  · exact hbit _ ‹_› hkp
  split
  · exact hprev _ (by omega)
  · rfl

theorem stable {M : Model} (hv : Full M) {p r q j : Nat} (hr : r < 32) (hq : q < 32)
    (hbit : ∀ u < 5, u ≠ p → r.testBit u = q.testBit u)
    (hj : j < 6) (h : ∀ i ≤ j, reads M i p → M.w i r = M.w i q) :
    M.w j r = M.w j q := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hread : reads M j p
    · exact h j (by omega) hread
    have hprev : ∀ i < j, M.w i r = M.w i q := by
      intro i hi
      exact ih i hi (by omega) (fun k hk => h k (by omega))
    rw [hv.w_eq j hj r hr, hv.w_eq j hj q hq, sv_stable hbit (fun hh => hread (Or.inl hh)) hprev,
      sv_stable hbit (fun hh => hread (Or.inr hh)) hprev]

theorem pairBitAux : ∀ r : Fin 16, ∀ k : Fin 5, k.val ≠ 4 →
    r.val.testBit k.val = (r.val + 16).testBit k.val := by decide +kernel

theorem pairBit {r : Nat} (hr : r < 16) : ∀ k < 5, k ≠ 4 → r.testBit k = (r + 16).testBit k :=
  fun k hk => pairBitAux ⟨r, hr⟩ ⟨k, hk⟩

theorem pairBit4Aux : ∀ r : Fin 16, (r.val + 16).testBit 4 = true := by decide +kernel

theorem pairBit4 {r : Nat} (hr : r < 16) : (r + 16).testBit 4 = true := pairBit4Aux ⟨r, hr⟩

abbrev UniqueOR (M : Model) : Prop :=
  (∀ j < 6, reads M j 4 → M.op j = 1) ∧
  ∀ j < 6, ∀ i < 6, reads M j 4 → reads M i 4 → j = i

theorem changes {M : Model} (hv : Full M) (hU : UniqueOR M)
    {j r : Nat} (hj : j < 6) (hr : r < 16) (hd : g r ≠ g (r + 16)) (hout : M.so ≠ 4)
    (hread : reads M j 4) : M.w j r = false ∧ M.w j (r + 16) = true := by
  have hq : r + 16 < 32 := by omega
  have ht : M.w j (r + 16) = true := by
    rw [hv.w_eq j hj (r + 16) hq, hU.1 j hj hread]
    unfold gfun
    rcases hread with he | he
    · simp [he, Model.sv, pairBit4 hr]
    · simp [he, Model.sv, pairBit4 hr]
  refine ⟨?_, ht⟩
  cases he : M.w j r
  · rfl
  · exfalso
    apply hd
    rw [← hv.out_eq r (by omega), ← hv.out_eq (r + 16) hq]
    apply sv_stable (pairBit hr) hout
    intro i hi
    apply stable hv (by omega) hq (pairBit hr) (by omega : i < 6)
    intro k hk hreadk
    rw [hU.2 k (by omega) j hj hreadk hread, he, ht]

abbrev I (kd j k : Nat) := ix 5 6 kd j k
abbrev pp (kd j k : Nat) := P (I kd j k)
abbrev qq (kd j k : Nat) := Q (I kd j k)

private theorem WD {x : Nat} (h : x < 45) : x < LinkN.wd 5 6 := h

private theorem Vop {M : Model} {j k : Nat} (hj : j ≤ 6) (hk : k < 45) :
    val 5 6 M (I 0 j k + 1) = (M.op j == k) := v_op M hj (WD hk)
private theorem Vout {M : Model} {k : Nat} (hk : k < 45) :
    val 5 6 M (I 6 0 k + 1) = (M.so == k) := v_so M (WD hk)
private theorem Vs1 {M : Model} {j k : Nat} (hj : j ≤ 6) (hk : k < 45) :
    val 5 6 M (I 1 j k + 1) = (M.s1 j == k) := v_s1 M hj (WD hk)
private theorem Vs2 {M : Model} {j k : Nat} (hj : j ≤ 6) (hk : k < 45) :
    val 5 6 M (I 2 j k + 1) = (M.s2 j == k) := v_s2 M hj (WD hk)
private theorem Vw {M : Model} {j r : Nat} (hj : j ≤ 6) (hr : r < 45) :
    val 5 6 M (I 3 j r + 1) = M.w j r := v_w M hj (WD hr)

def sides : List Nat := [1,2]

def forcedOP : List (List Nat) := (List.range 6).flatMap fun j =>
  sides.map fun sd => [qq sd j 4, pp 0 j 1]

def forcedUnique : List (List Nat) := (List.range 6).flatMap fun j =>
  (List.range j).flatMap fun i => sides.flatMap fun sd => sides.map fun se =>
    [qq sd j 4, qq se i 4]

def essential : List (List Nat) := (List.range 5).map fun p =>
  pp 6 0 p :: (List.range 6).flatMap (fun j => sides.map fun sd => pp sd j p)

def lim (kd j : Nat) : Nat := if kd = 0 then 4 else if kd = 6 then 12 else 6 + j

def amo : List (List Nat) := [0,1,2,6].flatMap fun kd =>
  (List.range (if kd = 6 then 1 else 6)).flatMap fun j =>
    (List.range (lim kd j)).flatMap fun k =>
      (List.range k).map fun l => [qq kd j k, qq kd j l]

def diff (rs : List Nat) : List (List Nat) := (List.range 6).flatMap fun j =>
  sides.flatMap fun sd => rs.flatMap fun r =>
    if r < 16 ∧ r+16 ∈ rs ∧ g r ≠ g (r+16) then
      [[qq sd j 4, qq 3 j r], [qq sd j 4, pp 3 j (r+16)]] else []

def pref (rs : List Nat) : List (List Nat) := (List.range 6).flatMap fun j =>
  rs.flatMap fun r => if r < 16 ∧ r+16 ∈ rs then
    let more := (List.range (j+1)).flatMap fun k => sides.map fun sd => pp sd k 4
    [qq 3 j r :: pp 3 j (r+16) :: more, pp 3 j r :: qq 3 j (r+16) :: more] else []

def augF (rs : List Nat) : List (List Nat) :=
  enc2 5 6 g rs ++ forcedOP ++ forcedUnique ++ essential ++ amo ++ diff rs ++ pref rs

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

theorem forceOp_sat {M : Model} (hU : UniqueOR M) : ∀ c ∈ forcedOP, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [forcedOP, sides, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, sd, hsd, rfl⟩ := hc
  simp (disch := omega) only [cs_cons, cs_nil, qside hsd, litVal_P, Vop, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq, or_false]
  by_cases h : M.src sd j = 4
  · exact Or.inr (hU.1 j hj (src_ne_read hsd h))
  · exact Or.inl h

theorem forceUnique_sat {M : Model} (hU : UniqueOR M) : ∀ c ∈ forcedUnique, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [forcedUnique, sides, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, i, hi, sd, hsd, se, hse, rfl⟩ := hc
  simp (disch := omega) only [cs_cons, cs_nil, qside hsd, qside hse,
    Bool.not_eq_true', beq_eq_false_iff_ne, or_false]
  by_cases hs : M.src sd j = 4
  · right
    intro he
    have := hU.2 j hj i (by omega) (src_ne_read hsd hs) (src_ne_read hse he)
    omega
  · exact Or.inl hs

def selector (M : Model) (kd j : Nat) : Nat :=
  if kd = 0 then M.op j else if kd = 1 then M.s1 j else if kd = 2 then M.s2 j else M.so

theorem qselector {M : Model} {kd j k : Nat} (hj : j ≤ 6) (hk : k < 45)
    (hkd : kd = 0 ∨ kd = 1 ∨ kd = 2 ∨ kd = 6) :
    litVal (val 5 6 M) (qq kd j k) = !(selector M kd j == k) := by
  rw [litVal_Q, val_ix 5 6 M hj (by simpa [LinkN.wd] using hk)]
  rcases hkd with rfl | rfl | rfl | rfl <;> rfl

theorem amo_sat (M : Model) : ∀ c ∈ amo, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [amo, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨kd, hkd, j, hj, k, hk, l, hl, rfl⟩ := hc
  have hj' : j ≤ 6 := by split at hj <;> omega
  have hk' : k < 45 := by unfold lim at hk; split at hk <;> (try split at hk) <;> omega
  simp only [cs_cons, cs_nil, qselector hj' hk' hkd, qselector hj' (show l < 45 by omega) hkd,
    Bool.not_eq_true', beq_eq_false_iff_ne, or_false]
  omega

theorem fNoOut {M : Model} (hv : Full M) : M.so ≠ 4 := by
  intro he
  have h := hv.out_eq 16 (by decide)
  rw [he] at h
  change true = false at h
  contradiction

theorem essential_row : ∀ p : Fin 5, ∃ r q : Fin 32,
    g r.val ≠ g q.val ∧ ∀ u : Fin 5, u.val ≠ p.val → r.val.testBit u.val = q.val.testBit u.val := by
  decide +kernel

theorem ess_sat {M : Model} (hv : Full M) : ∀ c ∈ essential, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [essential, List.mem_map, List.mem_range] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  by_cases hout : M.so = p
  · apply cs_of_mem (List.mem_cons_self)
    simp (disch := omega) only [litVal_P, Vout, beq_iff_eq, hout]
  have ex : ∃ j < 6, reads M j p := by
    by_contra! hh
    obtain ⟨r, q, hd, hbase⟩ := essential_row ⟨p,hp⟩
    have hbit : ∀ u < 5, u ≠ p → r.val.testBit u = q.val.testBit u := fun u hu => hbase ⟨u,hu⟩
    apply hd
    rw [← hv.out_eq r.val r.isLt, ← hv.out_eq q.val q.isLt]
    apply sv_stable hbit hout
    intro j hj
    exact stable hv r.isLt q.isLt hbit hj (fun i hi hread => False.elim (hh i (by omega) hread))
  obtain ⟨j, hj, hr⟩ := ex
  rcases hr with ha | ha
  · refine cs_of_mem (l := pp 1 j p) (List.mem_cons_of_mem _ ?_) ?_
    · exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨1, by simp [sides], rfl⟩⟩
    · simp (disch := omega) only [litVal_P, Vs1, beq_iff_eq, ha]
  · refine cs_of_mem (l := pp 2 j p) (List.mem_cons_of_mem _ ?_) ?_
    · exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨2, by simp [sides], rfl⟩⟩
    · simp (disch := omega) only [litVal_P, Vs2, beq_iff_eq, ha]

theorem diff_sat {M : Model} (hv : Full M) (hU : UniqueOR M) (rs : List Nat) :
    ∀ c ∈ diff rs, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [diff, sides, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, sd, hsd, r, _, hc⟩ := hc
  split at hc
  next h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨hr, _, hd⟩ := h
    by_cases his : M.src sd j = 4
    · obtain ⟨hf, ht⟩ := changes hv hU hj hr hd (fNoOut hv) (src_ne_read hsd his)
      rcases hc with rfl | rfl <;>
        simp (disch := omega) only [cs_cons, cs_nil, litVal_Q, litVal_P, Vw, hf, ht,
          Bool.not_false, true_or, or_true]
    · rcases hc with rfl | rfl <;>
        simp (disch := omega) only [cs_cons, cs_nil, qside hsd, Bool.not_eq_true',
          beq_eq_false_iff_ne] <;> exact Or.inl his
  next => cases hc

theorem pref_sat {M : Model} (hv : Full M) (rs : List Nat) :
    ∀ c ∈ pref rs, ClauseSat (val 5 6 M) c := by
  intro c hc
  simp only [pref, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨j, hj, r, _, hc⟩ := hc
  split at hc
  next h =>
    obtain ⟨hr, _⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    by_cases ex : ∃ i ≤ j, reads M i 4
    · obtain ⟨i, hi, hread⟩ := ex
      rcases hread with ha | ha
      · rcases hc with rfl | rfl <;>
          refine cs_of_mem (l := pp 1 i 4) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)) ?_
        all_goals first
          | exact List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_map.2 ⟨1, by simp [sides], rfl⟩⟩
          | simp (disch := omega) only [litVal_P, Vs1, beq_iff_eq, ha]
      · rcases hc with rfl | rfl <;>
          refine cs_of_mem (l := pp 2 i 4) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)) ?_
        all_goals first
          | exact List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_map.2 ⟨2, by simp [sides], rfl⟩⟩
          | simp (disch := omega) only [litVal_P, Vs2, beq_iff_eq, ha]
    · have he := stable hv (by omega : r < 32) (by omega : r+16 < 32) (pairBit hr) hj
          (fun i hi hread => False.elim (ex ⟨i, hi, hread⟩))
      rcases hc with rfl | rfl <;>
        simp (disch := omega) only [cs_cons, litVal_P, litVal_Q, Vw, he] <;>
        cases M.w j (r+16) <;> simp
  next => cases hc

theorem aug_sat {M : Model} (hv : Full M) (hf : NF 5 6 M) (hl : LexNF 5 6 M) (hU : UniqueOR M)
    (rs : List Nat) (hrs : ∀ r ∈ rs, r < 32) : FormulaSat (augF rs) := by
  refine ⟨val 5 6 M, fun c hc => ?_⟩
  simp only [augF, List.mem_append] at hc
  rcases hc with (((((h | h) | h) | h) | h) | h) | h
  · have hvr : Valid 5 6 g (· ∈ rs) M :=
      ⟨hv.op_lt,hv.not_eq,hv.s1_le,hv.s2_le,hv.so_le,
        fun j hj r hr => hv.w_eq j hj r (hrs r hr), fun r hr => hv.out_eq r (hrs r hr)⟩
    exact enc2_sat hrs hvr hf hl _ h
  · exact forceOp_sat hU _ h
  · exact forceUnique_sat hU _ h
  · exact ess_sat hv _ h
  · exact amo_sat M _ h
  · exact diff_sat hv hU rs _ h
  · exact pref_sat hv rs _ h

end Augment

namespace Auto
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

end Auto

namespace Packed
open Auto
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 5 → Bool) : Bool := (3937060992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [1,3,6,7,10,11,12,13,14,17,19,20,22,23,26,27,28,29,30]

def F : List (List ℕ) := Augment.augF rows

def c_Kw_0 : List Nat := [
0x400000000000e4070037000000006c03501a00cc00000001900c406002f000000005c02d01600ac00000001500a4050027000000004c025012008c000000011008404001f000000003c01d00e006c00000000d0064030017000000002c01500a004c024011008003c01c00d006002c014009004001c00c005002000c004001,
0x400000002f80000bc05d02e016c000000000016800000002c816000005702b00000aa0540298148000000000014400000000000000a004f0270134000000000013009604a00000000000000248000000000000012008e046000000008a0000000000000000022010c084041000000008003f01f00f400000000000f007603a,
0x40000940498248122090000000011e08e046823011608a0000224110000043800010c0850000210000000000020c000082000020400008003f81f80fa07c00000000f600003d01e40f0077000000000007603a81d00e607200001c400007003781b80da06c00000000d606a03481a00ce066000019400006403181880c2060,
0x40000c306103041800bf05f02f40000bc05d82e817200005c02dc16c0b500000001680b305902c41600af05702b40000ac00002ac15400005480000000a8053800014c0a5052028c000000051028414009f0000000000000000027800009d000000000000004e026c13409904c0000000000000025c12c0000000254000000,
0x41ec00000000001ea00000003d00000f307903c41e00ef07703b40000ec00003ac1d40e9074039c1cc0e500000001c80e307100001c20e0000037c00000006f037400000006e036c1b40d900000001b000006b83581aa0d4069800000000000003481a2000068033c19c0cd00003301960ca064832018e0c60628310000000,
0x423411908c045c000000000045822a00008a044c00000000000000000000000448222110000000000000000000000000000000000000000000000000010f087043421800008580000000000000000214000000042421010700004180001050000410206102080840000000007f83f81fa0fc07d83e81f20f800000000000f7,
0x40000000a505242901470a3051428814300005080000000a08000000140000000027e00009f04f400013c09d84e827213809b84d826a13409984c80000000000000000000000000000013109804bc00000009704b425812b0950000252000094049c0000000930494248123091000024212008f847800011d000047000011b,
0x42fc17d0be05ec2f417900000002f01770bb00000001750ba05cc00017200005c40000000b805bc2dc0000b685b02d600000005a80001690b4059c2cc0000b285902c616200005842c015f0af05742b815b0ad05642b015700000002ac1550aa054c2a40000a8854029e14e000000029a00000000000000000a6052c000000,
0x4000000000068434019f0cf000000019d0ce066c00019a00006643301970cb000032a1940c986480000000000644000190000063c31c18d0c6062c00000000000000000000c5000031200000000000000000000620000187000061830a1840c180000000000000000000000000000000000000000000001820c0860000017f,
0x43b00000eb87583aa1d40e987480001d10e8073c39c1cd00007303960000e5000039200000007200001c70e307143881c30e107043801bf0df06f40000000de06ec3741b900006e000000000006dc36c1b500000003680000d986c83621b000000000000000d786b80001ad0d606ac3541a90d4069c34c0000d286903461a2,
0x441a20c000000000020b10508244102071030000000205000000000020410188084022000ff87f83fa0000fe07ec3f41f900007e00001f70fb07d43e81f30f907c43e01ef0f707b40001ec00007ac3d41e90f4079c3cc0000f287900001e300000000001e20f087803be00000000003bc1dd00000000001dc000076c3b41d9,
0x400023311908c446022f11708b4000000000000000000000000000000000000000000000000000000000000008b000022b11508a4000228113800044c0000000000000225000000000000000000000000000000000000224111888844222010f887843a21c10d8868432218000000042e21610a8850426212108884041e20e,
0x44ae2560000954000254000094c000000000094800000000000004a2250000093c00024e00009340000000000000498000000000049624a0000924000248000091c00000000000000002460000914000244000090c484000000000048224011f88f800023d00008f047623a11c88e046e000000000046c2350000000000234,
0x400027100009c000026f0000000000000000000000000013709b400026c00009ac00026a0000000000000000000000026900000004d000013380004cc000132800000026400000000000001318988000261000098000025f00000004bc000000000000025d00000004b800012d80004b400012c80004b00000000000000000,
0x452028f1470a340000000000000000000000000051828b0000a280002890000a2000028700000000000000000a180000001428000508000141800050400000000000000000000a0400000014000004fe00013f00004fa00000000004f827b00009e800000013c80004f027713b00004ea000000000000027400000004e6272,
0x454000014f800000000000000000000000000a7800029d0000a7000029b00000000000000000000000000000000053400000000000000000000000000000000000000000014c8a600002970000a58000295000000000000000000000000000000000000000000000000000014a000000000000000000000001498a48000291,
0x40000001628b105862c200000005822c015f800000000015f0af457800000000005762ba15c800000000015c0adc0002b6000000056a2b41598ac80000001588ac055e2ae000000055a00015600000000001558aa85522a80000a9c000000153000054a000152000000000000000000000000000a8c0000001510000542000,
0x40000000000ba85d200000000005d02e70000b985ca0001720b8c5c400000000005c22e016f800000000016f0b745b800000000005b62da16c800000000016c0b5c00000000000005ac2d516a000000000016980000000000000b485a22d01678b380000001668b3059600000000005942c9164000000000016380000002c6,
0x400031618a8000000314000000000031318900000000001888000000310187800061c0001868c3000030b1850c246103071830c140003041818000604301000000000030017f80005fc2fd00000000002fc17d8be85f22f817b8bd80002f517a00005e600000000000002f21788bc05de2ee00000000002ed00000005d82eb,
0x46700000000cdc66c335000000066833319900000003311980cbc65c0001968cb065632a00000006520000000ca00000000000c9c0000001930c940000000000c900000001918c8800000000000006420000000c800000000000c7c00000018f000063a000000000063800018d80000000000000c6863200018c000062e000,
0x40003631b10d846c00000000d7c0000000000d786ba35c1ad80006b43591ac0d5c0003561aa8d500000001a98d480000000000d446a034f000000069c000000000000034d1a6000069634a0000d240000000000d2068e346000000068a00000000000003441a18d0868234019f8cf867a0000000cf067633a0000000000339,
0x400037d00000006f837b0000de800037900000000000001bc00000000000000000000000000000000000000000000003770000dd80000001ba80006e80000000dcc6e4000000000000000000000000003711b80dbc0000001b70db46d836b0000da800036900000000003680000d9c0003660000d9400000000000006c8000,
0x47420001d00e7c0000000000e7873a39c0000e6c0000001cd00000000000000e647303971cb000072a0001ca0e4c0000000000e480000000000e440000000000e400000000000e3c71c38d0000e3000000000000000000000000e2c7143891c40e1c70c0001c28e107063820000e0470037f0000000000000000000000037e,
0x40003c71e30f1400000000000000003c4000000000000000000007863c2000000000000000000000003c11e00efc77c0001de80007783bb1dd00000003b91dc0edc76c3b50000ed07663b21d88ec00003af1d70eb40003ac00000007563aa0000ea40003a800000000003a7000000074c3a500000000003a41d18000744000,
0x40000001ef8f780003dd0000f700000001ed80000000001ed00000000000000f640000000000000000000000000000000000000000003d81eb80007ac00000000000000000000f540003d400000000000001e980007a400000000000000001e880007a000000000000000000000f3c0003ce0000f340003cc1e58f287923c8,
0x400000000010280004090001020000407000000080c0002028000000404201800080400020090007fe3fe1fe80000000000000ff00003fb0000fe80003f900000000003f800000000003f71fb0fd47e83f31f90fc47e00001f78fb87da3ec0000fac7d43e90000fa00003e71f300000003e51f200000003e31f10f840003e0,
0x48640002188000000000000000000000000010c085e42e216800085842b21500008524282139098000425212000084600021100008420000000000000420000107c83c41d20e106c00041a0000000832418000105c0004160000000000415000105000000020990480000000001044820000207903881a000206000000040b,
0x488e0000000000000000000000000000000000000000000000000000000000111888a444000110c00000000011088820000000000000000000000000000000000000000000000000000000000110087e43e21e90f087643a21c800000043821b800000043600010d4000434000000000000000000000000000000000866000,
0x40000000000000000000000000000045400000000000000000000000000000000000000000000000004530000000000000000000000000000000000000000000000000452228800000000000000000000000000000000000000114089e000227000089a0002260000000000000000000044b00011280004490001120000000,
0x40000000000000000000000116400000000000000000000000000000000000000000000000000008b0000000000000000000000000000000000000000000000115c00000000000000000000000000000000000000000000000000008ac00000000000000000000000000000000000000000000011540000000000000000000,
0x4000000000000000045f000000000000000000000000000001178000000000000000000022e800000000000000000000000000000000000000000000000022e000000000000000000000000000000000000000000000000022d800000000000000000000000000000000000000000000045a00000000000000000000000000,
0x400000000011900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118c00000000000000000000000000000000000000000000000000008c400000000000000000000000000000000000000000000011848c000000000000000000000000000000,
0x4922490247800091c000000123491848b24512249104872430000000485242120c00048224092008fe47e23e91f08f647a23c91e000000000011dc8ec47523a11cc8e447123811bc8dc00023691b00000002358000000000000000000000000011a88d24682339198000000232800000000000000000000000000000000000,
0x4000000000000000000000013309964ca264932098e4c626293109864c200013049804bf25f12f40004bc25d92e897200025c000096e4b625a92d09664b225892c095e4ae00012b49584ab25512a40004a8253929894a4a42519288942000250127c93c49d24e126c93400024c926092e49600012549280000000000926492,
0x4a0250027f93f89fa4fc00013ec00000027d13e49f04f727b13d49e84f300013c89e24f027780009dc4ed27613ac9d44e9274139c9cc4e500000000004e4000000000000027193889c2000270137c9bc4dd26e00009b64da26c93609ae4d6000000000000000000000004d526a134c00000026913449a04cf267000099a000,
0x4a7253829b8000a6c00029a94d0a6600000014c8a625300000000a5e52e29694b0a5652a0000000a525282938000a4c00029294900005232911484a4051f28f0000a3a0000001470a3651a28c94600005170001458a2a5142898000a245112880000a1e50e2869430a1650a00014240005082839418a0a000282140ca04000,
0x4aca564000158cac45612b0157cabc55d2ae156cab45592ac155caac5552aa0000000000000154caa45510001540a9e0000001538a9a54c000152c00054a0000000a925482a3800000000000000000000002a30000a8a544000150c0000002a11504a8000000000000000000000000a7e00029f14f400000000014f0a7653a,
0x400059d2ce166c0000002cd16640000002cc165cb2c5952ca164c0000002c916440005902c79638b1a58c0000000b1658a2c49620b0e0002c30000b0a5842c196080005812c015fc00057e2be8000af857b2bd15e4af00002bb95d8aea5740000000ae657200015c40005702b795b8ada56c2b58000ad45692b4159c000566,
0x4b865c22e09700b7e0002df16f4b785bb00016e80005b90000000b705b72db000000000000000000005b52da16cc000000000000000000000000000000000000000b6400000016c4b605af000000000000000016b80000002d680000005ac2d58000b545a92d4169c0005a600016940000002d2168cb445a12d0167cb3c000,
0x4bf65fa00017e4bf05f72fb17d4be80002f980000005f22f897c0bde5ee00017b40000002f617acbd400000017a4bd00002f39798bca5e42f197880005e10001780bbe5de2ee8000bb85db2ed0000bb25d82eb9758baa5d400000000000002e99748ba20002e8173cb9c0000001734b985cb2e50000b925c82e39718b8a5c4,
0x4c52628313989800062500018900000003119888c42000310187c000000000187800000030e987000061b0000000c3461930c0000c2e00000000000000000000000c2c00030a9850c260003091844c200003078000c1c0003069830c1660a0001824c10000000181c0006063028000c086033010000c026002ff97f8bfa5fc,
0x4cbc65d32e0000cb60000001968cb2658000195ccac0000001954ca86533291944ca0000327800000064e326993000064b3250000000649324191cc8c6453220000c860000001908c8264000018fc00063e0000000c7a63c31d98e8c7200031c18dcc6c63531a18ccc64631318000000062f00018b8c5a62c31598a8000000,
0x40000000000000000000000000000000034400000006873431a14d08000341800000000000000000000000001a08d0200034019fccfc67d33e19ec00067a0000000cf267833b8000cec6750000000ce80003398000ce4671338000000066f33719b4cd866b33519a4000000334199cccc665332198c0006620001984cc065f,
0x4d5e0000000000d5c6ad0001ab00000003559aa8d520000001aa000000035380000000003531a940006a40000000d466a23508000000000350000000069f34f1a740000000001a70d3600034d1a64d300000001a5c00000034b0000d2a6943499a48d220000001a4000068f0001a38d1a000346000000068b3451a24000000,
0x4d9e000000000000000000000000000003671b340006cc0000000d966ca364800000000036400000006c73631b1400000036200000006c300000000006c23609b0000000035f800000000035f1af4d780000001aec0000000001ae8d7200035c00000006b735b1ad40000000001ad00000003599ac8d620000001ac0000000,
0x40000000001bb8dda00000000000000003761bacdd400000000000000003748000dd000000000000000003738000dcc6e53721b8cdc46e13701b7cdbc0000001b740000000001b70db66da0000000db20000000000db06d7000000000000036b1b54da8000000000000000000000000000000001b4c0006d20000000da26d0,
0x400000037b800000000000000000000000001bd800000000000000000000000000dea000000000000000000000000006f4000000000000000000000000000001bcc00000000000000000000001bc800000000000000000000000000de2000000000000000000000000006f0000000000000000000000006ef0000000000000,
0x4e3671a38c9c60e2e71638a9c50e267123889c40e1e70e3869c30e1670a3849c20e0e7063829c10e067023809c00dfe6fe0001bf400000000000000000000001bf0000000000000000000037d800000000000000000000000000000df400000000000000000001be4000000000000000000000000000006f80000000000000,
0x4eb875b3ad1d64eb07573ab1d54ea87533a91d44ea074f3a70000000000000000000074d3a61d2ce947493a41d1ce8c7453a21d0ce847413a01cfce7c00039e9cf0e7673a39c9ce0e6e73639a800000000039a1ccce647313981cbce5c72d3961cace540003949ca0e4e7263929c90e467223909c80e3e71e0000000e3a71c,
0x4f3679a3cc9e60f2e7963ca9e50f267923c89e40f1e78e3c69e30f1678a3c49e20f0e7863c29e10f067823c09e00efe0000000000000000000000000077e3be9df0ef677a3bc9de0eee7763ba9dd0ee67723b89dc0ede76e3b69db0ed676a3b49da0ece7663b29d90ec600000000000000000000000ec47613b01d7cebc75d,
0x400000000000000007d00000000000000000000000000000000000007cf3e71f34f987cb3e51f24f907c73e31f14f887c33e11f04f807bf3df1ef4f787bb3dd1ee4f707b73db1ed4f687b33d91ec4f607af3d71eb4f587ab3d51ea4f507a73d31e94f487a3000000000000000000000000000001e88f427a03cf9e78f3a79c,
0x4fd00003f38000fcc7e53f21f8c0000000001f88fc27e03ef9f78fba7dc3ed8000000000000000000000000000000000003ed1f64fb07d73eb1f54fa87d33e91f44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000040a204d0240000002045020000000203c0000004070000000000000203501880b40520250108074032015008000000200d0048014000000ffe7fe3fe9ff00007fb3fd1fe4ff00003fb9fd8fea7f40000000fe67f20001fc4fe07ef3f70000fda7ec0001facfd47e9,
0x4000000000000000000000000000000000000000000000000000000081d40e206c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206903200000000000000000000000000000000000000000040c000102e000000000102c0000000000000000000000102a000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000041520a40000000000000000000000000000000000020a104e82600000000000000000000000000000000104a00000000010480000000000000000000208c00000000000000000000000000000000000208904200041000000000000000000000000000000000081f000000103c000,
0x40000000000000000000000000000000000020c506082f417000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000416a0b1056000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083641aa0d1066832000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000041f00000000000000000000000000000107a83c41d800107483941c20dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000001090847000211908a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000422210c00000000000000000000000000000000000210800084142020fc00000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000852428a14109e00000000000000000000000000000000213909a0004260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084b42521240000000000000000000,
0x50c085f42f21750b885b0000000000000000000000000000021690b28580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ba1590aa854429800000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000432000000000000000000000000000000000000000218d0c400043080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010cc865000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000869434219c000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000043921c50e086f4370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086d43621ad0d40000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f487943c21dd0ec8750000000000000000000000000000000010e800043980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000882440a2010fe87e43ea1f00000000000000000000000000000000000000010f6000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x511e88e446a23111688a444a22110e886442a2111060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x517200045c000116e8b6000000116a8b4459a2c8000000458a2c115e8ae456a2b0000000000000000000000000000000000000000000000000000000000000000000008ab45522a51508a745322940008a4451a289142000450227c00000044f227400089c44da26913289844ba25800089544a224d1240004488001120000,
0x51f08f747b23d51e88f347923c51e08ef47723b51d88eb47523a51d08e747323951c8000471a3891c28e046f80011bc8dd46e236d1b48d946c235d1ac8d546a234d1a48d1468233d19c8cd4660000000000465a3291928c8463a31918a000462230c00000046100011828c0000000117e00045f22f400000045e00011768ba,
0x527600049d24e527093749b24d526893349924c526092f49724b525892b49524a52509274932495248923491248524091f48f247523891b48d246400000048c000000091748b2454000914489a448000911488243d21c90d486242d214909484241d20c905482240d20490148023fd1fc8fd47e00000008fb00000011f48f9,
0x52a89534a900000000004a8a54129e94e4a6a5312960000000000000000000000000000000025292920000002520000000000000128e9464a28000000000000000128894300025092829400000000000000000000000000000000000000000000000000000000000000093f0000000000000000000000000000024f927a93c,
0x53109874c326153089834c100013029804bfa5f80000004be8000000000000000000097c4bda5e92f2978000000000097700000012ec9754ba25cd2e49714b825bc00096e4b6a5b0000000000000000096b4b525a52d09674b300012ca9644b1a5892c20004b0257d2bc95d00000000000004ae256d2b49594ac255d2ac955,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026893429a04cfa67933a99c4cda6693329984cba65932a9944c9a6493220000000000000000000000000000000000000009904c7800131c98d00000000000000000001318000000262d314989,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ab4d526a53509a74d326953489a3000000000000000000000000000000000000000,
0x53a00004e7800139c0004e680013980004e580013940004e480000009c84e3800138c9c54e200013860004e127053809bf4df000137a9bc4dd80013740004dc80013709b74db26d53689b34d926c53609af4d726b5358000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x5406000501000140200050027fc0009fe4fea7f13f69fa00000013f200000000013f00004fba7d93ea9f400027cc0009f24f8a7c13de9ee4f680013d89eb4f527a53d09e74f327953c89e34f127853c09df4ef27753b89db00027693b29d84eba7593aa9d44e9a7493a2000000000000000000000000000000000000000000,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140ca050000001408000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def bankw_0 : List Nat := [
0x4aa85522a81538a9854a2a400380004f827b13d09e44f027700340003961ca0e4872038e1c60e28710386005000067433819b0cd06643301970cb001200016f0b705b42d816b0b505a40080000a0850027e13e09e84f0007000045822811208800100000bc05d02e016c00300001880c005e02e00080000080030010004001,
0x40009e913f80880009e813e80840009e813d80800009e813c807c0009e613e80740009e613d80700009e713c806c0009e113f80680009e113e80640009e013d80600009e013c805c0009dd13e80540009dd13d80500009dc13c804c00060c3051820c0c6043011800bfc5fc0080000b605ae2d616a8b505a62d2168801e000,
0x44f603800027f04f203700027d84fa03500027d84f603400027dc4f203300027d04fe03200027d04fa03100027d44f603000027d04f202f00027c84fe02e00027c84fa02d00027cc4f602c00027cc4f202b00027c04fe02a00027c44fa02900027c04f602800027c04f202700027bc4fa02500027b84f602400027bc4f2023,
0x4000a1213e8130000a1313d812c000a1313c8128000a1013d8124000a0f13e8120000a0e13d811c000a0f13c8118000a0713f8110000a0613e810c000a0613d8108000a0713c8104000a0313f8100000a0213e80fc000a0313d80f8000a0313c80f4000a0113e80f0000a0013d80ec000a0013c80e80009fd13e80e40009fd,
0x4ee0a4116e817c000a4116c8178000a4016b8174000a4016a8170000a41169816c000a3b16d8168000a3a16a8164000a3a169816000076751b0b740ae0003b328dc5ba05600028dc5b205500028dc5ae05400028dc5aa05300028d85a605200028584fa05100028504fe05000028504fa04f00028544f604e00028504f204d,
0x45a60720001ded4942dd03880014962db03800014942d903780014962d703700014942d503680014942d30360000ef0a4916e81ac000a4916d81a8000a4816c81a4000a4916b81a0000a4816a819c000a4916981980007735210b740ca0005218b6c0c80005218b640c60005210b5c0c40005210b540c20005210b4c0c0000,
0x410e00052d0b5410c00052d0b4c10a0003c3a9585ba084000295c5ae08300029585a60820001e054a02dd04080014a22db04000014a02d903f80014a02d703f00014a02d503e80014a22d303e0000efca4f16e81ec000a4e16c81e8000a4e16b81e4000a4f16a81e0000a4e16981dc000a4c16b81d0000a4d16a81cc000a4d,
0x41380005340b6c1360005340b641340005348b5c1320005340b541300005310b6c12e0005310b4c12a0005300b6c1280005308b641260005300b5c1240005300b541220005308b4c1200003c629745ba08f00029705b608e00029745b208d00029705ae08c00029745aa08b00029745a608a0001e2d4b42dd04480014b62d9,
0x5522337059000152233505880015223330580001522331057800152232f057000152032d0568000f42a7016e82b0000a7016d82ac000a7016a82a400079f5370b741500005370b6414c0005370b5c14a0005370b4c1460003ce29b45ba0a200029b05b60a100029b05b20a000029b05ae09f00029a85b609e0001e614d22dd,
0x46620c60002a7065e0c50002a7065a0c40001dc553433706180015363350608001536333060000153433105f800153432f05f000153632d05e8000f88a9519c82ec00076b54a0cdc1740003b52a5466e0b90002a546660b80002a546620b70002a5065e0b60002a5065a0b50001f0152233905a0000ecea9019b82cc000766,
0x465e0da0002a9c65a0d90001f5154a33906c0000ef4aa519b835c000aa519a8358000aa41998354000aa51988350000aa4197834c0007795510cdc1a40005510ccc1a00005518cc419e0005510cbc19c0005518cb419a0003e62a746720cb0001dcd5383370650000ee4a9d19b8324000a9d19a8320000a9d199831c000a9c,
0x41d80003c0aaa866e0eb0001e01556337075000155633507480015543330740001554331073800155432f073000155632d0728000fb0aa919c839000077f5540cdc1c60003bf2aa466e0e20002aa06660e10002aa06620e00002aa065a0df0001f5954e33906f0000efaaa619b8374000aa61998370000aa6198836c000aa7,
0x400078c55b8cdc1fa00055b0cd41f800055b8ccc1f600055b0cc41f400055b8cbc1f200055b8cb41f00003c5aad066e0f70001e2956a33707b000156832f07a8000fc2ab019c83d00007875580cdc1e60003c32ac466e0f20002ac066a0f10002ac46660f00002ac46620ef0002ac465e0ee0002ac065a0ed0001f6d554339,
0x4000ac619884400007995610cdc21e0003cc2b0c66e10e0002b0866a10d0002b0866610c0002b0865e10b0001e4957a3370850001578331084800157832f084000157832d0838000fd6aba19c841800079155d0cdc20a00055d0cd420800055d8ccc20600055d0cc420400055d0cbc20200055d8cb42000003f32adc6720ff,
0x42460003b32bac7221220002bac71a1210002bac7161200002bac71211f0002ba870e11e0001fed59433908e8000f42aca19b8470000aca19a846c000aca1998468000aca1988464000aca1978460000acb196845c00079f5640cdc22c0003cf2b2466e1150002b206661140002b206621130002b1866a1120002b18666111,
0x55ee38f09b00015ee38d09a80015ec38b09a00015ec38909980015ec38709900015e838b09880015e838909800015ea387097800103caef1ca84b80007c55770e4c25a0003e22bbc72612c0001dad5dc3910958000ed4aef1c884a8000aee1c484a0000aee1c3849c0007c15750e4c24a0003e02bac7261240001d9d5d4391,
0x4ef6afe1c8851c00077a57f8e4428c00057f8e3c28a00057f0e3428800057f8e2c28600057f0e1c2840004162bf472a1410001de55f83910a000015f838d09f80015f838909f00015fa38709e800104eaf61ca84f000082657b8e542760003e6abd872613a0001f315ee39309c8000ee6af61c884e000077257b8e4426e000,
0x4000b041c48560000b051c3855c0008325818e542ac0003ecac087261550001f616063930aa0000efeb021c8854c00077e5818e442a40005810e342a20005810e2c2a00005818e2429e0005810e1c29c0004182c0472a14d0002c0071a14c0002c0071614b00020b95fe3950a50000faaafe1c985240007d457f8e4c290000,
0x40007e15850e4c2d20003f02c2c7261680001e1d6143910b38000f0cb0b1c88598000b0b1c68594000b0b1c58590000b0b1c4858c000b0a1c385880008355820e542c200041a2c1472a1600001f6d6083930af8000fb4b051c985780007815820e442ba0003c02c1472215c0002c1471e15b0002c1071a15a0002c10716159,
0x400079158a0e442fe0003c82c5472217e0002c5071e17d0002c5471a17c0002c5071617b0002c5071217a0002c5470e17900021016223950bc0000fceb101c985dc0007e65888e4c2ec0005880e2c2e60005888e1c2e400041fac3872a1710001f9161e3930b80000f16b0e1c885bc00078a5878e442dc00041dac2872a16a,
0x56463910cb000164438b0ca00016443870c90000feeb201c9864400079d5900e443200005900e3431c0005900e2c31a0005908e243180005908e1c3160003f9ac707261880001e656383910c3800163838f0c3000163838d0c2800163a38b0c200016383890c1800108ab141ca860800084458a8e543020003f5ac50726180,
0x56883eb0d38000eccb451f58698000b451f38694000b451f28690000b451f1868c000b441f086880007fb5920e4c3420003fd2c947261a00001e856483910cf8000f40b251c88678000b241c58674000b241c48670000b251c3866c0008535910e543340003fcac887261990001fe16463930cc0000f3eb221c8865c00079e,
0x43700005a70f9436e0005a70f8c36c0005a78f8436a00043c2d247e21b400020796923ef0d98000f8ab481f686c80007c45a48fb43620003b5ad207d61b00002d207c61af0002d207c21ae00021d56883f10d680010e8b451f886b000081b5a20fbc35600040d2d147de1aa0001f056883ed0d48000f80b451f686a0000767,
0x56ac3e30e48001102b501f887200008275a80fbc38e0004132d447de1c60001f356a03ed0e28000f98b511f687100007735a80fac3860003b92d447d61c20002d447ce1c00002d407ca1bf0002d407c61be0002d407c21bd00021f969e3f10de000104ab4e1f786ec0008245a78fbc3740003e5ad387da1b90001dc569c3eb,
0x47e21dc00020bd6b03ef0ed800105cb591f787680007d55ac0fb43b20003ea2d647da1d80001de96b23eb0eb80016b23e90eb00016b03e70ea80016b23e50ea00016b03e10e9000110eb561f887440008865ab8fc43a00004162d5c7de1ce0001f4d6ac3ed0e68000ef2b561f587300007785ab8fac3960005ab0f9c394000,
0x43dc0005af8f843da000446ad707e21ec00020cd6b83ef0f58001064b5d1f787a80007d95ae0fb43d20003ec2d747da1e80001dfd6b83eb0f38000efcb5d1f58798000b5c1f38794000b5c1f28790000b5c1f0878c0008305ad8fbc3c20003ebad687da1e00001f596b63ed0ef80016b43e70ef00016b43e50ee8001112b58,
0x47da1ff0001e1d6c83eb0ff0000f0cb651f587f4000b651f387f0000b651f287ec000b651f187e8000b641f087e400088f5af0fc43f000041aad787de1f700020d16be3ef0fb0000fb6b5e1f687d40007da5af8fb43e80003c0ad787d61f30001e016be3eb0f900016be3e90f880016bc3e70f800016bc3e50f780016bc3e3,
0x4000b6b1f3883c000b6a1f28838000b6b1f18834000b6b1f0883000083f5b40fbc41600041f2da47de20a0001f956d03ed1048000fc8b691f6882000078b5b40fac40e0003c52da47d62060002da47ca20500022556c83f11020001128b651f8880c00083b5b20fbc40400041d2d947de2010001f856c83ed1000000fc0b65,
0x56de3ef1108000fd6b6e1f688800007ea5b78fb443e0003c8adb87d621e0001e416de3eb10e80016dc3e910e00016de3e710d80016dc3e510d00016dc3e310c80016de3e110c0001134b6b1f8885c0008415b50fbc42c0004202dac7de2150001f9d6d43ed10a0000fccb6b1f6884c00078d5b50fac4240003c62dac7d6211,
0x47da2320001e756f43eb1188000f38b7b1f588c0000b7a1f488bc000b7a1f388b8000b7a1f288b400084d5bb0fbc4580003f9add87da22b0001fc96ee3ed1150000f32b761f588a4000b761f488a0000b761f3889c000b761f188980008475b80fbc44a00044fadb87e222400022796de3f1111800108ab6e1f78888000844,
0x44860003fd2dfc7da2420002df87ce2410002df87ca2400002df87c623f0002dfc7c223e00022b56f83f111e80010a6b7c1f788f00008525be8fbc4760003fcadf07da23a0001fe16fa3ed11c8000f3eb7c1f588e000079e5be8fac46e0005be8f8c46c0005be0f8446a000428ade87de2340001fdd6f43ed1198000fecb7b,
0x40008255d411244aa0003e5aea088e2540001dc575044512980011a4ba322689440008795d1112c4a000040fae8889224f0001f157444471270000ed6ba222289340008755cf112c49400040dae788922490001f0573c4471240000eceb9e222891c000b9e21d89180008af5bf0fc448a00042aadf87de2440001fed6fc3ed,
0x576844513500011c6bb222689a40008885d9912c4d00004172ecc8922670001f5176644713300011c0bb1226898c0008875d8112c4c4000416aec08922610001f4d7604471300000ef2bb0222897c0008db5d511344ba0004402eac89625c000209975644912d8000f98bab22389680007725d591144b200043faea0896256,
0x489a27a000223977244b13c8001068bb922489e00007db5dc111c4ee0003ed2ee488e2760001e0177244513a800177243b13a00011ccbb722689cc00088d5db112c4e4000419aed88922710001f6576c4471380000efebb622289bc0008e45da91344dc000445aed089626d00020c57684491360000faebb422389ac00077d,
0x40007915e4111451a00047a2f1489a28c000226d78844b1458001082bc42248a280007e75e2111c5120003c6af1088a28800023cd78444d1430001130bc32258a1400083e5e191245080003f22f0c88e2830001e297864451410001128bbf2258a0000083a5df91244fe0003f02efc88e27e0001e1977e44513e80011d2bb8,
0x57a844914e8000feebd42238a7000079d5ea11145360004542f4c89629a00024017a244d14c800114ebd02258a6000084d5e8112452e0003f9af4088e2960001e657a044514a8000f24bcb2228a500008f85e4913452600044faf2089629200021157904491488001088bc92248a400007eb5e4111c51e0003f52f2488e28e,
0x49e62b000031709e22af00031749de2ae000315c9ea2ad000314c9ea2ab000314c9e62aa000314c9e22a900024257b044d153800115cbd92258a980008545ec912454a0003fd2f6488e2a4000241d7ac44d1518001158bd72258a880008525eb91245420003fc2f5c88e2a00001e797ae44514f8001156bd42258a78000851,
0x4000c6c2788b0c000c6d2778b08000c6a27a8b04000c6a2798b00000c6b2788afc000c6827a8af8000c682798af4000c692788af0000c6627a8aec000c672798ae8000c662788ae4000c6427a8ae0000c652798adc000c652778ad8000c5f27a8ad4000c5e2798ad0000c5e2788acc000c5e2778ac8000c5d27a8ac4000c5c,
0x49e22d900032189ea2d8000321c9e62d700032109ea2d600032149e62d500032109e22d400031fc9ea2d300031f09ee2d200031f49ea2d100031f09e62d000031f09e22cf00031f49de2ce00031e49ea2cd00031e09e62cc00031dc9ea2ca00031dc9e62c900031cc9ea2c700031c89de2c600031b09ea2c500031b09e62c4,
0x4000cb72a78bb0000cb62a68bac00076b658154c5d40003b532c4aa62e900032c0a962e800032c0a922e70001d9d9585531730000ecccad2a98b94000cad2a78b90000cad2a68b8c000cad2a58b88000c8c27a8b84000c8c2798b80000c8c2788b7c000c8a27a8b78000c8b2788b70000c8827a8b6c000c882798b68000c89,
0x598454f17f000198454d17e8000ef6cc02a98bf000077a660954c5f600066095445f4000660153c5f200066095345f0000660152c5ee00066015245ec0003bcb2f8aa62f50001de197e55317a000197c54f1798000ee6cb82a98bc800077265c954c5e200065c95445e000065c953c5de00065c15345dc0003b8b2d8aa62ed,
0x4aa63100001e1999a553187800199a54f187000199a54b18680019985491860000f02cc62a98c2c000780663954c6140006639544612000663153c610000663153460e000663152c60c000663952460a0003bfb310aa63040001df998a553181800198854f181000198854d1808000efacc22a98c0000077c661954c5fe000,
0x59c454d19100019c254d1900000f32cde2a98c7c000cde2a78c78000cde2a58c7400079266c954c63800066c953c6360003c8b358aa631a0001e419ae55318c80019ae54f18c00019ac54b18b8000f1acd22a98c5800078c669954c62a00066915346280003c5b340aa63130001e299a255318900019a054b1888000f0eccc,
0x4b52334000342cb4e3330003428b4a3320001f05a0c5af1988000f80d072d78cc000076768316b465e0003b3341cb5a32e000341cb5232d000341cb4e32c000341cb4a32b0003418b4632a0001e819ce55319480019cc54d1940000f3ece42a98c9c000ce42a78c98000ce42a68c9400079d671154c648000671153c646000,
0x4b523450001f35a245af1a20000f98d132d78d0c00077368916b46840003b9344cb5a341000344cb56340000344cb5233f0003448b4e33e0003448b4a33d0001f2da205af19e0000f94d112d78cec00077168816b4674000688169c67200068816946700003e2b428b5e3370001f11a165af19b0000ed6d0a2d68cd4000d0b,
0x46ae0003ecb478b5e3560001f61a3e5af1aa8000efed1e2d68d50000d1e2d48d4c000d1e2d38d480007d768e16bc6a20003beb470b5a34f0003470b5234e0001f55a345af1a68000fa8d1b2d78d3000077a68d96b469600068d96ac69400068d969c6920003e9b460b5e3480001f49a325af1a38000ef2d182d68d18000d18,
0x46d0000696968c6ce0003f2b4a8b5e3660001e2da545ad1b28001a545a51b20000fc2d262d78d8c0007e069396bc6c40003c3b498b5a3610001e19a4e5ad1b00001a4e5a71af8000fb6d202d78d780007da69096bc6ba0003c0b480b5a35c0001e01a425ad1ad8001a405a91ad0001a405a71ac8001a405a51ac0001a425a3,
0x4b5e37900034f0b523780001fcda705af1bb8000f32d382d68dd8000d382d48dd4000d382d28dd00007ed69916bc6e60003f634ccb5e3720001fada605af1b88000fd4d312d78dc000079169816b46de00069896a46dc000698169c6da00069816946d8000698968c6d60003f3b4b0b5e36a0001e35a585ad1b48001a585a7,
0x471800040db580c1638b0002069ac260b1c50000f82d603048e240007c06b098247100003b3b580c0e3870001d99ac26071c30001ac26031c28001ac26011c20001ac25ff1c18001ac05fd1c10000ff6d402d78e040007a16a016b46fe0003fcb4f8b5e37e0001e7da7c5ad1be8001a7c5a71bd8001a7c5a31bd0000feed3c,
0x5ae46091ce0000ef2d723038e6c000d723018e680008276b6182c73200041335b4c163980001f35ad86091cb8000f98d6d3048e580007726b6981c72a0006b6980c7280006b61804726000412b5a8c163920001dc5ad46071c88001ad46011c8000103ed643058e3c00081e6b2982c71c0003e2b590c1238d0001dadac8607,
0x5af06091d68000efed783038eb0000d783018eac000d783008ea8000d782fe8ea40008316bb182c7500003beb5d8c0e3a700035d8c063a600035d8c023a500020bdae860b1d2000105cd753058e8c0007d46ba98247440003bd35d4c0e3a100035d0c063a000035d4c0239f00020b5ae460b1cf0001058d733058e740007d3,
0x5b006091df8000fc0d813048ef80007866c0981c77a0006c0980c7780006c098047760006c097fc77400041ab5e8c163b900020d1af660b1dc0000fb6d7a3048edc0007da6bd982476c0003c0b5e8c0e3b500035e8c063b300035e8c023b200035e8bfe3b100035ecbfa3b000020cdaf060b1d78001064d793058eb80007d9,
0x5b246031e98001b245ff1e9000108ad8a3058f3c0007eb6c5182479c0003c8b628c0e3cd0003628c0a3cc000362cc063cb0003628c023ca0003628bfe3c9000362cbfa3c80002105b0c60b1e38001080d873058f180007e76c3182478a0006c318047880003f23614c123c300020edb0060b1e08001074d813058f000007e1,
0x47d00003b3b6e8cc23e70001d99b766611f30001b7665b1f28001b766591f200010aad9a3058f8c0008546cd982c7c40003fdb668c123e10001e85b346071f00001b346031ef8001b346011ef00010a6d983058f700007f86cc98247b6000428b658c163d90001fd5b286091ec000109ad923058f540007f36c918247a8000,
0x5b8865b1fc00010f2dbe3338fdc0008786df999c7ec00040fb6f8cca3f50002079b7e6651fa0000f8adbe3318fcc0007c46df998c7e40003b5b6f8cc23f10001da9b7e6611f80001b7e65d1f78001b7e65b1f70001b7c6591f68001b7c6571f600010eadba3338fac0008746dd999c7d400040db6e8cca3e90001f05b74663,
0x48120003e9b730cc64080001de5b986612038001b9865d2030001b986592028001102dc633390100008806e3999c806000413371ccca4020001f31b8e6632008000ee6dc633090000007726e399847fe0006e3997c7fc0006e399747fa00043fb710cce3fc0002095b886651fd8000f96dc43318fe80007716e219847f2000,
0x4000dd232e9064000dd232d9060000dd232b905c00088b6e8199c82c0003ebb740cc64150001df5ba066120a0001ba065d2098001ba065b2090001112dce33390440008886e7999c820000417373ccca40f0001f55b9c6632070000fa8dcf331903400077a6e799848180006e7996c816000443b730cce40a00020b5b98665,
0x5bb66612150001bb665d2148001bb665b2140001bb66592138001bb4657213000111edd4333909400088e6ea999c84800041a3754cca4230001f69baa6632110000f00dd53309084000dd532b908000088d6e9199c83e000446374ccce41e00020cdba466520e8001064dd333290700007d96e9198c8360003bfb748cc241a,
0x5bc866121d0000f20de533090e4000de432d90e0000de432c90dc00089b6f0199c86c000420b780cca4350001f9dbc066321a0001130ddf33390cc00083e6ef99948640003f2377ccc64310002255bb46672180001128ddb33390bc00083b6ed199485c00041d376ccca42d0001f81bb66632160000f0edda33090ac000786,
0x50a2df033291280007f76f8198c8920003ceb7c0cc244800037c0cba447000229dbd8667223000114cded333911400084d6f619948880003f9b7b0cc644300037b0cbe44200037b0cba441000227dbc8667220000113cde533390fc0008456f2199487c0004223794cca43d0001fadbc866321e0000fd4de533190ec000791,
0x4d8645b000239dc586c322d00011cae2a36191640008e27149b0c8b0000470b898d864570002369c426c322b00011b2e1e36191540008d370c1b0c8a8000467b850d8645300022bdbe8667229000115cdf533391440008ad6f9199c8a000045637cccce44f0002149be66652270000ff0df333191340008ab6f8199c896000,
0x400076600391c4000c524ee1d9c00a4700002774ecc00523700018a476700191b40009dc3b3800c8d8000484393cd8646b0002419c9a6c3232800120ae4a36191900009017231b0c8c600047d3904d8646200023e5c7c6c323080011f0e3f36191800008f571d1b0c8be00047938e4d8645d00023b9c6a6c322e00011d0e2f,
0x40124820002798ee00092408000ee000724000018b89e63b880148fe00062e9dc000a47e000279cee000523e80018ba9e73b8000c8f800062e1dc400647b0002798ee200323d00013c276b00491e40009e03b500248f00004f09da800a4770003158ed600323a80013c076b00191d00009dd3b380248e60004ee1d98012472,
0x4ef400524900018ce9f13bd000c9220006331dec00649000027c0ef600324780013dc7780049238000c653bc001491a0004f79de000a48c00031953de778001922c000c643bc800c9140004f49dcc01248800027a0ee40092438000ee400724300013d27720029214000c5f4f49dc80064840003178ee600324180013ce771,
0x4efc00725080018d677e00292800009f53bf001493e000635a7d4efc00324f00018d477f00192740009f43bf800c9380004f99df401249b00027c8ef800924d00018d09f23be80149320006349df000a49800027ccef800524b80018d29f33be000c92c0004f91df400649500027c4ef600924a00018ce77a002924c0009f1,
0x496200063927f0f0e00525800018e678600292bc0009fd3c3001495c0006391e1c0064ad00027f0f0e00325600013ee78100492ac0009f63c000249540003c0001c9520006369e0000a4a800027dcf0000525380018da9f73c0000c94c0006361e040064a500027d8f0200325200013ea77f004928c0009f43bf0024944000,
0x540478c004930400078c0039300000c785011e3400a4bf00031e4f1800525f000140678c00292f4000c783c6800c9780005011e340064bb0002804f1600925d000140078a00492e4000c765001e2c00a4b80002804f1400525b80018ec78b00192d4000a003c5800c9680004fe9e1c0124b300027f0f0c0092590000f0c007,
0x49a40003cc001c9a20006422838f32005268000190a798002933c000a0f3cc001499c0006421e640064cd00031f8f26003266000140e7910049328000a063c800249920003c8001c99000063e2818f2200526380018fa7900029318000a073c8001498a00063ea81cf2000326200018f8791001930c000a063c8800c984000,
0x4f3e009271800142879e004938800079e0039384000c8b3cf00149c000050a9e7800a4df0003228f3e00326e800142879f0019370000a123ce00249b60003ce001c9b40006442848f3a00526c800191279c0029360000c895099e700064d60002844f3400526a800190ea113cd000c9a80006431e6c0064d30002838f30009,
0x59627c402f93c8000a3b3e2017c9e2000658a8ecf8805d27800019607c502e93bc000a373e0818c9dc00051b1f000c64ed0001f000c24ec00032b146c7c102f93ac000cad3e0017c9d400051b9f000be4e900032b546e7c002e93a0000cac3e081749ce00051b1f040ba4e6000285cf42009272800191a7a00029390000a15,
0x4000cb85211f340be50100032e4f9805f28000014867cc02f93fc000cb95219f300ba4fe00032e0f9a05d27e80014847cd02e93f0000a403e5018c9f600065b9f280be4fa0002904f9405f27c800196ea413e501749f000065b1f2c0ba4f70002900f9605d27b00014767c503193d4000a3a3e2018c9e80003e201849e6000,
0x54967d50319444000a4a3ea018ca200006602928faa05f28780014967d402f9434000cc15259f500ba50c0003300faa05d28580014947d502e9428000a483e9018ca1200065f2920fa605f284000197e7d202f941c000a493e9017ca0c00065fa924fa405d28280014907d302e9410000a433e6818ca060005211f300c6502,
0x4fb405f290800198ea513ed0174a400006631f6c0ba51f0002940fb605d28f000149c7d80319474000cc53ec017ca380005279f600be51b000331549e7d802e9468000cc43ec8174a320005271f640ba51800033094987d702f9458000cc33eb017ca2a0005269f580be514000330d49a7d602e944c000a4c3eb8174a24000,
0x4fca06329880019a27e402f94bc000a5b3f2017ca5c000668a96cfc805d29680019a07e502e94b0000a5a3f28174a5600052b9f840c652a00033314ac7e102f94a4000ccd3f0017ca5000052b9f800be5270003330fc205d29300014a27db0319494000a503ed018ca480006632940fb605f291800198e7da02f9488000a51,
0x40be541000337d4d27f202e9500000a633f6017ca7e00066c1fb40ba53e00033594c07eb02f94f0000cd73f5017ca760005309fa80be53a000335d4c27ea02e94e4000cd63f58174a700005301fac0ba5370002970fcc06329b00019a4a5c3f3817ca6a0006699f980be5340002974fcc05f29980014b87e702e94c8000a5b,
0x4ff60632aa00014e27fa02f954c000ce75389fe80ba5520003398ff605d2a880014de7f90319540000ce53fc017ca9c0005379fe00be54d00033954de7f802e9530000a6c3fb018ca940006719fd80be54900029b4fec05f2a400014d67f402f9518000ce03fa8174a8a0005341fc80c6543000337cfe405f2a100014d27f2,
0x417a564000342952881f05c958c000d0b40f02e4ac400054aa078172561000342d52a81e05b9580000d0a40f82dcabe00054a207c16e55e0002a450360bd2ae800152081a05e9570000d06548206c17255a000341d0340b92ac800152281a05c9560000d07548a06816e55700034190360b72ab000152081b05b9554000a71,
0x4ae800054ea09c17a5730002a7104c0bd2b90001a24a9c41382e4ae200054ea098172570000344d53a82605b95bc000d1241382dcadc00054e209c16e56d0002a6d04a0bd2b6000153482405e95ac000d1054d209417256a00034450480b92b4800153682405c95a0000d1154da09016e5670002a6904a0b72b3000152881e,
0x5a3aaa741802dcb0400055320c416e5810002a9505e0bd2c0000154882e05e95fc000d1a55220bc17257e000346d05c0b92be8001a36aa541702dcaf800068d20bc16e57b0002a9105e0b72bd000154682d05e95e4000aa241602f4af000068c2a8905a0b92bb8001a3282c05c95d8000aa341602e4aea00068caa8d0580b7,
0x5a40aaa41a82e4b24000690a0d0172591000348555683405b9640000d2041a82dcb1e00055520d416e58e0002aa50660bd2c6800155083205e9630000d1f41902e4b16000554a0c817258a000347d55283205b9624000d1e41982dcb1000055420cc16e5870002a990600bd2c30001a3a83005c9610000aa741802e4b06000,
0x4000d2c42082dcb4200055b210416e5a00002ad507e0bd2cf800156883e05e9678000d2b41f02e4b3a00055aa0f817259c00034ad56a83e05b966c000ab141d82f4b3400055820e817a599000349d0740b92cc000156283a05c965c000d27558a0e816e59600034990760b72ca800156083b05b9650000aab41a82f4b26000,
0x41725b000034e558684c05b96bc000d3255e211c1725ae00034cd57a84605b96b4000abb42282f4b5800055d211017a5ab00034c157484505c96a8000d3142202e4b5200055da1101725a800034c557684405b969c000aba42282dcb4c00055b210017a5a500034b50800b92d2000156e84005c968c000d2d55ba10016e5a2,
0x417a5c00002b290a80bd2df8001a8285405c96f4000acb42a02e4b780006a0ab2d0a80b72dd800159485505b96e8000ac842902f4b7200069fa1481725b80002b250a40b92db8001a7eac942902dcb6c00069ea1401725b50002b1d0a00b92da0001a7aac742802dcb66000561213017a5b200034e50980b92d8800158684c,
0x42225d00002bbd0f21172e780015dc87808b9738000d6543c044cb9a000577a1e02265cc00035955de878088972c000d6443c8444b94000575a1d422e5c90002ba90e81172e40001ac0aea43a844cb8c0006b0a1d02265c50002bad0e81132e20001ac2aeb43a0444b860006b021d42225c20002ba90ea1112e08001596855,
0x4bbe00057ea2182265de00035cd5fa8860889774000afc4438444bb800057ba20422e5db0002bd91001172ed0001ad8af6440844cbb20006b6a2002265d80002bdd1001132eb8001adaaf74400444bac0006b622042225d50002bd91021112ea0001ad687e089974c000af543f044cba40006b5abd50fc1112e880015e887f,
0x4be00006bc22342225ef0002c0911a1112f7000160088a08b97b4000d77445044cbd8000580a2282265eb0002bfd1121172f480015fc88808b97a0000d7457f22242265e700035d51101132f30001aeaaff4440444bc80006ba22242225e30002bf91121112f100015f888608b9784000d7257e221c2265e000035cd10c113,
0x4000d81585a2502225fe000360112a1112fe800161489508897f0000b05447845cbf6000582223822e5fa00035e960888f08997e4000d7b447044cbf0000582a2382265f700035ed60a88e08897d8000d7a4478444bea000582223c2225f40002c091181172f98001af288c08997c8000b03446044cbe20006bcac0d118111,
0x562a89e0889840000b1444f8444c1e000588226822e60e000361962089b0899834000d8744d044cc18000588a26822660b000361d62289a0889828000b1044d8444c12000587a26422e608000361161c899089981c000b0e44c8444c08000585a25422e6030002c291281173010001b00b0a44a844cc020006c0a250226600,
0x4000d97455044cc46000590a2a8226622000365d6428aa0889884000b204558444c400006caa2a022661e0002c7114c11730d8001b268a60899868000b1d453044cc320006c9ac7514c11130c00016388a7088985c000b1544f845cc2a00058a227822e614000227822a613000362d13c113309000162a89e0899844000d8b,
0x568a8ce0b598cc000dba46785acc640005a2233c2d66310002c9515e1173180001b34b24457844cc5e000592a2b822662e000366d64a8ae08898b4000b244578444c56000591a2b422e62a00036616448ad08998a4000d99456044cc50000591a2b022662700036656468ac0889898000b224568444c4a00059022a822e624,
0x51b01713218001b8a8d80b69908000b4f46c05b4c820006e2ad3d1b016b320000169c8d90b598fc000b4846905c4c7c0006dfa3482da63d0002d251a416d31e0001b7eb4946905acc760006df234c2d663a0002d211a616b31c80016888ce0b898e0000dba5a2233c2da63600036ed19c16d31a800168a8ce0b698d0000dbb,
0x51c416b3290001b9c8e30b59944000b5847185acca00005ab23802e264f00037351c016d32700016ae8e00b69934000dcd5aba3802d664c0002d591c216b32580016a28db0b89928000dc65a8236c2da649000371d1b416d32400016a28da0b6991c000dc75a8a3682d664600037191b616b32280016a08db0b59910000b4e,
0x42da661000374d1cc16d33000016ba8e60b6997c000dd35aea3982d665e00037491ce16b32e80016b88e70b59970000b5a47205c4cb60006e8a3902da65a0002d6d1c816d32c8001ba2b5b47205accb00005ad23942d66570002d651c617132b0001b9cb5847185b4caa0006e7a3882da6540002d651c416d3298001b9eb59,
0x4000dda5b223bc2da66f000376d1dc16d33700016ca8ee0b699b4000ddb5b2a3b82d666c00037691de16b33580016c88ef0b599a8000b5f47485c4cd20006ea2d791d216d3340001baa8e80b6999c000b5f47405b4ccc0006eaad7d1d016b3328001ba88e90b59990000b5e47485accc60005ae23982e266200037496b88e7,
0x4000b6f47c05b4cfc0006f2adbd1f016b33e8001bc88f90b599f0000b6e47c85accf60005b523d02e267a00037851e816d33c80016d68f40b699e0000de15b5a3d02d66770002da91ea16b33b00016d28f30b899d4000dde5b423cc2da6740002da51e416d3398001bbc8f30b599c8000b6847985acce20005b2a3bc2e2670,
0x4000b7c48385acd1a0005bd24102e268c00037c520816d34580016f69040b69a28000df15bda4102d66890002dd92001713440001bda9000b69a1c000b7748005b4d0c0006f6addd20016b3428001bd89010b59a10000b7147d85c4d060005b7a3e42e26820002db91f01713408001bc8b6e47c85b4d000006f2a3e02da67f,
0x4e0a00027cc4f0e08000141c4f0e06000003c4f0e0400027c44f4e0200014144f4e0000000344f4dfe0005bfa4242e269700037d16fc9090b69a58000b7f48405b4d2a0006faadfd21016b34a0001be89090b59a4c000b7e48485acd240005bea41c2e269100037c96f89070b69a40000b7d48305b4d1e0006f9241c2d668e,
0x632d1f139100022791973908000c1b24a38b000072f24a38a800022b24a38a0000c1924b389800072d24b389000022924b3888000b631f038800006771f038780001771f03870000b611f138680006751f138600001751f13858000aab19638500005bf19638480000c31963840000aa919738380005bd19738300000c1197,
0x4e74000223c65ce70000222c4f4e6c000333c92ce6a000331c65ce680001f6c65ce66000330c4f4e640001f5c4f4e62000305c7c4e600001cac7c4e5e000304c65ce5c0001c9c65ce5a000303c4f4e580001c8c4f4e560002d7c65ce540002d6c4f4e5200019bc4f4e500002a9c4f4e4e00016ec4f4e4c0008f8492ce46000,
0x40000628cb152c5aa7500004658a922d53a780000c51962a48b4ce9c00000444f09ee2813a680022784f313f9d1c00113c27889fce8c00089e13bc4fe74500000222784f313e9d1000113c27889f4e8600089e13bc4fa74200000222784f113d9d0400113c27789ece8000000444f09de27939f800089724b39e00008931f1,
0x40011962a68b74ebe0008cb152c5ba75e0004658a922dd3ae80000c51962a88b6ceb80008cb153c5b675b0004658a9a2db3ad000232c54b16d9d640011962a48b6ceb00000314658a9e2d93ab800232c54d16c9d580011962a58b64eaa0008cb15245b2754000018a32c54d16b9d4c0011962a58b5cea40008cb15245ae751,
0x4b4a3353b700023e05a319a9db40000bc8f816a466676c00047c0b4e3333b580023e05a51999da80011f02d18ccced200005e47c0b4e3313b400023e05a51989d9c0011f02d18cc4ecc00005e47c0b4a32f3b280023e05a31979d900000bc8f8168c65a763000018a32c55316e9d880011962a88b74ec20008cb153c5ba760,
0x63e05ad19c9df40011f02d58ce4ef80008f816a467277b00047c0b4e3393bd00023e05a519c9de40011f02d18ce4ef000005e47c0b5a3373bb80023e05ab19b9dd80011f02d48cdceea0008f8169c66e77400047c0b4a3373b980023e05a319b9dc80000bc8f816ac66a77100047c0b523353b800023e05a719a9dbc0011f0,
0x471e78c0004928c0238f3c580024945ff1c79e2800124a2fe8e3cf1200008b4928c0638d3c400024946011c69e1c00124a2ff8e34f0c00092517f471a785000045a4946011c59e1000124a2ff8e2cf0600092517f4716782000045a4945ff1c49e0400124a2fe8e24f0000008b4928bfa3873bf80001791f02d78ce4efc000,
0x4c063953cf00024946011ca9e7400124a2ff8e54f3800092517f472a79b000045a4946091c99e6800124a3038e4cf32000925180c7267970004928c023933cb00024945ff1c99e5400124a2fe8e4cf2800008b4928c0e3913c980024946031c89e4400124a3008e44f2000092517fc72278f0004928bfa3913c70002494603,
0x4000548169818cfc600027909f40127e200013c04f60093f080009dc2790049f8000124a36019988943f03ef00023e06be33218288903ee1ca1f7400119635e1988c105ae2230fb07243383ee00022786ba3301818b585522220fa872033616e1f6c000116925182c72a7a20004928c123953d080024946071ca9e8000124a,
0x47c21713fa0000c1039308b9fcc0006021c6845cfe20003000e2c22e7f000017f87121173f78000bf838708b9fb80005ae19c82f4fda0002d60cdc17a7ec00016a06660bd3f58000b4c33105e9fa80005a419782f4fd20002d10cb417a7e800015485ba0633f38000a9c2d90319f9800054c16b818cfca0002a50b540c67e4,
0x50100001c8802422e8070000ce40c60bd403000066e00905ea0140002dd004818d008000360112c3968030001af88921cb4010000d784470e5a0040006ba222872d00000035810ec3967fc00019987e21713fd8000cc43ed0b89fe40006601f585c4ff000032e0f9c2e27f700019687ca1713fb0000cb03e30b89fd4000656,
0x4a9a4f516a89ed02e0002a90b722780052a693cc5aa27b40b0000aa42dc89e0b4c4f681500015485b913c2a693d45a627940a0000aa42dc89e152c9ea2d313ca04c00055216e44f0a964f316989e502200022685c439680e0000fbc17a17140600007da0630b8a02c0003eb00485c50140001ca82f422e8090000e4c0c6117,
0x45a682100016b86711962d1954c65a2d34100000b5c3388cb168ca9e32d169a07c0005ae19c4658b4a54d1968b4d03c0002a90b722782d713fa07400055216e44f05aa27f40e0000aa42dc89e0b4c4fe81b00015485b913c16a89f50340002a90b722782d313ea06400055216e44f00ba54f27a8b544f681800015485b913c,
0x45b682e00016b86711961988b6505a0002d70ce232c32f16ca0b00005ae19c465865a2d94158000b5c3388cb0cbc5ae82a00016b86711961968b5d0520002d70ce232c5a92a98cbc5aa82800016b86711962d3954c65e2d54138000b5c3388cb0cb45aa82300016b86711962d4954c65a2d34110000b5c3388cb169caa632d,
0x4c143948f817fcb5e387196a0e000060a1ca47c0bfa5af1c38cb506e0002d70ce232c33516ea0d80005ae19c46586662dd41a8000b5c3388cb0cc45ba83400016b86711961978b750660002d70ce232c32d16ea0c80005ae19c46586662db4188000b5c3388cb0cc45b683000016b86711961978b6d05e0002d70ce232c32d,
0x63e06072d78e2465e84200018287291f030196bc71232f4208000c143948f81804b5e389197a10000060a1ca47c0bfe5af1c48cbd07e0003050e523e0387197a0f800060a1ca47c02226092d78e1c65a83d00018287291f030396bc70e32d41d8000c143948f8180cb5e387196a0e800060a1ca47c0c025af1c38cb5072000,
0x47291f01c48cdd0a80003050e523e038719ba14c00060a1ca47c071a3354290000c143948f80e2c66a85100018287291f01c48cd50a00003050e523e038719aa13c00060a1ca47c07163334258000c143948f80e2466684a00018287291f01c38ccd0920003050e523e0389198a11000060a1ca47c070e3314218000c14394,
0x470e86300019987e124a330982c7c23874310000ccc3f09251974c163e11c3a18400060a1ca47c07223394300000c143948f80e3c67285f00018287291f01c68ce50bc0003050e523e038b19ca17400060a1ca47c070e33942d8000c143948f80e3c66e85700018287291f01c68cdd0ac0003050e523e038b19ba15400060a,
0x50dc0003330fc24943e71c7a1b40006661f849287ca38f4360000ccc3f09250f8c71e86b00019987e124a1f08e3d0d40003330fc24943e51c6a1a40006661f849287c638d4340000ccc3f09250f8471a86700019987e124a1f18e2d0cc0003330fc24943e11c5a1940006661f849287c23894320000ccc3f0925198cc163e1,
0x64943e71c9a1e00006661f849287ca39343b8000ccc3f09250f8c72687600019987e124a1f08e4d0ea0003330fc249416b332982c7d639143a0000ccc3f0925198cc163eb1c8a1cc0006661f849287d23914390000ccc3f09250f9c72287100019987e124a1f28e450e00003330fc24943e31c8a1bc0006661f849287c2391,
0x40084f74418000ccc3f09250fb472a88200019987e124a1f58e551020003330fc24943e91caa2000006661f849287ce39543f8000ccc3f09250f9472a87e00019987e124a1f18e550fa0003330fc24943e11caa1f00006661f84928cc660b1f68e4d0f60003330fc24943eb1c9a1e80006661f849287d239343c8000ccc3f0,
0x5132000140981513000027b8e3d12e0001408e3d12c00016d96ad12a0002a88cd512800016d8cd512600027b96ad12400027b8cd512200027b954512000027b8b6d11e0001408b6d11c0000b6197d1160000b60fa511400008918151120000890e3d11000005c16ad10e00005c0cd510c00002f154510a00002f0b6d108000,
0x40ba05f45a800000a00945980000060094590000006005458800071e65f455800071e3e9454800066a65f4538000b563e9453000066a3e945280005b665f4520000aa23e945180005b63e945100009ee65f45080009ee3e94500000b5638f44f000066a38f44e80005b660544e0000aa238f44d80005b638f44d00009ee605,
0x519400013d89fd19200013c89fd19000013d89f518e00013c89f518c00013c89ed18a0000e3872d1880000e2871d1840000b685c51820000b585c51800000b585b517e000089845d17c000088845d17a000088844d17800005c82f517600005b82f517400005c82ed17200005b82e517000002f818d16e00002e818d16c000,
0x45b22dd46f00005ae2dd46e80005aa2dd46e00005a62dd46d80005b22db46d00005ae2db46c80005aa2db46c00005a62db46b80005ae2d946b00005aa2d946a80005a62d946a00005aa2d746980005a62d746900005a62d5468800050228346800004fe28346780004fa28346700004f628346680004f228346600004fa27f,
0x51e600019a8cdd1e40001998cdd1e20001988cdd1e00001978cdd1de0001968cdd1dc0001998cd51da0001988cd51d80001978cd51d60001968cd51d40001988ccd1d20001978ccd1d00001968ccd1ce0001978cc51cc0001968cc51ca0001968cbd1c800016d8b7d1c600016c8b7d1c400016b8b7d1c200016a8b7d1c0000,
0x4712391483800070e391483000071a38f482800071638f482000071238f481800070e38f481000071638d480800071238d480000070e38d47f800071238b47f000070e38b47e800070e38947e000066a33b47d800065e33b47d000066e33947c000066a33947b800066633947b000066233947a800065e33947a000065a339,
0x523a0001f18f952380001f08f952360001f08f8d2340001ca8e5d2320001c78e5d2300001c48e5d22e0001c98e5522a0001c78e552280001c68e552260001c58e552240001c38e552220001c88e4d2200001c78e4d21e0001c58e4d21a0001c48e4d2180001c38e4d2160001c78e452140001c68e452120001c58e45210000,
0x47c63ef49800007c23ef49780007d63ed49700007d23ed49680007ce3ed49600007ca3ed49580007c63ed49500007c23ed49480007d23eb49400007ce3eb49380007ca3eb49300007c63eb49280007c23eb49200007ce3e949180007ca3e949100007c63e949080007c23e949000007ca3e748f80007c63e748f00007c23e7,
0x529a00027793cd29800027793c52960002249135292000224912d28e000223912d28c000222912d28a000223912528800022291252860001f78fc52780001f68fc52760001f48fc52740001f38fc52720001f28fc52700001f18fc526e0001f08fc526c0001f68fbd26a0001f58fbd2680001f38fbd2640001f28fbd262000,
0x4a965554b10000a9e5534b00000a9a5534af8000a965534af0000a925534ae8000a9a54f4ae0000a9654f4ad8000a9254f4ad0000a9654d4ac8000a9254d4ac0000a9254b4ab80009ee4f94ab00009ea4f94aa80009e64f94aa00009e24f94a980009de4f94a900009e64f54a800009e24f54a780009de4f54a700009e24f3,
0x52f20002d596c52ee0002d296c52ec0002d696bd2e80002d496bd2e40002d396bd2e20002d296bd2e00002d196bd2de0002d496b52dc0002d396b52da0002d296b52d80002d396a52d60002d296a52d40002d196a52d20002d2969d2d00002d1969d2ce0002d196952cc0002a895552ca0002a795552c80002a695552c6000,
0x4cae65f4c78000cb265d4c70000cae65d4c68000c0a60d4c60000bfe60d4c58000c1260b4c48000c0e60b4c40000c0a60b4c38000c0660b4c30000c0260b4c28000bfe60b4c20000bfa60b4c18000c0e6094c10000c066094c08000c026094c00000bfe6094bf8000bfa6094bf0000c026074be8000c026034be0000bfe601,
0x53600003b593dd35c0003c313dd35a000332999d340000331999d33e000330999d33c00032f999d33a00032e999d33800032d999d33600032c999d33400032b999d3320003319995330000330999532e00032f999532c00032e999532a00032d999532800032c999532600032b9995324000330998d32200032c997d320000,
0x512838f4e280010ea38f4e200010665ab4e180010745ab4e080010365ab4e000010a43354df80010663354df000103e3354de80010743354de00010363354dd8000fb25514dd0000f8a5514dc8000f825514dc0000ff02db4db8000fb22db4db0000fc82db4da8000f8a2db4da0000fc02db4d98000f822db4d90000efe4f7,
0x53ae00027b0a00f227704eb00009ec2803c81dc53aa00027b0a00f1676a4ea00009ec2803c51dad3a600027b0a00f0e7664e900009ec2803c31d9d3a2000473997d3a0000469997d39e000467997d39c0004738fa539a0004698fa53980004678fa539600044698153940004560e3d3900004468e3d38e00043c8e3d38c000,
0x49ec2803f09f013c60002a80b689ec2803f01f053c400027b0a00f427804f080009ec2803d01e053c000027b0a00f3e77e4ef80009ec2803cf1dfd3bc00027b0a00f3a77c4ee80009ec2803ce1df53b800027b0a00f3677a4ed80009ec2803cc9de13b400027b0a00f307794ec80009ec2803c99dc93b000027b0a00f24773,
0x4fec7d74f68000aa02da27b0a00fe87d54f60000aa02da27b0a00fe67d24f58000aa02da27b0a00fe47d34f50000aa02da27b0a00fda7cc4f48000aa02da27b0a00fd87cd4f40000aa02da27b0a00fd67ca4f38000aa02da27b0a00fd47cb4f30000aa02da27b0a00fca7c44f28000aa02da27b0a00fc87c54f20000aa02da,
0x508a8244fb0000b543342a80b689ec28042220953ea0002d50cd0aa02da27b0a0107e81e4fa0000b543342a80b689ec28041da0693e60002a80b689ec2803fd9f693e40002a80b689ec2803fd1f6d3e20002a80b689ec2803fc9f613e00002a80b689ec2803fc1f653de0002a80b689ec2803fb9f593dc0002a80b689ec280,
0x4c0838e2d50cd0aa02da27b0a011288754fe8000b543342a80b689ec28042aa0d13f80002d50cd0aa02da27b0a010a88354fd8000b543342a80b689ec280429a0c93f40002d50cd0aa02da27b0a010a08314fc8000b543342a80b689ec28042620b53f00002d50cd0aa02da27b0a0108c8274fb8000b543342a80b689ec280,
0x4a982d627909f14120003020e38b543342a80b689ec280457223d40c0003020e38b543342a80b689ec280456a23140a0003020e38b543342a80b689ec280455222d4080003020e38b543342a80b689ec280453221d4040003020e38b543342a80b689ec28044f21fd4000003020e38b543342a80b689ec28044aa1d13fc000,
0x546800013c95405b46041c70cd0b543e832f28c800065632c045c7e2a300001550aa05483cf95299c8a2d00013b84f24f065832e1980cd02a9a8ac0004ee13c93c0f3ca2a00009e0cac3e02fe0e18b4432c2a40b489dc6b05128000d6c44032e0f98c0438c2d40cc8a9c2d827a09f941400035a10f8cb43e43000e28b4c330,
0x54900009251b01606b211f83749c961c6089a91c00124a1c3181548c0009251b00c063f06df071871aa4400047c070c60a3018cd54860008f80e18c1460119aa8f80011963040e487d83f035e1b00b5a66551e00007c03e232ca8e40011962a815206582d52a5169547000054a96ad46c0008f818287283f01f71998cc86c3,
0x489066633229540011f03619828728b580b68fb838c888333a9500006c33c0112838c44822307294a60001f00f887e06670b505b14a40006e3236c7d2a5100009e49dc4f03be001549e00035e0718fc84475268000d6079122507188908ce71f91194980006f0adac2e08f452500004f24ee3038e3d492000360071910044b,
0x4d8644a3f01dfdc684480e3a9780011f035f182872844847a23e10828450b6a9740008f41f4a97000089a1c7a96c0002792a80f8070c32c1f10b68c143941c80fa071438c1c90e394b40001f00f892123f033019887d08551f20f982e2a5800009e49dc78b3cf800d4ae00013c93b866a5ad52b00023e06be32b1960c14394,
0x472838e08ba9b000033a1960cd066c3382d220910580bd53580023e032c19a02f066032e19916b54d200036185b48923ef0e2a06d4ce00036185b48923ef420a9980006c322511211de1c62232ef94ca00035f38ed0824495320000cce8ce43a0fc54c60009251b008946655310000d6044a420a338fc87e03bfb8d14c0000,
0x45a854802ea9d80002792a80020f887c03e69f54fb62d553a80004f28412771b0c88c44a0e3a9d000084419aa9cc0006b02242360396a720001ac08908ce0e5a9c40006c32241e75c968ab22307154e00001cb0e1872879044fa26515a38e3fc04454de0004550e3d4dc0000300b556dcb695be8fb54da0001cb0e18bfc60b,
0x4cc879e53f00004f25502771f10f807d83fc15205a6a7d00009e45b44ee16a15254f800013c95405b44ee3f20cd4f9a7d53ed95214f600013c8b689dc7e43e21f60ff07cd16a15200b854c2a9a9e800119616d1f00fb02d42a40170a9aa780004658aa02da3e01f605a854802e1528aa454c53b800232c55016d1f34faa7db,
0x400124a40d21d0c16395542000249488144aa26515a3353e697f0c0460608804495060001cb220512a8994568cd4f9a5fc3030e3022ea8200004511026020890e35502000361912c38a16b333adbd13ea8000005c0cbc65c32d1958cb06623320fc54fe0000b82df5be63e832f0f887c83e61f01970cb465632c0fb0cc43ee,
0x4b485a82d316b017aa8c00047c103433441396881705a42d4aa2c0011f04208cd105e0b82d682f15140002d81f84f0e5aa41d20f90a45a205caa240002792772068f8233554400002e03e832f0f887c83e61f01970cb465632c1990ccc3ee3312a1c0008410b81978cb865a32b1960cc489b47a0fbd50c000925223cc0aa85,
0x42d817054b80024948411ca0e390ea81a44d182d52c00005d210503c0bc197aa4c0000ba417a0c817833154900023e03342d50cb066c0bc1990cb8660a9100047c072838e1c80e48c14337548000017482741aa06865aa8f00047c0fca3342d520e907c8522d102e551c00013c93b8f8a81a19aaa3400033a3e68cd104e5a2,
0x57521c7552000038ae1f5d4aa8c000ba20e5aa88000e190e3aa84000ba30e3aa800001c570cae8d53e00070a871d53c0005cf871d53a0000e2b85573ea9c0001988cc865632c1978cb865a333198153600021e112087c44c220112888c44421d2a680003f01f30fa07d83e41f10f807dc3ea54c80003941c40e32a6000016a,
0x40001c5716aedd56c0005da072d56a000715871d5680005da871d5660000e2b8ad76aab20002ecc396ab1000071dc50bb25580001c501c555780017641c555700017601cb5568001c4e1c755600017621c7555800038ae275d8aaa8000bab0e5aaa40001c77102ea9550000710071554e0005d5071554c00070f871d54a000,
0x4396ac900038ec38eac80002f1438eac70000715c76bc556300017861cb562800038ee385e12b10000e380e2ab0c000bc20e2ab08000bbf0e5ab040001c75df38d158000071a071557e0005df071557c0005dc872d57a000717071d770abc00038b838aabb0002ee038aaba0002ed8396ab900038b438eab80002edc38eab7,
0x4000bd70e5ab6c0001c77262f595b400072607155b20005eb07155b0000725871d5ae0005ea871d5ac0000e2b92d7aaad50002f4838aad40002f40396ad3000391c38ead20002f4438ead10000715c8ebd15680001c801c556780017941c556700017901cb5668001c7e1c756600017921c7565800038ae3f5e4ab28000bc4,
0x55dc00032e8fa55da00032d8fa55d800032c8fa55d600032b8fa55d40000b819747ceae9000196c7ceae800019647ceae7000195c7ceae600005c0cb63e55728000cb23e55720000cae3e557180002e06591f1ab880006571f1ab8400017032b8f855c00005ec872d5be0000e3b9397b0ade000393838aadd0002f6038aadc,
0x40006611f7ac0000065f1f7abfc00065d1f7abf800065b1f7abf40006591f7abf00006571f7abec0001701f6998d5f40003308fb55f200032f8fb55f000032e8fb55ee00032d8fb55ec00032c8fb55ea00032b8fb55e80000b819847d6af3000197c7d6af200019747d6af1000196c7d6af0000195c7d6aef00005c07d265f,
0x40006b158a0000d84b1300013d86685503020b685005aa32f0fa071cb1000010f04f46581f10e20bfc32e16a1690a944f05878000d8644d0e52c300001703338fc56140003328fc56120003318fc561000032f8fc560e00032e8fc560c00032d8fc560a00032c8fc560800032b8fc560600033285c07deb02000198c7deb01,
0x4c002d62a61e2c006b210001e0400c7723b389e564000005d206d04882c199ac7c0000ba40da07d04832f58f00006691f03050e50b5438e30221e103e33019b0cb066432e58e800017482740da090662b1c00047c0c143941c70e4872038619cac6c0006c158d0000d7eb190001af563000035dac5c0006b758b0000d6ab15,
0x47d31963f51fc8f947d23eb1f6caa454c59a0000aa11963f51fc8f947db2a915305a6b33000154232c7ca2a915305b2b31000154232c5522a60b756600002a84658f947d23eb1548a982d559500005b513c13d95485ac2d42a5ac9c00028014109f04f09f659200005007703bc0a084f00055910000cb43e421f0cc0b4c38a,
0x45bc2d43e51f98fa47db2a644f0a9054e031acf80004f600444f0f007714fbacf40000080031e00ef227d59e0000b603e92d134b1a60d3869e3441a30d1c690b504012b3b0000b6a32c7f62a9b38c0bc2d216a0b580c4b380000180f9454a65b81785aab370000b6a32c7ca3e91f6ca9ab360000180fb654802f0b4d66a000,
0x4c0038b5a500023e060a1ca0e390e832d1c916bc7145ff5a4000072c3941c7222472477b1c517f8c0438608bad1c0003961ca0e3872438a2ff1818c0438608bad0c0004f600444f09dc27f5a100005002823b81df04f00055a0800050000889e1e04f2077c4fb2d000002da8cb0b50fa47d63ed81885b8cc659f80007d2008,
0x56b60001400a08ef878a13c00156ac00032d0f9087c3302d31530c0038a16b1dec006b540000b685bc2d43e91f585b82d202fad480011f03050e50c0832d05c96bcc005fe301045870eb510004928c14604444a2a4c005fe3010458fa879a3bd0e456a00001cb0e5071c8814478e48f0238a2ff180822eb4d0000451118889,
0x465c3321960cdcb5e0b91c92da00002801411dc0ef0786002ad9c00028027b20d50368244160cdc17ab660001968cb83e41f310f88803301991698b502d616c1df0c006021c50e3000627e2a9ad8000065a1400b687c843e198169801119616a1f28fd47f63eb1f6ca985530311e04c0038a002ad740001144462204c0438d,
0x4882b7700044f0ecc4f113dadd400113c27b0a056e800089e1e28f3c27900200216e600089e13d8ecc77e3cf09f56e400089e13d8ecc27f5b8800249460a3021f110f03935b800006683e830216a8cbd13c1c71f149ecb6e0000cd23e06643050e507d2b6d0004928c146044409f34726b6b0000cd23e060a1ca0e38c08330,
0x472438e1c30e207145ff5c800006691f019b16bcf88d1168d1125c50b8e0000450cce1ca471b5d15fa1165abad902d6b870004928cb45a627909f05ac54c21f0cc07c838d5c20000cb48e346c0f956fe00005d3444892a9554d82f038eb7e0000450c0438d6b622056f80003061828ee46043e617f8c006022fe35b56f6000,
0x4b5e05f16b1531a7255313e2a71552ac31980e281786004f3ad756bc3e40b8000c892b9600002e9a72ac305e1125a221c75ca80022782db27709e572800021eae480003348f81828cce3361ca16bc9e04f227a09e84f827e3cf1de8f223921c718105a82d616c1f10a9454c2a71fada5a7cc3ea1f6da224495c88002494394,
0x4ef47d42242ddc3941c65d30000228b1d3b89f2c8901166c3b64c8981c75d0000087eb9e0000cd23e060a89e199c7285af16d97f8666b9d00044f0cac5a216d8cb070c5fc1f013b97380008f8182a2786671ca16bc5b65fe1998e48718b9b00047c0c143942d79810bfc33305c8e3573400069c8ccc8920b75cc800017465a,
0x471c6043f39fcc7183861c422311348a6445044022cbb800034b466244905baedc0003348f8182a27866719b0e50b5e33216d8e3576c00005d16910760b8197aed40003348f8182a27866719b0e50b5e2db1c68f8176600032c23bd1a43e35d800007d07eb1f00fb838e3e21f21e447e016d5d580002286671c68f807c43f0,
0x5a4ed411f02b2c1784481f7872d210b445e18000ee47cc22407188941ca5e10000228b016bb8459114bc00000cd23e060a89e199c7285af1990b6c71832c198aefc000656474a3987c2bbd000492a2786672d78cc85b638c1960e187c03e61c8aee80003348f8182a2786671ca16bc5b632c1c30f80726bb90004928c14394,
0x42e044919787157a000005d112552aaa305e346438ebcf0004928cce5af1990b585b054c2a709f84f838c1980f84726bce0000cd23e060a19b0e5066432c1980e1d7980009250e5071c38c1c80e187245fd5e500006691f030544f0cce3361ca16bc6642db1960e407c03861f7af200000ba6832a4017881b5e20000174667,
0x422888c43a2254716bdc0004928cb43942d30e385ac54c13e0cc0f023e444d223d1128811c913c8714bda00044f05b67813bd93cd7b20001f40f807dc7db3c08f887e0b5e5ec000017465619682f08923e15eb80006691f030544f0cce3361ca16bc6642db1962f500000ba698aa555760bc0e391257a400005d1691692b5e,
0x45ac2d83e01530a9c76613f09f071833047023a52128751f8af980006672d78cc85ac2d82a615384fc27c1c60cc07c83e644722b8226be500047c0c1513c3338e507d05af1990b6c71832d2248fb838abe4000045110011643a98057c6000471a3982e03e55ef80023e060a1ca16bc71c32d446225472438a2ff18057ba000,
0x47283e82d78cc94a005f1c718105ac2d83e01530a9c7e73fd954ced477e13f09f071832d1f00fb838e8e9484a1d57e00003338f802d83f00b52fbc0011f0305199c7285af1990e38c082d616c1f00a9854e3f39d984fc27c1c60cb47c01c743a8fc022cbee000199c7c08e60b60fc1ba63e75f400024946671ca16bc66438e,
0x4b5ea4202f9810aa64490e382dc2d65fe2fe0444c007725fd00022782db2791e04004c5e5fc0000b5ea4a02f954c8921c705b85ac7d677a5fb0000b5ea4202f954c8921c705b85ac7d67725fa80024943941c71f00ecc38c43a223c714116575afc80011f03050e50b5e38e3e01d9871832d43a0e2822ebf100047c0c14667,
0x4c16c070004928c082db08b2bddada38a3000e207205fe1c317f0ee4c0500011211de1c60e5b0100002db33396bc8923943050e482d61c705b93cd80600016d999cb5e4491ca18287240b727a13c97fe00019a47c0c1513c3338cd87285af1990b6c8923ee0b58f887143921c82ff800113c16d9dcc9eabfb0001830c14667,
0x582e0001f11960c163882a513c04f42d419ab0580003963058e5071c11760a0000cbc17032e1968cac6583330fbd82600092522791128953021facf0c1103050e3581c0001cb0f90cb42db3050e507244f21c60e28710390604800249488144f222512a88f16da114222c08000492913c38e3f5a11422238c1c50e20720386,
0x40006041c705b09ec3342d544f58600002a90b6d85c000925181022c5fe3001820c14391616000249489e44498109ec1131c40e285002db1f21968c1438c2790e518540001f40f887c83e61f80f807d865b61180006685aa8cb0b6d0880b9610000113c38f60f00023e03342d5b0740002da8cb15458360008f81d9cf82335,
0x4716c3c000220513c89508a0e25872000925220513c88944aa23d15e4f689e0b6c22438a3050e218700009250e38728b152feb0dc00124a1c70e287283881c30e30c02c36000492871c38a1ca0e2070c38c301b0d400089e457845072c60c3020448fd67fb1c51828728b152ff17f0c0060230330cc00124a302182872ac32,
0x489688144f05b189c000440a27912a88f08a0e587143904229f80224b14625000249489e3020e207143903030cd4226c490000b68c0838e1f413d8cbc28019a31200004480e2912d10238e1c40e282d84f689e04485b4b506210000c0838e0b613da2782da19a31040006041c705b09ec28016d20e987e000440a279112114,
0x627800813fb16800124a440a2791128ad4478e2050113c19a9dcc7243943bf1da98b000089e1dccf3c76a3c509e58ae000925227911e3881c547c066a39408b0e4070ec53000227915a1143cf1e4422c391629000111288f1cb0e3871038a1c90e50f02117628800038a16d1f4197d8a00003020e389eec4f000112038a8f9,
0x47e03ee1f59dcc720394632000249488144f2224c083888f80cd471ac63000492913c8894478e207151f019a8e4872838c1c8318800124a44f223c71038a8f80cd47243941c60458720c5e000071a49488144f225511e38a4228fc1ba47e07258e358ba00027b44f0efc78b00409ed8b800027b13e09dc4f0635316c0004f6,
0x49ec28089e1e40ef077c3c39e2cf3e00863700022787903be1e2cf3e00813cb1b400028089e1dc0ef078700409f84f827863600005002823cf9dcc012c6b00022549ec2da140465866a39130484458d200027b0a022787873c09e40ef8008633000249489530220ec72ac65000112249488144f222512a88f16d0a02278335,
0x47d03f01f00fb87c43e61f22d40720c7b000220512a1141cb0e389ec2da14046587d0a9c05c9688b485a62d43418b543941f80f807dc3e21f30f916a0393089182d8f400044f225422860c3020b6850119619a8e44bf85fe300180822c60658ab1d000089e444a2551328ad4478e5871038a27b0a022783941c8845d8e0000,
0x63e033442020d41705a364500009ec28089e371db9edd56dd36f9ba4661644800038a44b440a2782da2da14044f07d03ef643000115a11427b0b685005504460e4c224b02642800038a44b0b6999d11ac83000112038c1c547c912d13c2da14044f07d03f01f00fb9902000224071649488144f222512a88f0b68b6850113c,
0x45b8c9400011122783ea1c81980c0c7d53e21f00ef45ac19b0b559260008f80cd0ee282441a96bda220b819902f19240008f80cd0b5484041a82e0b4ac9100047c06685aa41a82e0b4a0bc64800005b513c3ec1f004f654816a0170aa4c8f0000180fb67c02a40b4d91a00019d0cd0f1884041220b0b445a419c02f5916000,
0x632c7d83e01fe0fc87e016a15480c405c65280005b42de16a0b705a4a5065200022787c43e009f4ed62d565100009ed13c3b909fd94200016d44f0faa7cd3ed9f60f887c03fc1f9001027964d80009ed13c3cf1df801027d64c80000c07d802e15385b2c960000b6a27827b2a4b2540002da8cb1f48fac2d41690170a9c2d6,
0x595e00016d0a022787cd3ed9f60f807f816a017001027e13c154d95c0000030020ece77213db2b40004f616d0a022787d53e69f6cfb07c43e01e7995800016d4658ff02d402e154c5a42d803132ac0011962a81f54f9a7c43e01dc85aacaa0000b685bc7cd3ed80245a806365400005b51963ea9f34fb62d402eb2980002da,
0x450113c40d20c907483e429209105833700402e599e00027b0a0227882741aa06906485242202f066e009667000000c0083bc1dcc9eacc900013d85b428014147c0aa03342d5209d05e83540f20c907432c2d616bcf9a5a40049f159860008f816a8b5c5a42d316b066ecb900013d85b428089e1f54f9a7db3ec1f10f802d4,
0x4f9a2d419b1f54fb67ca2a600213ce9f062f0b719ac0008cb1540fb654c3c08b759aa0002220b6a2783ea1c81980c0c5ac3e00b5066c7db3e50170ee22dc66a00007104f616d0a022786581f1209d05e83540d207906483a41f2148bfc84441220b0b5e7c03e68b5017833766980009ec4f83b99dec9dc4f0001b3400004f6,
0x4fae0623ed0b519c40008cb15400c42dd67000009ec28089e0cd0b54827417a0d503483241d20f90a484441220b016c33205e33780000ba41396a1a2433366e80008882da89e0fa872066030316b0f802d419b1f6cfd47f202e0b719b400016d46585a87db3f51fc80b82dc169336400044416d44f07d43903301818b587c0,
0x4f820bc05baa4066406267380005b519619a0cb108884c2d79f0467033005baa40fb633216e0b500b805f51b33980002da8cb0b705a82d22a4b3940011962a80cd0b5481e19616bcf820bc19802dd5203320310b559c800027b0b6850119619a209d06a32c2d620910588302d11698b505a43e082f59c600016d4658f827ec,
0x4c0838e0b68b685003341f433c00006041c705b45b428019a24019de0001c40e2a27a38c2ff18007c83e632d19707c4658199180a32ecee0000e2227a5fe1f119623e2ced00047c06583361c3982872833419933ac0001c62258fc1b7c8861c6b3a80004f616d0a022783342d5209d05e83540f20c907432c2d621110985af,
0x42da667445b44400028016d89f84f84f1683000038a44b0b6844cc16afc332a21da0600092505c07d06661c8982c7e03ee331b40800124a440a2791128954478b6c70c6001c9b4000004f6140b3fc00038a89e8e30c003e41f31968cb8602199465866054b67d0000aa455005d20901785af3e69f10f8082f16ab3e00001c5,
0x44f8779279b4780002db41920d4ef40b841782f1a360000e3071489689e0b68b6db7c38668d0000fca3342d520e907d1f042902e5a3000016d82f106681f418a10416ed1700011186685aa8cb19887246081f616b9a2a000140001850427e13e13c0f000024fbb44c0004f689e1e78f1427c2781de4f00003689000038a44b,
0x5c4cd300002369c42d2f0002365c3cd2e000234dc30d2d000233dc28d2c000113088c43a2241128888d2b0000b6d06a0b84260ccda540001c50b585b07e72a615384fc27c1c618007c83e632d1970c0484019902dcb5ed2600002e906a0b82d10cb5a4a0001c70b6c70e60369180005b678142220d417ad210000a005b627e,
0x47243382d7350400113c19b16b07d444430319807202dc2a9350000044d0e534fc000908727b4f8000906726b4f400090572534f000090172334ec0008fa720b4e80008f971f34e40008f871fb4e00008f571d34dc000e3947934d80008ee71ab4d40008e8717b4d0000e2c473b4cc000e2a472b4c80008e2714b4c40008e1,
0x44fc6022a70b607184f42d4353000027c32d15305ac6001c50f906605a6279352c0006582a50b50b485fe2780e207c432e13d35280005481690e187c065627709e0bf85a219635240001cb225b5200001cb224b51c0001cb223b5180001cb222b5140001cb21db5100004481f70e523e066430535080011961f61118cc4608,
0x47288414229120c148f80b6b5540011f01ca1958ccc6582241828cc8d5400047c0c1439433387187dc8885ac05b5aa600022307188901ca2251e01aa40000e31f9088ed51000112838c44871f911919c7916a8000038c880225b53c0011961c91994c103f01f616b5a9c0008f80fb8ccc3f01ca1990c14d4d0000f98cb8332,
0x5ac200042091289dc4460e389e5ac00002242360396d5f000112119c1cb6af000088c1c5224392d15679d6ae80008923ef0e2a06c2dad5c0000fbc8928410b6b56c0008ef224112838c4465df3568000449420b8edab20009251128ccad5800021048948ce3f21f80efee346ab80008947e02241dfc38ee346ab00023e08f4,
0x46605a6279359800065a13f0e286602d832e154c66438c16b18007cc3e430116a0b4c77c001b59400065a1400b687c85a6004018a32c7f63e51e04aa638a3ed953000a33016a1800fd47d66b200005ac54c1f21968c0038a198169800677b6b180007c82d61981698c0065a1c5153000678b6b1000038a16b333adbd13e44b,
0x46643381960cd9ae600016d8cc867032c19b16b9ae40002d516c0f027db2d13481ae2000925227912a88f16da1e0c160bd6b8000072c38e30582f422ed6f0000b6c17a32c19b0cc8670d6e0000b6c17a338197b5b00002db1960cc86705a36b580005b678105eaaa9ad400027b0b6cf00d6900049284f82d632d0f90a9838d,
0x5b000002254928cccd7f000112a49465b6bf00011c68e62a60b58c0038a19816984f84f232d35f40004482262efc874bc82250a005b6d7c000112038c1c571f912daf60000e2912d10289e0b68b6db7e60b6bd00009ed13c13f1e18f3c78a13e13c0f207786ba800072c38e1c40e28f0c3941c90e19616d740000b6c16e844,
0x45b854d6c50000cb465632e0a005b400613f1f28f823e019a89f07c83e61c5362cc0038c1c31531b1200044f225472878619a9da90f038a4478448c046083001829b0e00044f22547287861c5223c2245fe300182870c3883010459b0a00044f0e523e07c519aa1e111838a447844db0800044f1815b04000474999d11e3f1,
0x4f8233513e15319ac2d416b13cdb2000032d19605b43940031f287c433516e1df84f854c66b0b505ac3e41c50e1db1e00016d4658f9a7db3ea9f040bad8e0000b68fb62de3e08b700c6d8d0002278cb465632e0a005b48951ca1e18f947c11f00cd4a983e443c0f9871488f089362cc103866c600005b47db0300b78f947c1,
0x45aed97000238ccb43302d31800f160060041dc11cc38a1f215304f82d66cb00024946670b518110348513001e7519c3e21f0241022c1112ff1820722d9500022787287901c50e2071839258ab65000089e44a9800716d9300011208981c55e4112913c28044a8e50f0cd920000e523e0335300b64400028016d00184fc7ca,
0x42d43f00b636780004480e30729c7e89e1402255b3a0001c7199cc0828016d2254668d9c000112071c396332199c2d4394428c7c07c43e0482045db34000471845071c65a33385a8c088951ca1d9c66a7e03fc1e2cf3e7900031dac01077013f1e7519c8d247323907c43e04820e282241166cc8000aa00603fc1e7cfac54c,
0x40b85533b3b6a80002da3ed8b78f82767031b6a400028089e1e40ee077c3c089e5b4e00014044f04fc77f0021e044f82786d300009ec28089e1d98f3c78a3c81dc0ef0da50000cd0b551f041782e465832e19b20c9b48000224071839444a92505a8c084f61400b6866a3956d0000038c4f61400b68aa0ba2223b67c000667,
0x47d044a16d1118f2016c6db00011de3e83338f887c08513f01e7520816c5bd36c80004480e30729c7e38e3020fa088c16d6d880009eedb00000a05b5e0002240718394e3f44f36b80001c55e413d85002da1f4911db5800027b0a005b45508cb1f6cfd47d23eb154cecc05f6d580009ec28016d154232c7db3f51f04fa47d6,
0x40007663b51e784f877b3b9b71400038e3e2845072caa405c96b5112394305a1e071438c3bd3710000448477c7c0cc86674690f8107681e0b50e502d8dbe000199d1cc16a1f3b6f40002da89e1f001785af3e21f60ee27ca4121f6d05e7d53e6b6e40008e333382e4b5e16d3058fb4222aff44436e00004481c7181038c1ca,
0x42e065b6f48000cbc6661f8b79c0008e947323607c2ddb0000fa07e03e01f30f887c865b6ea80007d03ee1f80f807cc3e21f21975ba8000471a3e0fd67d40b8198dba60004848fa0cbc8553330fbdba20008cb0b6c1785ae6e7000232c2db2d70cb5b9a0008f816a8b585ae19bb7300004481c7181038c1ca47c0fa0894dc9,
0x47143e62d782dc664840089b7e80011f019a1f34fa80b8413a0bcb5edf8000199c7e01716fb80011c63e81f805c07c03ee0b68f887d83ea47337cc000881444845111488c1c5b7b800038e440a22512a88f08a0e585b63941c90448714ded0000e3912a88f1cb1e187283921c50445bd80001f40fc02e06576f500011c68f8,
0x62781715af2dbd6c8b685be0fadc360003b91f345b6e19000112071c6040e307151f03e82259dc8ccee18000236d1f06671f8211504c3ef708000089038e30207183948f81f41dcdc1e000224071488c6670b59e756f68ab7008002494881444a25511e2db44f0e4dbf600016b0b60a9854e3f389f84f865a32e22307c889e,
0x5538e390000fa0ccc3f00b81978cb43e21f21960cc83e03310f99c520001c7181038a3e8225a204ee46661f805b56dcde432d0cd1c480001f41dc87e03e21f20fb87c03ec5a8b8800006660b81978cb465632c0fbdc3e0002240e38c081c547c0fa08968813b919987e016c70f0000ee45a22d21698b505aa3e6344dc38000,
0x505c39444f2224c16e4d000112071c3351f720b8cc889e4448e51c980000e385c16b0667225a221c960001c71120c081c6725000089038e302071a278e490000b6c6705a22d416b017ae4700046585b681a19c16b9c8c0002234658cc4b4419c34187246083e0b90c00119616da06c1700bc72000001791f019a16a8664336,
0x57ae7e0732000089038e3020cd627ae630000cd627a65832d19707c43e41f322791548a62a6182dcb600019ac4f4cb065a32e0f887c83e644f22a8a9860b1c6396800033589e8f98cb86021c61535cac00019ac4f47c865a1c51800fac54c72a0000cbc17032c0fc5ca60001c7181066b13d1ca21e071460a727000071c335,
0x5494e730000180fa454a02f32fc5aae6d0000b68aa11963f51f28fa47d63f91fe0fb62dc2a939a80001c722385b47dadd45dc39a40003e832f0f987c466432d1958cb065c33105c0fc08ef4839e787c03ee0b5b9a00001c789e1115cce000224071c66b13c2251f05ccc000224181038e3352250fc5cca000224071c894e34,
0x632c7c03f51f28fa47d63ec1fc8ecc7793ed81705b8e7d0000b6a32c7c03e91f58fb02dc3ea81780b8e790000b685bc7e03ed1fe85b805f73c00005b51963e01f48fac7d816e0171494e770000b680c02de3e00b70fa87cd02e292dcea00016d154232c7ca3ec0b70fa87723e68175ce800016d154232c2dc0311538aa42d8,
0x489038e3020cd47cc3e22251e78ed67d43ed3a1c0008f8422999c7e08344748fbdd0c00016d154232c7ea3e21f28fa47d63ec1fc85b805d2a93a140005508cb1f10fb005d2a90b4dd060002a84658f9455216cba080002da2a84658f807ea3e21f28fa47d63ec1fc85b876b02e3a040005508cb1f00ecc2dd73f80005b4550,
0x4aa6e98000181119c8e647c0fa066a3e61f11968cce3f03f023bcefe54c16b09f09e43ee1f005b5d2c0001411d984fc790004ba540002da2a84658fd47c43e51f48fac7d83f90b70ef47d502eba3c00038e9251de872811643c22307147d44448e31ae8e8c00044f0ecc79e3c500204f2e8a00044f0ecc77e3c589edd10000,
0x4f0277c3bc1df84f8ea20000018ece77800409edd420001411d9cf0227c004ba8000113c3c39e04ef827c3c83a7c0004481c7181066a3e61f111285aee9e0000b68aa11963e01fa8f887ca3e91f58fb07f22a93a700005508cb15485bae9b000112071c60419a8f987c444a3b33a640002da8cb1f48fac7d816e1dfc0b82d6,
0x4ece88f44a8e2872011675e00022787873c09df0f20eb4000071c8966670b5a239d6600089e1d9c01000513dbaa400113c13e002000a7713c03a9c0002da2a844f0f807ea3e21f28fa47d83fb1d9caa62d63edba980000063b39dc0ed427d75200005b455089e1f48fb07f63b3954c0bc2d61690174f022d47518002278767,
0x47dc77033185add9c0002240e3838e33522596bc7283ee33205accc67d4765800038e33522596bcc161110b5998cf98eca00044f0ece77113ebb240003353331960f2265a32e1988cacde47618000c083358cb2278f0e8953c88e45d7e0001c7181066b13c43a21e113c8aa3b3a23d12a38a3c83af800060419aa1e113c8aa,
0x4ecc3ee1f605c5dda0002240e38c083351f30f88c14ee80000b680c02de3e08b705a87db2a40175dcc0003024928c0060a3010458726ee40000e3872c3943b30e2870c38c1c41f015d6ede000181066a8741cabb600002da2a844f0ece7c03e21f60f20b6e5bb2de8fb63ed768800089038e0e38cd627844b3b38e50c168e9,
0x5baad1332d3749bc865c332346cf3cf0200044f0ecc79e3c009e1e020001411d984fc27c3c00025e0000089e1d98f3c00577e80005b455089e09ecee47cd3ea8b500baefa00019782e03f1779800038e44b33385ad100ef10000e3838e3358cb0f988963943c3182ccac3e01f21968cb86675b205adddc0000e38f987c489e,
0x5e3c0000e3912cc161110b5999504cf1b00044f0eccb1458e1e78f1439178c80005b45508cb1f6cf9a2dc3b91f28fb005d78580005b42de16e1f60fd405f78480005b513c13f1f6cf9a7d83fc00204f027b3e01f545a8f080000b68aa113c13f1f6cf9a2dc3b91f28fb000813c09ecf807d4783800066b13c3b31958cb0666,
0x4fe47db13f0b70ef454827a1f54f80f260000b68aa11963e51fa8fe47db16e1de8faa2d216a3c940000603e21f00fb22d5792000089038e0e38cd62783e61f50fb82d665c33204448963941c618087206633e21f48fd47db3b316bde460002240e3838e33589e0f8c22244b1ca23a4cc6767791000089038e3020cd47cc3e2,
0x4fac7d27a180005b45508cb0b70f887d83e69de8faa05d7a10000aa11960311538a9855216abd040002823c09e704f80097a000005b42de16e1f48fac7d802fbcf000113c3b31e44ee479e3c509f0010f2d000112071c1c719ac4f07cc3e3088912c728d133333ca00002da2a80cc8b511961f319707186023e21f28fa47ea,
0x47dcf530000e3a27888c44f22985b688f440a2247148951ca3d440001c7225999c2d68887a7800089038e30244f0894f4e000112071c60419abd340005508cb1d9cf807c43ec01885a6f480004658fb07cd0310b65e8e00016d0b78f807cd16e0b500c6f460000b685bc2dc1690b59490f440000b6a32c7c016e1f60faa05c,
0x513c8a61f00b6ccce3e61f22100b5e0b71990cd865a8344478e50714f5c000181249487440d0e55eb60001c7492914c2db1c50e5072438c088980deb20001c7492906888f0890e50c16f5800044f05b6aba5610cddeac00016da068b445a82d602f5eaa0008cb0b6d0345ae7aa000038f13c1f01fac7e07663c51e787cc16d,
0x40002db2258458666f900000b6c89660b7c780005b644b5a284587283ee7c5000017411443a2231552ab005e182c22c8951c3bdac00038e8f80e286663942ffbda00003e016a15289e05a419717f84f43881f13d840006040e38cd227844b5a20b6cccc5af1c5bd800008e00b823bc7cef5f0000e38c0833489e21d10f088c,
0x4f887c03ec1f547cc7ea3fb1f48aa679f8008000c0838e19a071dff4000925182c7e2ff900018107e24487fa80007e244b7f9800072aff10001d98efd13c13ebfac000b5f5b2adb96f43eb7f500005b6fe60000b6c8961161c40e18bf8600088be7c0002db2258458658f9e0000b6c8961162d73e580002db2258cc87def95,
0x4f3c76602f0b5602c0008f80cd0b548412d420bc1705a62d216b8179015000071c88b01300020e9082449808800249460b1c740400006021f815407d03322d4197232c7c03e21f60f9a7d53ed8e307dcb761f20f887c113c8058001a0cd0a68f344da365ad8030000c165501991688b485a62d43478b5465c6908e322787cd,
0x506483a41f2148cac44941220b0b5f13c1f080201730230001e40efe00813dc0880003f01f41978cce16b1f21f816ecb7a1f123bd20eb691f71e407c1020000226cfc04480e538d203a0008f80cd0b5432c1970cc86605ae19b40700011f019a46585a45a380d800227879e13f1d98f027783c8405c0000603e51f48fc8553,
0x606a00000313b800877d13cc0c00003342d5206906483a41f214904882c42220d505e82789e02e605e00019d0cd10347c041220b0b485ac19602f605a0008f80cd0b543301960cb8efa0bc55340ac00060005d154071465a1f2465838e4492d7a0d505e33013e13c817032f81500001748322d320bc66302800047c066881a,
0x4fe454a3ed8b485b805e02e41480005503e01f10f947d23ec1fa8fec5533ed8b760a20002a81f00f887723e681705ab04f00047c06685aa41d20f90a477241396b81783322d6c1280005500301f48fac7d82a99f6c5a427d3b9c12400033a19a2068f805a22d782f608c0000301dc44fa2dc3e50b560820003c81e784f8009,
0x40c42d583a000119c1cb83480001748322d1347c65b06700002e90645a9198c1940000ba05c209cb503338310000aa00603e51f58fd47f82a989f00ba7810010b5e0bc0002a81f00f887ca3e91f60fd47f62a99f6c0bc05d3b90b505ad0540001540f807c43e51f48fb07ea3fb154cfb627c02f01744fc2d582980000c07ea,
0x611a0008cb1546118000196465866833242216bc0b87c119c0cc016ea9051b0b505b884c3ed817e1160003000e28cb43e48cb0b644fe32d84380005bc2d216c09fc5b855284100007e05501f40f90f823e68cb2d7c7c0b651f12da56fa3ee16ec1f40006082a80cd0b5439240d2078cc47c18cb11196dc3325b4adf416e330,
0x61300002221f007d460633016b066c05c3b8c4f0f943903ed8b505b90970001f005a913c3ea9f34fb67d83e242580007663c3c25400027f89e1d9a12800019ac7c0c143878498000b543342a8213105b0920001540fe67d284880006685502d5211104b0900001f480c42dc16a4658fb6cc63eb423800119616e0b485a8549,
0x47143922ffc2880003881c30e3872438a1cb0e307210a100047c07dc1c633398296b08880b6c2800011f033319907e060a1f7427c00044833247c0c143ee84f00006691f03320fa4c1509d00013c09dc4f827a13ca13800016e0b605a42de16a0b5a1360003bf1e7e1340003ea9f34fb713c3e01f60f3c7c484c8000f3c77f,
0x40004f827713c18d50b000009e49dc2d42a4c2bc00113c0041df8f1627b857000227827b2a4c2b400027f89e1dca1580003b91e4e1560003c81dc61540008cb1548f807e416a1f800c405c3fc1f6215200016f1f345a80093ed818e1500002a81fe8fb70a70001e80f030a6000181071c3341f4197a1460009250e1871c388,
0x50350c000016a8aa0334422a09217e0002a81fd0fab0be0001da8f170bd0000a08ee07863bc00161780003c89dc21760003c31d9e1740008cb1f48fb67ca2a6c2e00005503f59f2a16e00027c13b89e07733bd800e16c0004fbc4f00107803b8c2d400027f89e002216600014109f04f09f6859000050427e13d09f04f10b1,
0x4f020081f21f2800a7d686600006685aa2a821410630ca00046585a47db16e01705a87f23f5432400079c3bec3200005503ec1fe618e0002a81f00fc30c60001f6caa03353ea9f909dc2792a41f3618a00016f0b705a42d452843100005503f91f4e18600019a16a8aa081e41fc3080005503e21f961820002a80cd0b5483b,
0x40007eb3fd845072c60c302044962a89e30317f0bfc60a3000e2915e60286b000066b1f03050e2e1aa00019ac7c0c1438986a000066b1f03050e361a60003cc1de61a40002d50cd0aa083442ac3440005503ed1fee1a000014109e0ef80053c5433c00079d3be433400065a16a1698fec7db8cb1fa8a9838a300154c660062,
0x4fb70e20000b700c02de3ed9f04f9454d8708000aa07f63ebc3800005503f51f2e1be0003ec0020faa7cd3ed9f10f8113c3fc1f904f30de0004658fb67cd16a0174fab0dd0001540f827e086e000249438e58a97f61b60003cf9dcc50400986d0000c151f01c78cde1b20002a80cd0b54853419436000060a8f80e3c6730d7,
0x471c60419a8e290f113d30543b00007d53e016bcee282f4121f362787ca3ed82f0fb07c48758000aa11963e91fa8aa67db02f9f58ecd0ea00044f04f27903c09dc0ef90e700044f04f82783bf89f8f0200487300022787663b81e28f3c7903bc43940011f019a98061c80008cb1f04fb67d53e681761c600016e0b78f82063,
0x4fe47ea16e1de8f8805d3eac3cc0005508cb1548fac7ea3e91f60f887f216e1f280bb0f2000154232c7c03f91f58fa47d816e1de4fb676602e1fa8f950f10000b78fc07da3fd0b700bf0f000001805bc7c016e0170f9a7d4525c3bc0005508cb0b70fb077202e9f28f9a7d48770000aa119616e15480c42d82a7292a1da000,
0x4f800083ea9f6c4fc27813dc3e400055089e1f34fb627816e1f60fa87c000409f8f9477213dc3e000055089e0174ee47cd16a1f544f70f700001805bc7c116e0b50a907db02ec3d800055089e0fb4f807c43ed9d9d6dcb765bd1f60f210f5000154232c7ca3e91548f887f23e01fa8fac7d887a0000aa11963e51f58fb07d2,
0x4aa119616e1de8f9a7d83e20174fab0ff0000b785b87d202f9f60fad0fe00015407cc7db8cb13d0cb838c3010b70f947ea2a41fc84fc7d23e21f00b507d51991dea1fa0002a84658ef47d516e0b505a47ca3ed9fa8fe50fc000154232c7db3e69f285b87d83b901761f600016f0b700be7ea3ec43e800113c3fc1f605a87cd,
0x4b5c33205cc42c0000ba419209cb5033388500023e060019a16a871481a41f19687c882716b15304fc5ae1960cc065c332884800232c2d92d70cb62100001f80fa113683a6f8b7942d63e42262d7c7d84460e3c40c0002de3e0018c5b87cd16a44080002de16e0b485aca48880800232c7c03ea8170fb07d63e90b72200000,
0x46645a82d3071e23a0002ff1808c103342d50e207183923339f047cd19616982dc6645a889e11196f484c1f113ce2340003000e28cb43e416b0cc0b4c54c89ec4640006021c619707cc2d319916a0a9b11800047c06685aa1960cc81783362d2c4340011f019a16aa32c2d92d70cc81785ad88600023e03342d520e907c852,
0x4fa47db8a30000aa089b455a0e9c76e47725b8fc39513b0001541772bd05ea2f2088e7cd3ea9f94ff27e68cb1f062740002a81f98fa5196169017e27200044da0e8f821ca71a44980006586f285ad1a41ca1f1c4900005fe3001808c103342d50e2071438c1c9226d07c6676f8b7956d416b3e09f848983e68cb0b4c16e330,
0x45ac5ae8b5800232c3342d50ce05a432d16e02f0b5b16a0001e1888b16800018122784481c7458400124a89e112c71e7813b39dfc4f827e004456400124a302c56000124a89e112c0102791c7c55800060a8f8198e2aa000925182e2a800027c13b89e0c538a680022787903bc1e2801079e8a60000aa113c3c81df05a654c,
0x4f8079f16cc5ec00113c3ce8fc0cce0083ed9824fb038f13c91162ec000225111104c1c6223072a2e40008cb1f6cfb07c03e20b705a455202e45c40011963ed9f60f8877f3b58b705a42d82a9c5bc00113c3b889f8cce00813e17f0fb66063ec0cd0b543861c80cd86707c03e20fbcefe5a213dc5b800119619c0b4865a2dc,
0x632000092547c0cce38e19a463800113c13d8b70aa405d16a93d631000089e1df401027c3bf461c00113c13f00204f87db3ec1f00f882d38c280007e06672250e3c8881c62231122302000225111104a7d30e3c5fc0011963fc1e7c0ba54816bc5f80011963ed9e045bb17d0001540fb07c03e209e49dc2d38be000232c7d8,
0x46580bc2d416ba3340008f80cd066c33841620c86580bc2d4c6640011f019a16a866c82419602f0b5c5a78cc0000b605aa3e21688b585a4685c65c0005501f8199cfb43342d50fa1ba8767224a06e32c0002a80fc0cce3342d50fa07dc4491f51f51b9cb9f8c9000249513c13f199c89400813e1dfcfb07db13c9dac5b838e,
0x4670dd43f0112438f1a200047c071e81e42020d4b4b1a00000fc0cce44a3ed0e3dba87e4222112233e0001f8199c89438f3f211108901c68cf0000f3a3f0333b7c5ba84458ce80001746562d111247c232d8ce00022786560041f686685aa19b0ce0b4444940d0f8506a5ac2d20cb23360008f80cd0b543362d12090b585a4,
0x47e06672ff1dc87d0af608997f0c0060222487150363e21f20f80f991b500044f0f223f03339128bfc00813e8cd07d038f19b0ce0fb07db3e01f108931b00001e447e06671f43794fc04490e28f887c83e0422c6b800113c32b002066844940d0f841731a8000492a3e06672ffc69400113c3c88fc0cce0083bf9f6871e336,
0x50643e12d216b8b451be00044f0cc466713e1dc89e433457b044c7143923000cd86704490e385ac7c83ec1f08cc105e6078de800249513c3c889f87e06672250024fb64493e0071a3760009250fc0cce5fe3b90fa15ec1132fe1800c04d6422487150368d21f20f80f8b1ba0004658ee42dc3e01f34fb07c402fc6d800124a,
0x64945501f8199c8945fe3b9111071e4480b5871a3960008cb0fc0cce44a3b9111071e7db22405b63940002a80cd0b5489b455b785be2de56f6912568a16d8e3000232c3f0333912888833419b0ce0892dce5a29688b485a841202f06631c400047c066881a42020d4b471bf00047c0ee26563c69e6466833619c112504882c,
0x400124a89e1e44efa3f08ea00007e03e844db7c5bca7da22311302d61c741d0f916bf1d20001988cac65832d1970cbc6640b81e787d0df33ed05ad1cc3e21f20f996fa3ee474c74400124a33397f8ee4af6582044cbf86003011f682d61c58e8000232c791225111066889b4558cd8670de16f8b795bda7da22485b639e000,
0x4f226672248718fb67738f4000227833432c1968bfc3881c5180066c3381f10f90fb632e1981f00b480bc2d71698b531e300044f0ee266757b2bf82268db417a38cfb68243e002f0b5e7ca3049f10fb016b8f0800249513c19a199c8921c63b99f063b200030244f0ee277c19ac75c00124a89e0fc63ac0001f8872871f1d5,
0x48921c705e344465f1fe00047c066866757f044c66c4490e385acb445a419602f0b500b73bd1824fa91fd0000ce866833619c207906432c05cc7e40011963b90b705b0a4a03132e63de0000301f6cf887cd169c7b80011f019a0cd8670827417a0d507683f40d82e23d80008f80cd066c33841aa0fc1705a58f4800249513c,
0x627838e924800249513c3b3c92000124a3b3982071f247000359471f23500035e471f23200015407e07673f21128cce7cc1c79111b8c1c6917000249513c3c8c8a40004482251f2c38f2200004658f807813ed0b485b92190000b785b82d251bc8540011963b39f00f887d83ed0b4e42800089e00209e44f413dc8180000ba,
0x4c0060219c35808926676f8b79438eb762d7168865b25b00047c0aa076619a16a866c33840d2100b5cd0792d000249513c2248718f8325300044f0eccd786b235d5ada60792700005bc7d53e00b700c724d000492a2787d53e01f6dada7d813ec92c0003f03c30fa08926676f287141723e21f20f80b5eaba422c92800124a,
0x4c0060219c1130ccedf16f29f50b5e0b70e3a07904883242221316d416b1f31820658a903b91f6ca902dc1991f34fc326c000492a2784493eac9a800038f224999c38e16b2d782dcc127cc931800249513c224871cb5c0bc199c97800033a19a0cd867032c548c9700011961f81e406685aa1f4197871038a1c60e491365fe,
0x10004658fa85af05ba0910648443b90b70f9a062198c9b400119619a16a871038a1c60e491365fe]

def bankw : List Nat := bankw_0

noncomputable def bank : List (List Nat) := decodeF (unpack 13 bankw)

def pick (b : Nat) (ys : List (List Nat)) : List (List Nat) :=
  match ys with
  | [] => []
  | y :: zs => Bool.rec (pick (Nat.shiftRight b 1) zs) (y :: pick (Nat.shiftRight b 1) zs) (Nat.beq (Nat.land b 1) 1)

noncomputable def c_B1 : List (List Nat) := pick 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff bank

noncomputable def c_B2 : List (List Nat) := pick 0x3fffffffffffffffffffffffdffffffdbbfffffebffff7eff7feffbcbfffffffffffffffffffffffffffffffdfff7ffefebffffffffffffbf3ff1f5f9ffff3fffc3fffbffeffffffffffffffffbfffffdfffffffffffffbff3ffc5fafffffffffbfffffeffffffffff7ffff7ffffb3ffffffbefffff7bbff7ffffffffffffffffffffffffffeffffffffffffbbfeffffffffffffffb9fffffffffffffffffffffffffffffffffefffffffffffffffffff7ffffffefdeffeffffffffffffffffdffffffffffffffffffddfffffff7fffffffd7fff7f7effffcf7cfffb7ffffffffffffffffffffffffffffbfff7fdfefffdcdefdfdf3ffffffffffffffffffffffffffffffffffffffffffffffdfeffdfffeffffffeef7ffffdffdffffff7fefffffffffbfffffffffffffffffffffffffffffdfffffffffffffffbfffffff7fffffffffff bank

noncomputable def c_B3 : List (List Nat) := pick 0x7ffffffffffffffffffffffffffffffffffffffffffffbfffbff7bffffff7efffeff5ffff7f19abff37ebffff3e001feffbca0fffffffffffffffffffeefbfdefa51d84370cca63c61ffffffffdbf3ff1f5f8ffff3fffc1ffd87eefffff7ffff8fffffbffefedffc7f7effffffaef3ffc1faffbf7ffffbfffff6fefffbffff707f77efe1b3ffffffb6fffff7bbff7fffffffffdf7ffffffffffffffeffffffffffff33feffffdfffffdbfbb9feffffffbf6dbffffff3bfdfffffefffdeffffadfffffbfffffff7ffffffefdeffe7fffbffffffb7fffdfc00007fff7bffffffd9ef7fbbf7fb658f7d7f377d7edfdfcb7cfffb7d7fdbffb47fffffffffffdffffbdbff77fdfef7fdcdefcfdf3ffffffffffffffffffffffffffffffffffffffffff7ff7dfeff9fffefffeffeed7fffd9ef57fffff7beddffbf77fafff5fff95f7ee7fb9feffffd7ffffdfbfeffdffffffffbfffffff7ffffdffffff bank

noncomputable def c_B4 : List (List Nat) := pick 0x3fffffffffffff6dbffbf3ffffffffbffff5ffffefa9fdfffffffffffd2bf8bb272bfdff57efbfebf5fffd7f19abf7366abfbf3e001febfbc80fdbffbdffffffefefffeefbfdafa51d84330cca63c61fffbff7fdbf3ff1f1f8ffff1fffc1ffd87eefffff7ffff8fffffbffefedffc7f7effffffaef3e1c1faffbf7ffffbfffff6fefffbffff707577efe1b33fffffb6fffff7bbff7ffffffffddf7ffdfffb7fbffffcffffffffffff33fefeffcfffffdbbbb9feefffffbd6dbffffff3bfdfffffcfffdefbffadfffffbfffefff3ffffffafdeffe7fffbffffffb7dffdfc00007fff7bffffffd9ef7ebbf6f9658f7d5f273d7edfdbc37cf7fb7d7bdbffb47ffbffffffffdffffbdbff77fdfef7edcdefcfdf3ffffeffefffff7fefffffffffefffff7fffffebfff7f175feff9ffd8ff7effeed7fffd9ef57fffff7beddbfaf77fafff5e3395e7ee7fb9feffffd7ffffdf3feffdffffffffbfffffff7ffffdffffff bank

noncomputable def c_B5 : List (List Nat) := pick 0xffffffffffffffdb8fffff6c33f96d27fbc3f7ff7f2fbffff5ffffeba8b5fffffffffffd0bf8bb010bedfb17efbaebf5fffc7f19abd7366abfbf3e000e6bfbc80fdbdf9d777f776767efeefbfd27a50d84330cca63c61fffbff7fdbf1bf0f1b8ffff0bffc1ffd87e6dfff75ffff8ff3ffbffe7edffc7f7edff7f7aef3e1c1eaffbe7ffe3bfffff6fefffbffff703437efe1333fffffb6fffff7bbff7fddbefffdd77fe5bff173bbef8cf7b3fb1fbebd33fef2ffcffbffd9bba9feefffffbc6dbf9ffdf3af9f5dffcff4defbffadfffffbfffefbf3fff7fbafdeffe7effbefffffb3dffdfc00003deb3bffffffd98f7eb9f6f961897d5f273d7edfdbc37cf7fb7d7bdbffb47ffbfffffffcdffffbdbf3167dfcf0edcdefcfdf3ffdfe7debdfef5ce773f9ddb1abff7f3fdf7faafff7f155de7f9fdd8de7effeed7f7f99ef17dffff7b6d5afaf77faf7f5e1395e5ae7fb8fedf5fd7febfdf3feffdffff7ff73bffffff7fffedffffff bank

noncomputable def c_B6 : List (List Nat) := pick 0xffffffffffdcd7cef7dffebfdb8fffff4c33f94c26c3c3f7ff7f0fbffff5ffffea20b5f7fffffff7bd03c8ba010bedfb17efbaebf5fffc7f19abd73662bfbd3e000e6bf3080fdbdf9d777f776767efeefbfd27850d84330cca63c61fffbef6fdbf1bf0d1b8ffff0bffc1ffd87e6dfff34fb3b8ff3ffaffe7edbfc7f7edff3f7aef3e1c1eafe3c7ffe3bfffff6fefffbfffb703037efe1312fffffb6fffff7bbff7fddbefffdd77fe5bff173bbe78cf293fb1fbebd33feb2f7c8fbffd9bba9feeffeffbc6dbf9ffdf3af9f5d7fcff4d6fbffadffffdbeffefbf3ffe7f9addeffe3ef7bcfffefb3d7fdfc00003d6b3b4ff667d98f7eb972f961897d5727313edfdbc37cf7fb7d7bdbffb47ffbfff7fffcdffffbdbf3167dfcf0e5cdee4fdf3ffcfe7debcfef5ce773f9dda1abff7f1fdb7faabde7b155d65f9dd58de6effecd7d7f99eb17dfdff7b6d5afaf77dab7f5e1395e5ae7fb8fedf4fd7febdcf3feffdfbff7ff73bdfffff5fffedffffff bank

noncomputable def c_B7 : List (List Nat) := pick 0x3ffffffff707bd3d10fd0d6ced79afe39db89dd6f4c33f94826c3c3d1ff7f0fbffbf5ffffaa20b1f7fffffff7b903c83a010becfa17efba8bf5ffe87719abd71662bfbd3a00066a30000003df9d777f776767efceebf427850d84330cca63c61fffbe76f9bf1bf0d1a8fff20bffc1ffd87e6dff720fa3b8eb3ff2ffe0cdbfc7f7edff377aef3e1c1eafe0007803bdfe8767cfffbfffb703007eee13120ffffb6fffff783ff7fddbefffdd77fe5bff173bbe78cf293ab1f9a3d33feb2f7c8dbdfd993a9feeffc7f3c69bf8ffdf3af8f5d7bcff4d6fbe7adffffdbef7efbf3ff67f98ddebfe3eb3bcdffefb3d7fd7c00003d49220ff60698086481421801817d4707203edfdbc37c77fb7d7bdbffb47ffb7ff7fffcdfedfbdbf3165dfcf0e1c9ea4fdb3fecfe7debceef5ce771f9dda1abff7e1fda7faa9de7b154d25d89d58de2a742cd7d7f19eb175fdff7b6d1afaf77da27e1e0395e4ae6fb8fe9f4f57febccf2feffdf9ff17f73bdfdfff5fffedffffff bank

noncomputable def c_B8 : List (List Nat) := pick 0x3ffc01401fff707bd3910fd0d6ced7988630db09c5694c33f9082683c0403f770fbffbf5fff20a0091f7fffffff7b803c03a0102447804000082e1c8a80511aa921402b7bd3a00066830000002df9d777f776767efce6bf407850d841304ca63c00fffbe76f9bf03f0d000fff20b7fc1ffd87e6dff700f83b0290110f020c13f8787edff237ac0340806800000780110f0000787ffbffd9703007eee001207821b6fffff783ff7fddb6bffdd73fe19ff171b9e78c5093ab198a150000204000030611820922810c3e3c69af8e6de3af8f5d7bcff0d6fbe7adfffddbcf7e7bf1ff67f98ddebfe3eb3bcdffefb3d7fd7c00003549220ee6028808648142080080000000001c17d3c33c57503d7bdbfdb47ffb7ff7fffcdfedfbdbf3165dfcf0e1c9ea4fdb3fecfe7debceef4c6731d8cd212bfd7a1f887faa9d87a1141059895585c2a74240000418000000100080400280400027c060394e0262fb8fe9f4f57fe3cc70f6ff9f9ef16f73bdfdfff5fffedffffff bank

noncomputable def c_B9 : List (List Nat) := pick 0x1fffffffffffffffffffffffffffffffffffffffffdad001400f0d100382810b100484809084309a00c140480001000003c0402b17029ff3f5fff20a00802010424027b80000020000046804000082c1c8a80501aa00000002bc3a00066820000002df9d777f776767efce621406050d841104ca630000000000000003f0d000fff20807c1ffd87869bf700f83b0290110f020013f8306e91f233ac034080680000078000000000780cf8fc11103001aa2001207820000fff7301d73fd426bffdd71fa017717101a38c5091ab198a150000204000030611020922810c1e386989866ce3ab8b597bcfb05088a000163d80ce1c30619305588dd68fa242398d5dafb2d6d95c00003108200820020808208102080080000000000c07d0c31c46503979db95942ffb6f17fffcc288001be01655f8802188c24f5a3c6cde75eb8cef4c673198cd0122696a1d0012289587a1141059095585c2a74240000418000000100080400280400024c040394202223187a850f143e1c01080010f827123433c7cddd1e3fededfe4f bank

noncomputable def c_B10 : List (List Nat) := pick 0x3fffffffffffffffff5eb77f7e7ffff7bfff7dffe7c0dfdf7fd4dadafeca900100030d100380810b100484808080201200c000480001000001c0002b13029fe375f7f20a008020004240023800000200000068000000808108280401aa00000002bc3a00000000000000169d7777772767cecc620000050d801104c2000000000000000001d0d000bf000803c1ffc078091330078200010110f0200015830409030318c034080280000000000000000780ca0e0011000002a0000007800000fd97301453fd426bfedd71f8015505101020c4001a118081000002000000204010208028104063869808448e2ab0b4853cfb010800000063c00c6041061930158854486200019850cac32d6d85c0000110820080002000020810000000000000000040600c21c06501959da94142fbb6917a3fc8200001bc0121538802180824e4a3c408874ab08cd0c673198cd0020206a1500022815030014005800148000854200000400000000100000400080400004c040384202223186a8506143e0400000000e025021433c7c18c0229e1acfe47 bank

noncomputable def c_B11 : List (List Nat) := pick 0x1fffffffc0c1b8595b2ab594f65a97134404f033bc9b1dc82240d38f48005212fe0290000003081002008000000480800080200000800048000100000180002812029bc175f5d0020080000000000020000000000000480000008080080800010000000000001000000000000000169c7657772727ce8c0000000109001000820000000000000000001080008b00080001f0c058090320040200010100f0200010000409030300c0340802800000000000000000004002001000000280000007800000780200000009426bfedd30f801550510102044001801008000000200000020001000802010000382180004882090a484047200080000000100004001000100110044484000010800004209000500000010820080000000020010000000000000000040600c00c06400059028014219169108324020000004002050000008000000a00008830a3088d0c263190cd002000421000020015000004005800000000800200000400000000100000400080400000004018400022000408400040800000000000004000000040180020080001c47 bank

def c_S0_0 : List Nat := [
0x40006b822119787d06041c716a866855016d13d8500a0a4571ba80006b622019707cc6021c616a066454e16c13d04fca094569ba00006b421f19687c86001c5169866054c16b13c84f8a084561b980006b221e19607c45fe1c4169065c54a16a13c04f4a074559b7c0006b021d19587c05fc1c3168865854816913b84f0a06,
0x400093b50a1bb141800049a284cdd2a0c00024cd4246e7506000125aa11372a8300009295081c7d416000362a83ce3ca0b000113d41c71d5058000392a0d37ea82c000eda5061b80dbc4703709bf89d66e23901c10ab46e33909c28b8c6e43911c40c6c6e53919c58d3472438e1b7cdcc6e83751bacdda00097fa82d15e6eb,
0x5416a0f0004a95c9ca2337e28300009625111bed4180004b02884df4a0c000257d4406f950600012b8a1f37c283000095b50f1bdd4180004aa2874deca0c000254d4386f5506000129ea1b37a283000094c50d1bcd4180004a42864de4a0c00025094306f15060001282a17378283000093f50b1bbd41800049e2854ddca0c,
0x4e0a97447c1c84e1870b4c4a454e44712388a68127872338c1c5c0012a55128014d706983fd89cc48aa06508286141a00013c19587c05fc1c3168865854816913b8d60a243e7804540e469234119c8cc73d49e9c5d34271839e2458e2298a3891ce91f270b4ba9c30e708df382a584e0c7364661bfd2a47003901c84e44723,
0x53ba4f751580305742b3248120c0009ae23b0c485f62f1174805803c0263ef9c04e066ff46580009dc27927832c1970cc0668154d45400c16e8b709ba00026f26c00987df3809c0cdfe8cb00013b84f24f03cf28a4e36a2500019a545071a51280007e6a2738ca89400016f51328908caa234a8a32ce006ff4b02378e40706,
0x44f255016d181071c3342d50fa0cbca31362a22c50ca1b000110d460a2d3e5289400065632c045c7e2a2f505251cfa88ca515804941600013c95405b46041c70cd0b543e832f113545c7ce0082030f9a7cc3e59f24f90a255140000cac65808b99787e2a2d0068c9864a3240001550aa05483cf95299c8a2c236a6ad104000,
0x47c42da3020e386683f013c8fa0b54a362b0270510c00054a96ad46a7dd4a49f614160009250fc0ccc44d51a2518fba7dc4d526a4e440008f818287283f01f71998cc86c351980283c81e332f273d1147bb3daa8c544ea2500009e4aa03e01f10b68c0838e19a0fc0b543ee1f428c934c7de50528b9194a2b0092895460000,
0x47243ec1f81af0d805ad332a8ec0227d83eb9f58faa7d33e91f79472a0f505a8940006b035c1b094747de4d19f4544aa0b0001acd47200a3e39efcf707b23d69ea4f4ca2751280007c03e232ca8e001a825412208c01096f3bc1dc8eda7693b31c24e1c7210004658aa05481960b54a945a551b9f09462a325128000aa03e0,
0x54148ca515804946000013c95406582da3020e387d033435c197947c009428213ce287863c51e3cf2a79c39100023e0386305180466aa3d00403801be0b52c4a8d510c77b3baa829194a2b0091c38e4272037fa32d46000013c95406582da3020e387d06b832f20c8668a3c4a29f74fb699f4cb9c88ef87214b9800232c608,
0x400a2674011f747ec5e82e69e1c28612850aa83400124a360180c7e0dbe0e30e35486009428a14109e7143c59e40f2c79d39100023e0386305180c66aa4251f28fd48000013c95407c032c1f10b68c0838e1f40cd14826c6446117543600035ca90146c8a73e528940002792a80f807c42da3020e387d033432fa8fd384a3c,
0x471ea4835200144b6802509a8340006c00e32200896a47369801453a8023ee9078be0621510283400124a3602c0d6423f06e9392c38c11352300242a014f0939e30be05cb45ea7253908883cf1e5cf22714000492870c605522800cc005d413f896cd786a4002a009432a1350680002286c06b6360038cb0a08b112d4886ac,
0x5426a0d505a9000006b03c8912838c44846738fc88ca4b0058928ffe7fb3ff1ff4ff869b4d2269534ea3a5182839472a105200000d6044a224233888c1cb5250010cec6775130001bc2b6b0b823d14922c751492d40009de4e991b475638b1c317c4b985c44e3271538688701ca3294560123809bfd1967df00009e49dc607,
0x40182bd157925c8fa70337fa32d3a8a4d46528ac02400013c93b89e077c002a9380182bc158125c8fc0004ea930403404046528ac0247013819bfd1967df00009e49dc4f03be1e4549a6c00028a09000a1a5068000d781c63f2111d49800b14609ec4e626312b9b20d786b83561a9000a7d952528e9460a0e50e2865430a15,
0x438c888333a94c01627b13a09cc4c625735e1ae0d586a40029f65460a0e50ca86142aa13506a82c0006c33c0112838c44822307294a400a3fb9fe4ff07f63fa801111299a4cda67533c99f513a8980003e01f10fc0cce16a0b62944c908890e00001b8c8db1f4a9400182c916428ac02470337fa32c00027927713c18eea4f,
0x496800013c93b8f1679f001a95858ea2925a80013bc9d32368d4c66832e01ca3294560123809bfd1967df2b0a6f0b149bd2ac221537400013c93b866a5ad52a8040f887c33e11f04f807dc51428940011f035f1958cb060a1ca1120ccc66452a1ab400a4574009950fb840f4cfa6a542aa0d00047c0d8660a1ca2d602da3ee,
0x51f084142285b54b8677444883c0008f41f4a96cc148870ba000113438f52d213d48200938a2914e447213901bfd19600013c95407c03861960f885b460a1ca0e407d038a1c60e4871ca592e684acf3200092518250f07c41c9a9600142433fb9fe0d2ca270000f807c49091f81980cc43e842a8f907cc17152b8b6d49e4dc,
0x541aa195200000d6044a420a338fc87e03bfb8d14bea4a52600154ba9a851d1af541aa195200000d6044a4671f90fc077f71a11214bc00b13e9f644dc25d128892c48a6be4619ad4d526a134e9a61460a0e505a86542ea1450928454200003619128fc077f71a112038ea5d3ee10d044267833e80023e06be3050e508908f4,
0x4d8644a22423bc38c4465df2990d88005144a004d8ca1b5068000d7ce3b42091254c66373e706ad44a000333a3390e83f15311f7533e7cd51280024946c022519954c22c725a80014529d324f277849826e01700e5194a2b0091c04dfe8cb3ef9a74d6aa1750880004f24ee0e391154c06c50028a25002a5e35ea6a5474a1b,
0x46680bc1980cb86645ad53400250b085542a214c01077d3871c50f4072245d00023e03861961828c123341c702e466032e1990e48b5ea6722918ccd2e1aa12428400006c30b691247de1c540da9988bc677531885535200036185b48923ef420a9940167ff3ff1ff4ff80051401af04f49a44d2a69d460a0e51ca835432000,
0x4a6021f11c081c10a09005180000c02d55b72da56fa3ed5360024fe47f13f81fbcfdc9844c2a61d3100001cb0e18bfc60b1ca0e3822ea6b004033817e5772b51fa000033a1960cd066c3382d220910580bd53500254b085f42ea1710b60bb38a1e80e440008f80e18c146091c721e15283395348020ef877638700023e032c,
0x51b01cb538a9290048004d426a9474a400001ac08908ce0e5a9c001629a14e9f644f6273131895cda68c235e1ae0d586a45182839416a2050ca86142aa130001b0c89079d725a2ac88c1c553780242fa16c0b5865c32460e30198900003961c30e50f2089f44ca2b471c7f8088a9b8c428870c7000115438f5368004a7254a,
0x4e0e7093901bfd19600013c95400107c43e01f34faa7db16aa9d00167d914489744a224b122a9811866c53549a84d3a6985182839416a1b50a2849422a1000009e50824ee36191188941c7539969d10a103000211066aa7200589590048003ff9fecffc7fd3fe1a8d3489a54d3a6a1354a3a5182839472a125200000d60448,
0x4a9aa7702a001c9d87e23f20004a3675f1808034e0e708384800232c55016d1f00fb02d42a40170a945522a629d801a7613ae801c0f62f70368bb80c451d28514249f84fb45a9c20e120008cb15405b47cd3ea9f6c5a854802ea9d40004a323b0c245d200d17b8bb8a3c50a27e13bc00274f27813b0e9c0580290058064701,
0x4a344f03b080054f095f3839c20e406ff46580004f22da2771f90f887d83fc1f345a854802e1530aa6a7900012114ac064043829800e52f2a71408fc47e53f20078e027083901bfd1967df00009e45b44ee3f21fe0f9a2d42a41530a9c06353c014c00e4ec3f10004a3675e3aa8c00e0e70800046585b47c03ec0b50a9005c,
0x54f800c408a03d01c0074ae1d70ea67505158048e067083901bfd19600013c8b689dc2d42a4a9ec002a78278a5685cea7653ca9dd4ea7074f78d54b149bd53a0cc001c7702ad82c0edc76f52a9db4ed870f3909c80dfe8cb2ac22153749e346528ac0247df00009e4aa02da2771f9066a7cd3ea9f6ca90a7a00381e40f0057,
0x42e065e32e1968cac65833119907e2a7e3e7004001444b11b2895450a2700005c16fadf31f419787c43e41f30f80cb865a32b19607d86621f71990f3ca7d23a8aac0002e9514937801aa2c1808c005ce54b28c93bc0024e83f102880ec05702880580987013839c24e406ff4659f7c0002792a813b8f887c03ec1fe0a902d3,
0x5506a81001aa00e26714000492910289544ca2b466a7cd2fe1808c0c1100892a080121390c985a82d25da314981cc047f13f6a2713760001cb220512a8994568cd4f9a5fc3030e3022ea81001974cfe013400004511026020890e3550046036419f052243f50e0000d8644b0e285accceb6f44fa9fc0207ce3e5a8a144a000,
0x416070f3909c80dfe8cb00009e49dc81a3e08cd550e00a3de1ed8020a7e513a8954500000b80fa0cbc3e21f20f987c065c32d1958cb06643330fb8cc4a8621aa9240207c510a9f0d450a2500021042e065e32e1968cac658331226d1e83ef5428558bf0a454440ecc00124a44798155085c73d0849400124a40d21d0c16395,
0x4b505a62d602f55160af0041fa4ab67e73f40008ada96a3bd1dd067c70d38700023e081a19a209cb440b82d216a5514a6806983e81f00f72bc967c00470d00047c108233441782e0b5a0bc54480386f637a1b18d806c45b72ce165c0005b03f09e1cb5483a41f2148b440b954400386607702ac156d4aa8853b79db8eda76c,
0x41c80c3056000017482741aa06865aa8e53400386f637a08984481e83651b183b0b6e5b62cd9670b2c8ba38780023e07e519a16a907483e4291688172a8d0070cd8ee05612ada9553788853b79db8eda76c0581c3ce4272037fa32c0002792771f1503433554600201967eb3f49fa8ae47e73f400006747cd19a209cb445a4,
0x40011f04208cd0b54827417a07906432c19b02f15260022cf95801f00b500002e908281e05e0cbd5240022c495e41be0d300002e905e83205e0cc552200e3be9de8ef27783bb80214d070e38780023e03342d50cb066c0bc1990cb8660a90004a1550a88534291c50e440008f80e5071c3901c9182866ea8f0011634ae4557,
0x40003f01f30fa07d83e41f10f807dc3ea54c001541a0000e5071038ca97002289800016a0b605c152ca6b3f6800cc165c11e30e253069823899c5000124a4208e5071c87540d2268c16a9500402e815e0ae056958cab6a9338700023e084119a16a904e82f40d207906432c3e20cd95280022c495b01c00c65482a4952270d,
0x40001c570faea554469f50880017441cb5509a7942200070c871d54069d50880017461c754f9a714220000e2b865746a9e34ca840000e150e3aa74d30a100002e7c38ea9c34ba8400001c570aae7d5360105140000cc466432b1960cbc65c32d1998cc0a9a005a83946000021e112087c44c220112888c44421d2a64014a27,
0x5764aaf356a854000e280e2aab8d58a150002ec838aaad355a850000bb00e5aab0d54a14000389c38eaab354a850000bb10e3aaa8d50a140000715c4ebb15549a9d4260005d5872d5506a6509800038ee205d52a9cd4aa13000388038aaa6352284c000baa0e2aa94d44a12000387c38eaa4350a848000ba90e3aa8cd40a12,
0x4000e2e0e3aee15766b950c0001c5c1c555d1ae14300005dc07155726b750b800176c1cb55c1ad942e000716871d56e6b550b800176e1c755b1ad142e0000e2b8b576eab5359a858000bb40e5aad0d64a1600038ac38eab3358a858000bb50e3aac8d60a160000715c56bb55589abd42a0005d9872d5606ae50a800038ee28,
0x55906c650d8001c761c75639b154360005e2871d58c6c450d800038ae3b5e2ab14d86a1a0002f0c396ac436128680001c771c2f095866c150d0001c701c55611b014340005e107155826bf50c800177e1cb5601af94320000e3aef9c68abf35ea864000e340e2aaf8d78a190002ef838aabd35da860000bb90e5aaf0d74a18,
0x40001c5725af555a86d250f80017a41c55699b4543c0005e8072d5a46d050f0001c8e1c75689b3d43c0005e8871d5a06ce50f000038ae475e8ab3cd9aa1d000390038aace3662874000bca0e2ab34d96a1c0002f20396acc3652870000e3f0e3ab2cd92a1c0002f2438eaca36428700001c571faf255926c750d80017881cb,
0x55c27a35128000cae3e35701e8944a0000b8195c7c2adf36ea888000bd90e5ab78db8a22000071dc9cbd856e9b6d44400072707155b86da51100017b01c556d9b654420005eb872d5b46d8510800038ee4c5eb2b64daea21000393038aad836b2884000bd60e2ab5cdaaa20000392c38ead636a2880000bd50e3ab54da6a20,
0x42e03e932fabb4f5ea2500019747d2aec3d7289400065b1f4abacf5aa2500019647d2aea3d628940006571f4aba4f56a2500005c0cba3e75741ea944a00032d8f9d5ce7a95128000cb23e75731ea144a00032b8f9d5ca7a751280002e065b1f2ab90f4ca2500019647caae33d2a8940006571f2ab88f48a2500005c0cb23e3,
0x55f47bd51280002e03ed331abe4f78a2500019847daaf83dda89400065f1f6abdcf74a2500019747daaf63dca89400065b1f6abd4f70a2500019647daaf43dba8940006571f6abccf6ca2500005c0cc23eb5791ed544a00032f8fad5e27b45128000cba3eb5781ecd44a00032d8fad5de7b15128000cae3eb5771ec144a000,
0x4f94a25000197c7e2b063e4a89400065d1f8ac14f90a25000196c7e2b043e3a8940006591f8ac0cf8ca25000195c7e2b023e2a8940006650b80fbd6027c45128000cc63ef5801f0d44a0003308fbd5fe7c25128000cbe3ef57f1f0544a00032e8fbd5fa7c05128000cb63ef57e1efd44a00032c8fbd5f67be5128000cae3ef,
0x40006b03612c41414a4051800009ec3342a818105b42802d519787d038e587a81d47200021e09e8cb03e21c417f865c2d42d215289e0b0e3fe28e40001cb21eac34fbca250001b08898b0c3eca82c0006c322687296167d05058000d6244d5851f3944a0000b8199c7e2b093e6a8940006651f8ac20f98a25000198c7e2b07,
0x504e81b4120cc563600942ea1710b671439100023e060a1ca0e387243901c30ce56349aa5890000d82b194d4ac480006bf58c26a162400035eac5d34eb120001aed62c9a55890000d6eb154d22c480006b558a2689624000358ac4d614b105860000d84b1258628cd46872249924e40011f033218287283e93332c45474a40,
0x403c0120001e0400c7723b389e563e0022ba15a8aa80cf05f82bc0000ba40da09105833358f0008ace5642aa02f416a0ad00002e903681f4120cbd63a00f3cc1e58f2a7943c9a9a563456442fa1695200083871c54e4400019a47c0c143942d50e38c0887840f8cc066c32c1990cb96380022b9159caa80c505f02b80000ba,
0x4e107073cc1e58f2a7943c9a430e5870f38a9c891e40008f81828cb428027b0b68aa05aa3020f910e887821f220511e3301969689a20d186909698b485a81c9ac8800c02500e006c91647c0000a00ee077814109e000ab2150400ec5904b325a2c5000065a1f210f86605a61c518005ac54c3c5800d64000025192108e4032,
0x52ba95c3839c20e406fe45980005b40093c01f98fb678d2a9ac9000c035019800050028213e09e13ecb23003009003a01724692008f0000590ac8163e2e41740c445e200d1718b885c24fd29593b89cc00127f1d340be702380801c68a3391ad1ca106282a414208801c35c09185782728072e397e8bb49e33cca96001e709,
0x4ff627b2a915305ac2d4594001c0d08142822c94ebe2f23841c800002da89e1f48ff627b2a90b585a854f593a05000e75d3aa1c20e4000016d44f04f655216b0b50a96b26054954c00e00140a1418ebe2f23839c20e4000016d44f0fa47fb13d95485ac2d402e153d64a0073f11f94fc87e34018004a3c5331848c552be95e,
0x4ff627b5961420ea40670004658fa454d16bacaca242fd00080349f07e43a89d400e605c5942ca51447073849c800003e989e1f28fa47d63fd89ecaa454c5950bc801a5043a78004a2c4f83a701c80cc05b3839c240005508cb1f28fa47d62a915305aab2940a001ceb8753006ac9d64c8a14511c20e127200000fa62787d2,
0x4f945522a60b6566000d3af9d74eb8709000154232c5522a60b7565e00740d1c20e4000016d44f04fe55216a0b585b02dc597001d03481b5959d78eaa70839000005b513c3e909fcaa454d59680049ee7e302d801d65681427c9d78eaa9581752ca96484c001ea284e0e7083901bf91660001f48024f007e63e51f48fac7db,
0x462c54129d0004e9a51d27d01ec0b47073848000aa11963f51fc8f947db2a915305a6b325972071660b2f594acb56484c001f801965837f1ae0d4068e33b1b480386b44aa591a2791428a24528d9ce0472037f22cc0005b01f49689a58d1068c3471a42d412d216a001227c13c2cc4eac00d27d1d50ea605d3848000aa1196,
0x4fc605b0000180f9454a65b81785aab3600093dcfc605b003acd09f2b2b3af1d552b09571751c1ce1000016d4658f947d23ed953566a00128e9f880f60000301f6ca9005e169acd0a242fd00080349f07e43a89d400e605c003acc9660b2f594a2851447073841c240003e98cb1fa8fe47ca3e91f58fb65522a62ccc01a31d,
0x46763781bb0dc06d200e19c936898048002480f00348a14528d9c6d63743839c80dfc8b300016c07d25a269634c1a70d3c6883461a38d2100489e56720073f2a00d66e7083901bf916695f0000b680127f62a9b38c0bc2d216a0b5967009f2a3001c0027613839c200002da8cb1fd8aa6ce302f0b485a82d60312cdc0024f7,
0x400c7803bc89f56760073f29f90fc680359a0004a0c51e17a0c252be95d4ae2ccd66a35c1a80d1c6763761b8003868a4aa24680d0048b3159c9c20e0e72037f22cd1428a51b38dac6e80002d80fa4b44d2c69834e1a78d1068c3471a42d41004ace80024f73f20171670b3659a14cc5d832318aa5752b8b3359a8d706a0347,
0x4fb606216e331967c00c1618b305944a725f00008f273e01e0069646b3c59d81a80bc08e040001ca104fa29a9490fc47e53f2227913e8a13809c08e060001f480205bc2d43e51f98fa47db2a644f0a9054e031acf40182ad1620b0c58447a252800094c70138180009ec00889e1e00ee29f759e000094c48801a0090000008,
0x40127ee3f89fc00003961ca0e3872438a2ff1818c0438608bad080187473a31d14e0600027b00222784ee13fad0400c02d00e006c92c47c0000a005047703be09e000ab40167293898a73e0002c8c9460343809c0800028000444f0f027903be27d967e00703d81cc0d0522289941400251e3839c200002da8cb0b50fa47d6,
0x4ee47cc3000e28bf85fe301181968a7ee0018024be25d4521a0e4f203aa1c99c4ce2872258c80023e060a1ca0e387e0dbe446071910232d1c916bc7145fe301ad100121360b50650bb0605313000d6845e21ca8e850769803899c50e440008f8182872838e44c22b111288119682e47245af3ea1dc8f9838a2ff1818c12b43,
0x52f69781d48e78e2671439100023e060a1ca0e391188894408cb47245af300ad20b8e78008f002506e78e3c29c50e440008f8182872838e43a0cb47245af1c517fd68e0090a31fb8bd07f00000e5872838e4448e48ef638a2ff180870c1175a3003d68671539100023e060a1ca0e38c08898456222510232d05c8e48b5e7d4,
0x515e33219682e4b503922d7954cc0038a3010b600ba7d43fa000c4fc1165a58e5001e4821ee0f585685d431598714120035401c4ce2ab150004928c1465c3020f988808a9440a2bc6645a82a71800bfc60216c1fd000627e08b04496940032f81784fde14f0a1000022888c4449800716b49099ad08bb40032f8978907097c,
0x51028af1990cb41725a81c90b785a85af2a98b70c0038a30104585a400313f01745b0b4d00485702627ee2fd1768fe00001cb0e5071c8814478e48f0238a2ff180822eb4c27e0bc168a4823c90ad0012a090b50e043281913029710c4cb4a38a1c892beb4758a80023e060a1ca197071c6041f321d08808984562225152881,
0x4bfc60208b0e1d6a05e60018e84c3600f0a28624f2478d3899c5400124a30518111128a930017f8c041163ea1e68ef43915a7803c7aa3d030e18540065cb3bf849ce267150004928c1460443c22a51426002ff180822c7ec3cd0e2569cb4b2a1942413806d00380023e060a1ca19705b438e3020f990e844044c22b11128a9,
0x4e027023932d1c0011f03050e50cb828016d0e38c083e643a11011308ac444a2a51028af1990cb41725a81c900205bc2d43e51fa8b5e7d62a98b70f026001c5180822c2d202e97f1b1ad7516c2d4800e073034144ca0a00016d0b785a87d23eb0b705a405f5a8803d07683a3bf1c54e440008f8182872860419682e4b5e600,
0x487c44044c22b11128a9440a28515e3301990cb41725a62d40e480102de16a1f28fd45af3eb1530aa62dc3c0980071460208b0b480ba3895aa2820572028247923962800032d0f9087c3302d31530c0038a16b1dec006b53022132969a0005a000c879eb3f0078c645fe3a117614e0a2450927b82440e606d02e001ce2a722,
0x515255330017f8c0411602e8e44ef4b5600300e805a02c25b12580002801411df0f14278002ad5400c03a01c80b40584b624b00016a63c14ed003d69c2ff1ca94f0a244fb46a82540e80625a91810bc45d430a800cb9677f0b5049ce267153911c04e047265a380023e060a1ca1968cb828027b0b6871c6041f20f990e8878,
0x40b870239300005000083e51fa8fac5533c0817400a2d75ac2d356828d5160ad4c94872600047c0c1439432d19709ec2da1c718107c83e643a10f888089845622251528814578cc066432d05c9698b503920040b785a85af2a6154c5b87813000e28c041161690174ef60035ab942969e2fa4ed000249460a14013d8c08889,
0x5680b3f17f8bb063251427c94e8e047260000a000107ca3f51f58aa6781002817d6b65f054005400001144462204c0438d5ad28205b204b26b9358646b375ac0004e0eb1400019685002da1f210f86605a600446585a87ca3f51fd8fac54c2a98188f026001c50b480bc0055ac80c967eb4018c8bfc5d853828913dc122073,
0x472865a32e0a009ec2da1c718107c83e643a21e087c44044c22b11128a9440a28515e3301990cb41725a62d40e4801119616a1f28fd45af3eb1f6ca985530311e04c0038a301045871800302f2d756b2b345ad9c1d2b800032d0a005b43e421f0cc0b4c0088cb0b50f947ea3fb1f58fb654c2a98188f026001c500156b8032,
0x4e28722575abb11508a9490a48927263c444a72d58e45e52d8d9c6e87084f3227913e8a14512c5162ab1200047c0c143941f4a1d10f088c21f11011308ac444a2a510288f450a2bc66033219682e5a58d3869e3461a38d211c9002232c2d43e516bd6bcb56004ad5d6a800159a1c50e447073842570ec2b505a380023e060a,
0x401119616a16b96c002c504125529e2bd504a57d2bcb1458a8000cb465c1f20f9887c4401980cc8b4c5a816b0b60ef86003010e2871800313f154d6be02c504125529e2bd5048bfc0e606828a144ca0ab5d5a08b049480005ae2d69698b445a3ad2569030959f1d8567a7014afa570e4cb3359a8d706a03471bc0dd86d2713,
0x4b440b969634c1a70d3c6883461a38d2100446585a8b610032051030b5f5a08b049480005a000c96b4b4959f9c08e029804bf801c69c3391b70d68e507db418a0a905000e3879c4ce448f21b59c2162e0008f81968cb828027b0b68b543e41f30fb0cc488c21f110088c8894408cc066432d2d134c1a20d1c6909698b50392,
0x4cb828027b0e38c083e41f321d087c44044c22b11128a9440a2bc66033219682e4b4c5a81c900205ac2d82d79800a9838a02e954cc0478108b000d6c4b5e19dad815d89224962c886e836b1b3a4851528a5451228513e89e57580023e060a1ca0fa4cc487443c223087c4402232261158889454a20511e8a14578cc066432d,
0x4e44aec454248927263c444a72d58e45e52da3c96443741b58d9d2428a9452a28914289f44f2bad628b1200047c0c143941f499890e887844610f888044644c22b11128a9440a23d1428af1980cc865a5a205cb4b1a60d3869e3441a30d1c690802232cb635a59510a143205a08be93b42c15a99290e4c0008f8182872865a,
0x415870f452ac78e1a0008f818287283e933121d10f088c21f110088c84044c22b11128a941aa15508884c428206d04882c418220511e8a14578cc065ab645040b3c0844c526200016c4b4c184a7548feb4428f0bb168eb33000acd8e9eb4959a94e4a6ab481ae0d4068e33b1bb0dc06d282246a234812008a5b09c1ce26714,
0x4c143941c7181066032e1990cb066e5af05c8e496ce036256ac840002801411dc0ef0786002ad980004792368068024b2359dacf01a00c105903a8aee56a2ae16490087013811c9c00028027b20d50368244160cdc17ab650071ca0e527205b1ace86e836b1b396f4b225832ba95a0b685b02d4168c0047622c6957022c0e4,
0x4e0470339380006691f03050e505004f61c71811112827417a1110488304408cc065c3321960cdcb5e78100402e56d27992fd003c2bc7983cb1e54f287935b38d70b220022c69c34e2a7220000cd23e060a1ca0e38c088354478cc065c3321960cdc1785af5552da001e8573c81e3cf1c78d533aa3ce2a72242900006691f0,
0x50a80008f8182872838e302225104e83b440a23c66e5af3c082dd6d67992ed003c2727983cb1e54f2879338a800249460a3022204f9a3935b51d0001800615c80a056848f24712081ac0c85a095f4ae02c11a58d0894814809c8000bd05da5a01e6406400f59f9e60f2c7953ca1e4c2080dc0612d9cb4e5822b39c54e44701,
0x54a6a9750227f93faa63563a0052869414a0118c8c446020f0fd87d499e22f1f70d1268532f98f0c6867d588a96d3989cb4e524c91528a8452a28914289f44f222445c22710d87c03aa70d387ac4963000019a47c0cc860a1ca0fa56d800342c97f801eb4c0b3215cf2078f3c71e3551eb6a1a103c4ada5933899c50e2a722,
0x4e90b0f381a6cd37000019a0fa0c085aa32f44f071c7c527b2db400c03c01a80d00664c025503f56d25a20012dac1d2b680071dd96ca7023ba1dccee4771393ac716c8b1e58eac6d40aa0021190093f09f74fa27cd3e46675280a7052c2901520a0c4fc45a13b89988aa25a5012b5159eac956dab0557aaba55caab554caa5,
0x45ba4dd0060000e8649e2389d08e8204e0180050e0270300044f09ec7663bf1e784fab715a091c4e8801500044f09ec76613fadc001ea583cc1e58f2a7943c99c5400124a3051810f888781c9adbc00e07903c01600ae51a2781d81372884587a5c8e107290000cd07d06042d7997871c4f63e20a005b4b6e0061d2ce94749,
0x4a9854e1f7addd52eaaa5529ff84ba25758a8000882b7648ea82561c94149fa5bd2e29994cdac540005af3338cb86643881c60b505b054a2a717f8c0427e27813d04f44495ba91c4e8001300044f0ecc4f113dadd001874b3a51d24e9070300044f09ec2815b98b1c96aa290001cf8e0203900044f0f1479e13c8010010b72,
0x563000019a47c0c1513c3338e50b5e4ef1c9ade5236a0858723a11ce9994cd25bd2e0b14000199cb5e4f027909e84f83881c517f8c002d416b1528a9843c21f0ccd6f093e5042c391d08e7504a4c526092f4cca66933696f4b825c5628b155bb0000cce5af27813c89e827a13e09f871038a1c617f8c0060216a0b585b054a,
0x5a5ad1222482f1c76b7c2ec2a0026800008a180871ad6c440adec01e3951ca0000c1860a3b91810f985fe3001808bf8d6d5bd282123c8e5504add56f094049f9f716ee75a3ac9d611b28d846badb96da7973cb1e54f2890e486a431216722390266933699c5b6267d2e09714b9252929694d4a81cfce827443a42c5162ab76,
0x400623c2f29a403b63d91cfaa594a2a0932787503a41d14cd915d55c46456c2c556ecb120000450cce5a827a09f85b054e199071564638c08b05b16b0b7f54b193cc807f50e986d800065a471a3607cab7e0011598ac02541272a8d53e00005d3444892a9554d82f038eb7d2b68968004aa52d1aa5d4c6ac7400ac600000ba,
0x42286671f416bc9e44f413e09f8f3c2d616c1530a9c7cc21f0cc86608db477a41d21282d4700f902d81705c11fbc006a082ef17512f63991c9ac5000011432d16989e427c16b153087c3301f2220510c6035c0aa603921ad10f8874430b095329930c7667d4602c480006671f41e44fd6449420a3491f08e01f205b5700625,
0x5628b155bb2c496300008f8199c7d05af27913d04f827e3cf1e445ac2d82a61538fd6d2d3e63444892332197ae114107864802c5000124a32d16989e427c16b153087c3301f20e357065dd54004f9412b81204992c39ca7d0e1900847a1fb0fc9a34c866443489a30cd2a964cc266533499b4ce267933e9704b8ac556ec000,
0x4bfc8e31f223606606005c2a82032697b5bfa825706a2f32aa95cfe67f63fa2e09700b7e22b11508c0453554aa89592a9e130095052024e2ba159cb505a32b00008ada46a15211908b645722a89695b8adb56c2af955caa6552aa5d6fa7e8472833417a0b53869c4ce449984cca66933699d4cf25bd2e09711b80d09280801,
0x4a9854e696b44889233219717f91c638c1f22360660b8732590248ac5dd555800d52e5e255f103c8b6650334ac4800011433387291c6d7457e84596aeb640b5ae180065d12f08fec81e63f3282a58c807f40daac38fde8fd0a104c14109994cd25bd2e093f4a02c5000011433396bc9e04f213d09f05a82d62a5153089232e,
0x47285af27813d04f427e1c90e385a82d82a5153889233219717f87183315c4000cba060b1fd90d4c82678528ae188bcb7c3f3802127091d48e07ec39285b3f704f425ea095baa5ec78639e1c7ae14e1a70e3899c8933696e4b8a005624b155bb2c600003348f81828cce3361ca16bc9e04f227a09e84f827e16a0b585b054a,
0x40003348f81828cce3361ca16bc9e04f227a09e84f827e1c90e385a82d616c1528a9854e6969f6da24d112248cc865c5fe4718e317140eb0041648fce0022b415b44a827712d2a89572aa554baa90e1a70e400ac600003348f80cd8b447db68934448923321970cc1c3eb89004a114f20b75421a108e2872200047c0c14667,
0x469693f4a02005624b180000cd23e060a3338cd87285af27813c89e827a13e09f8ef43921c718105a82d616c1528a9854e6969f50fb6d12688912466432e2ff238d71800f1d08e80f0eb862f4103cca071338a84f82867843c3000249460a3339de8c087d40e517f91c638d5abad902d6b8b5c3adf88a8b895c426692dcb12,
0x45b054a2a61538fd6d2d3e61f50fb6d11224a38c664b8e05d158d4d47e700115e8ad0266130095049caaf5552a8d53ea975571c34e1c96e4b7a00563000019a47c066c5af3e23445a344497142e3400457d2b689984b4aad552aa5d59646033eaa597167e9069ae0cfe891b10c07e4390b0e47fae28e1a7224cca6692de970,
0x4c082d416b0b60f8854a2a61538fd6d2d3e61f50fb6d11224ae4001278e3c29c5000124a1ca0e4871c3861c40e28bfeb8f004a10d084a0848f2824f1c7853c125e92f0b8c5c21c50e4499a4cdadb133e9704b88d09280b1458aadd80003348f81828cce3361ca16bc9e04f227a09e84f827e3cf1de8f223921c718105a82d6,
0x40b29b33ab9d68eb07593849c809d29b1441a23909284a3c79e40e44b185c880023e060a89e199c7285af16d97f866638c1c893bd724a9755eaa7d61a27b125800087ab910049e3cf0cb785c7a1290928485c7115d71a94049f9c50e4434b58900006691f0305199c66c3942d793c09e44f413d09f04fc79e3bd1e4472438e,
0x47c8170001912572a0022d715a052c2545682a8c0000ba69cab0c178449688871d728b722369f7c0242e5274a6c53a62e9278a77860600d3ad93cc0b29b33ab9d68eb07593849c80a369b5441a23511c00089e0b6c9dc2795c9a500fb8b785bb9cfd29a94b4a5267d1ae8d846cadc16e29de4468c0ca369b51728034eb64f3,
0x4eb270939013a536288344703181c010b47323a109084a3f525c5630b1300047c0c1513c3338e50b5e2db2ff0ccc7183915cb2ad48b227032f162552c00233115b08b425a55d2a9552eb9419d93e45d847b157a8210029404b82c49628b1800002e8cb45af02f8b58a98d392a989f1538aa95618cc07140bc300279d6bab5e,
0x4e404e94d8a20d11c0c6070042d1cc8e84242128fd497158c2c4c0003348f8182a2786671ca16bc5b63331c9ae5cfb8b9500011d88e27f349724683d81e200d805c026a240032e4d72478f3c69c34e44701381266133499f4b723591b03762a002685d24f15b82dc53bc88d181946d36a2e50069d6c9e60594d99d5ceb4758,
0x4c143942d79810bfc33305c8e35732a975682a9452c25a2d715b018c10b400ac60000d39199912416eb985ca8000fb84762389fcd25c91a0f60788036017009a89000cb935bc9e54f2670d3911c04e049984cd267d2dc8d646c0dd8a8009a17493c56e0b714ef223460651b4da8b9401a75b27981653667573ad1d60eb2709,
0x4e1a7224cc266533e96e4b7a5c51368d73ac1c806ec54004d220d722b180000cd23e060a89e199c7285af16d97f8666b9c5122e4d1ac7573902c4c00113c32b16885b632c1c317f07c04ee5cd802572c714391226509084942500023e060a89e199c7285af16d97f86663921c62e6801e84d426212cf0c78438a9c880011f0,
0x411ab704e98ba49e2b714ef223460651b4da8b9401a75b27981653667573ad1d60eb270939013a536288344723fd20090d3c29e18e44b145ceae4563000019a47c0c1513c3338cd87285af16d8e349deb9e54baab55467fd131894562800021fae7561c73f4a52e6d25e92e3ee2e60004b993c22e6972e7ea424a1211ce8e6,
0x4c2e60b14b8a2953225312909155a0ac6551aa716ecb9d5c88000228b1d3b89f2c8901166c3b64c8981c75cfa395410b0e49824bcfb8b9019d9400a4250e27c8bc06142fa176121c9904a924992000800320130078034b7200311b8e7e94d4a5a52854e7024cca66933e96f4b8018c0de89944da35d1b08d929c824c6d2532,
0x45b638d1f00f887e077a3b89f50f964485ac0728c04ba222caad4cbe27120f2d694a2a47327aa644e64571328991572aae556aa5d616b1258cadd973ab910000450cce38d1f00f887e077a3ea11216b01ca3010719742a5133618c14c8a704012001186ac0497a4ed624b1358cac5c0006671f00fbc890b445b2872d740003,
0x4ee27d468d1f2c8900b75d22a644a62521248915546a9c5bb2e757220003b89f2c89044c43a871d74645732a2abc81e2672f1294474064400791547a6aa730b896c8040035ad177452e271130aa644a6252122ab4156caaa551aa717427f03899c5513654004d220c27c1843c21e14f0cb0b5892dd973ab910004928c14667,
0x4c3000330f174c532a4754c89cc4ca264569aae555aa9709a0610310b0b5892c656ecb9d5c880002286671c68f807c43f03bd1f50890b770e5071974aa99139899c4ca26455caab552eba32f4171cf0eba2585ae803b22010d495e8b2a555090050d25e93b5bb2e75722b120004928c1466716db419a4e38d1f02ac47de77a,
0x562eb1658980023e060a3338b6da0cd2769c8e35a383e0548aa995620bc1f79de8ee27d468d1f2c890ba722aaa9cc8825b2012d684e2a513c3aa64c665c712989488a42455d1aad9546a9d54e2e956167130902c496ecb9d5c880024946671c68f807c43f03bd1dc4fa87cb2242ddd68a1ca5d32944d086852312b3c52e445,
0x4cba5e822c900881eab532219403d427052896254cc00254715e84ee26622a8969572aad5532a94e1a713391050c1bc92f49dac480011f03338e347c032d05e0fbda34449471871575065652889b4cd8a9953220090007ff3fda30d580ab45d3078035422b1009610aae5b02cb800974870d39124bd276b765ceae45624b19,
0x553aa9c54baea08aeb8d400ae9c6764f91a58bb0a1c47b17d0abd6a6a0849da4c125e70d3899c55334970037a26d1b09b3197a6c46c49b21bb150013488309004f83089003c21e14f0c72205603601d88e43f3a5b9624b185ceac500003348f81828cce3362d78b6ca9855313e0e353ce00368e0f8065a3ef5d4ad6883c787,
0x41268833c2adf88a8aa44cd2c4800124a305199c7d02db1c68f807dc1ca0e38f88fa877a4719e447e0bab54c089843e21d34299f48c0acb2312b456240001f41fac7c03ee0e38f887c87911f805b575400f1d00f4cbc46170019e1cbba5c720791148123ea32a1a18c9a634528993c3b257a001155c8c445622909215a2aab,
0x540e4f00018f806603ee224871c16e3e25d697900061db2e019554c4b09517aeac9862cf006115c574aaf24809985f657a2868d2ce269984cca20d11c1200a1a0048a4a9d5892c6000124a30513e0cce3e82d78b6caa638d27727c540e4f00018f807dc4490e382dc7c47d45d62e2c3f61c954c075c3ac64f528aea9136539,
0x49dc9e74f8a81c9e00031f02a446600bc1f7112438ebae55391544b46442b69008684b5a2801e1c83c2f030699749044355288ad14926400061fd526e20d0f186d8572b532478be8a1cbac389a6692e0063037a20d11c8d80b9a400f0c454552116556e45e563ac4973a00092518289f06671f416bc5b654c2a98e349dc9f1,
0x51c68ef4838f882e016b5d82a58cd263b3fa07e435c00032c23bd1a43e35d7ae3467645727cae2c6962ec28711ec5f42af54b2d4d41063b3fa246c3f21c80d72eb40045572298921540a9c386a665334970037a20d1368d84d9a400f0a7863912005624b9d58a2c600003348f818289f066719b0fa0b5e2db2a6154c4f838d,
0x498621d167aa6141022610f8864d0a67d528aec161299a58a2e740006671f4169949405f16b1530fd65533cf09f0714600503800c7c03301f7238d1de90747c24007c41705d894385f41d75a9a9f43f61d33469a30cd264f4cc266533499b4ce267933eb9d000199c7d05a6525017c5ac54c2a99e787146000018f806603ee,
0x40de8d81b494c811a37029c824c6ec54004d050c2e68fe4801e10f0c72200d809c082b741a794545fc49400011c402670123b005c5d24f10158019726b9e5b82dc53bc30328da6d45ca4e94d8a23911a7020069d6c9e60594d99d5ceb47583ac9c24e4088303aac4963000019a47c0c1513c3338cd87285af16d8e347c0bb2,
0x5002b1258c00006691f03338cd8b5e3326968e34670b455aead796fc4490b5aecc0065e430428bc3b62165289954cf28c045faec575e462230114d59eac922f2a7852c2905318938b605a82d1958000458d232116c4ee45756c2af9572aae54baeb90027dc5d49f9d1c80e405a02b173670d3899c0d3309995b6267d2dc970,
0x4c1513c3338cd87285af1990b6c71abb5001164cfd00ed00002e8b4883b05c0cbd768a9007703b4b260025352a384fc25a55faa9c8b6455335191085c4022fdaa000067872f8171c83c3ea2d19974c6427714491644c02542290921576ac655baaa9546a9d54e2a5d5b845a2351988d2270d3871c4ce4496f4b904802a0164,
0x422cbb754bab1957a28913f1684b260ee07ca0056300006968cc48920b75db2a44fd20085da168d528a8e12409c049c27e13b89984b4a9b55aaa7957aab9556aa9552eaa022911648a663332f18ed52cbb34009f70fe692e11e87b03c41ad0d0aec90ba70d387266133e96f4b825c93663692990235106b1258c00006691f0,
0x4eb07593849c809d29b1441a23962ab76000492a2786672d78cc85b638c1960e187c03e61c8aee5736b793c99c8933096e0000cd23e060a89e199c7285af16d8cb070c3e01c9aee0f2400f0048f4c7a23a81d28e902ec17230c97c4bd660a0019c4ce287150004928c143941c71810fce7f31c60e1871088c44d2299114110,
0x471832c198912577aa963311978fe61ec0f10000cac8e94730f85778a5132c190d27091d0ee86fd77200092544f0cce5af1990b6c71832c1c3236d1c83911f02eed08800f422a11d08c7823c09c54e440008f818287285af3020cc417238b5dd2535412b9b3c81e3533099b4b725c51b2b701728034eb64f302ca6cceae75a,
0x4eb47583ac9c24e404e94d8a20d11cb155bb2c600003348f8182a2786671ca16bc6642db1c60cb0662bbe004aeed770bbc5dd11608b245a22aaac556aaba5532a5d58c2701358a24b125822d1800976c8013869c50e4499844ca26c6d2532046a20c1b40df421210cfd29705892c600003348f8182a2786671ca16bc6642db,
0x54a26593869c4ce4492f49d90556ecb9d5c8ac496260008f8199cb5033216c1539a0c27e1c60f80178b2327a1de8fa8d1a68e91207de116445a3917800032f497a8000114580b5dc22c88a5dfa535412b9b4229e04012bb95dc24c525c7dc5dea10d084714391266133699f4b725c51328d95b80b9401a75b2798165366757,
0x4aa800005d34195200bc40daf0cb74002121965cd2820154b2e80c607f94cfa9c162600005d199da4ed411f02b2c1784481f7872d210b445e12a644e625912c2ae554aa97585add973ab915890000ee47cc22407188941ca5e0aa644d82451328991564a9c557aa5d616457538193d6fe6300ec86a4af4555001160c3c2657,
0x52eeb9b4a7a53533099a4b725c11b0b714ef223460651b4da8b9401a75b27981653667573ad1d60eb270939013a53628834472c5173a00092544f0cce5af16d8cb06603e01c30f909eabc51532a657848003ff9fed5bcbc15bb2e75722b1758b2c4c0000ba333b49da823e056582f07deb442240718f987722252f10004559,
0x4010b1a5dc2264e1cbbe5da8cbd36270d58aadd80003348f8182a27866719b0e50b5e33216d8cb07203e01c30fbd78ebc45222acc8b0bc03869c4ce443931dda82533693158cac496ecb1500047c0cce5a81990b60a9cd06693b5044fc38c1f02b2c1783ef5a213d022cb0a591a22cee477a3e61f51a34d1d2242f19410781,
0x4e7c04001900a804c01e00d2efc00c1930b18528e7e94b4a51fbc012b9b42025ed2f23a5504af143529314981c4ce28722381266133696e4b8818c0de89b46ba3611b25390498d8936436929902347005520552dc16e29de4468c0ca369b51728034eb64f302ca6cceae75a3ac1d64e12720274a20d11c1175e19fa12de0ad,
0x2b905e30d4069633b2909450a1c4f92800c285fe2fa1760bc09904a924c924c900487]

def c_S0 : List Nat := c_S0_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  autoCheckFirst_sound F c_K 13 c_S0 c_B1 (by decide +kernel)

def c_S1_0 : List Nat := [
0x4bfabc919dae40a4250e27c94006142fa1760bc09904a9249920090e73e02000c804c01e00d0018e7e94b4a51c080c606f44ca26d1ae8d846c94e412636929902356e0b714ef223460651b4da8b9401a75b27981653667573ad1d60eb270939013a536288344700006691f030544f0cce3361ca16bc5b639222493d09debc8,
0x63e060a3338e50b5e3321c70b585b054c2a709f84f838c1980e187203e41f30ce579800842d20f4e1c00019a47c0c143361ca0cc86583301c3af2d79094d5cdaf24fb8bc75dc1c8933099f4b7226576ab180000cd23e060a89e199c66c3942d78cc85b632c1c80f8070cbca0049e04efe714000492872838e1c60e4070c392,
0x55740b558900001745a45a4ad782e0449197871579e0022b995804c024e5552a7c0000ba224aa555460bc68c871d79c94f504a820f2c79548626693369704b8a469238b155bb2c5173a000925199cb5e33216b0b60a9854e13f09f07183301f08e4d79a94f504a820f2c79558d2170e4499a4cda5c12e2b155bb2c5173a000,
0x579e7e808002d4010bcc4009f70fe692e48e24683d81ad5e51c34e1c9984cfa5bd1328d846c8dc0a720935b82dc53bc88d181946d36a2e50069d6c9e60594d99d5ceb47583ac9c24e404e94d8a20d11cbcb5df2ed563000019a47c0c1513c3338cd87285af1990b6c6583905e82a788a624e31d958152cbb433109f88b4abd,
0x4a369b51728034eb64f302ca6cceae75a3ac1d64e12720274a6c510688e5daac556ecb145ceac4963000019a47c0c1513c3338cd87285af1990b6c658bd35dca4c525c00092544f0cce5af1990b6c71832c1c30e447debd20011698ac02901272a7d59400005d34c552aabb05e071c892bd10011698ac02901272b2953ea97,
0x52e291a48e2c556ecb145ce80024946672d78cc85ac2d82a615384fc27c1c60cc07c23915ea2471412b9b4a7a52d410b7e22a2a884a85675da09f88aeabd5572a5d7a28013ee2f48fd010005e82d401085f3c81e3cf1a9075e82f2d77c70d3871c8933099a4cda67d2dc96f4b825c51b08d91b814e4126b705b8a77911a303,
0x57b0a980f907d03de1ee0000fa07c03ee3ed9e047c43f05af2f5c8a463354daa5849066254711684ee25a55d2ae554aa975ea9fcc3d81a10560391002b1258c000017465619682f08923e15eb09dd57658d22d000977855722c892156ea9c5890000174656548aaa81784491f0871d7aa94f504a820f2078f483a669336970,
0x4f023e20b80f907dabda001ad30c165e24bda5e078639e5041c4ce28b145ce800249465a1ca169871c2d62a609f06607811f2226911e8894408e489e438a5ec92a96460005c9927c91e94b15f8ae4e027025b8a77911a30328da6d45ca00d3ad93cc0b29b33ab9d68eb07593849c809d29b1441a23800113c16d9e04ef64f3,
0x422888c43a2254716bdb0019828bc25da0b90508266bd95ec0be96d450e201075c81e4230e19910c9e650331990d4a243533ba9244267134cd01bd13289b46c14c811ab714ef223460651b4da8b9401a75b27981653667573ad1d60eb270939013a53628834472c2400124a30544f0cce3942d30b6c6603e046da38d1d28f4,
0x4eae75a3ac1d64e12720274a6c510688e4722ebd332b0958a2e740011f030544f0cce3941f416bc5b632d1f00fb91b68e3474a3bd1e68ce47a23491f09004731e042e03e61f22f74006b422fe17c507097c4bd8ee875271338a1c880011f03050e50b5e38e196a23112a3921c517f8c02bdc00197ecbe05c70b1853c23e000,
0x51cc7818f805c07c8bdf54b1978c9e1e30e980011c68e60b80f957bc47b000006c954006591ae4d2962af5042f7168ebdb5b32dbd3b09d42170fd87d441e1140874cdc63c31a197cd0a67d54b19c03f820554c2f68e267223809c0933497044ca26d1b09d15b8274c5d24f15b8a77911a30328da6d45ca00d3ad93cc0b29b3,
0x4bae5c11c90e0c00011444004590ea6015f1000cbca5c11cf8e1000011444404590ea6035f0af7d7bc0008f8182a2786671ca0fa0b5e2db1968f807dc8db471a3a51de8f346723d11a48f84802398f021705f02a58cbc6430f206fd7ba00030544f0cce3941f416bc5b632d1f00fb91b68e3474a3bd1e68ce47a23491f0900,
0x5572aae5532a94e267224cca6693369704b881fd1b08d91b494c811a37029c824c6ec54004d2dc16e29de4468c0ca369b51728034eb64f302ca6cceae75a3ac1d64e12720274a6c510688e05a03781c88e45eb1f9d2dc998386ac5173ab155bb2c496300008f8182a2786671ca0fa0b5e33216d8e3065a4491f707157c6003,
0x4b5e33216b0b60a9854e13f09f07183301f20f9911c8ae089af900065d62e004cc23ea085f1253d412be153128bc38e1db5289924caa7f63faa30117ebe05d78c248b2462230114ca44ab5567ab248bca9e1ae09c052c29053189388a45912c496c0b505a32b02a6c0042482c6aa388b845b22d09dc8ae45512d2b0957caba,
0x63e060a1ca16bc71c6043e01d9871832d43a84457cc00909e048c24211f08f176cb800035f2073c4881f73271a58cd0b09517a4e126e71338a2661332000925199c7285af1990e385ac2d83e01530a9c76613f09f071833047023a52128751f8af9529ea095040ec876219c2fb98b533499b4b825c562ab7658a2e74000667,
0x507483941c20dd06c14d38a9c8933499b4b825c51c845955b917958eb145ceac556ecb1200047c0c146671ca16bc66460416b0b60a9854e3f389f84f838c1968f8038e16c1f8044c7143875f42944cba91d0f20000cce3e047305b07e0dd31f3af9d06c00f0048e1c70a3841c18e0824612108f8478b825c038a1c54e44000,
0x649460a1ca0e38c087c03b30e310ea1160898e2870c6025f58e1c01e5c53c90484f1e78e3c69c5400124a3051810f8076643a84582266021c8afa801e3871c28e0cb8a78008f2f2401271438a800249460a1ca0e38c087c03b30e310ea1160898e2870c6021c90e417d2a493fa883541094f504af9c86a60b1e2107801e5f0,
0x4cce3942d78cc871c60416b0b60f8054c2a71f9cecc27e13e0e3065a3e00e3a1d47e01165f684780125c53cb1e40708beb5f41c50c683ea2292a74006be63899c896240008f81828cce3942d78cc871c60416b0b60f8054c2a71f9cecc27e13e0e3065a3e00e3a1d47e01161c52fb001e7993cc1e54f287935f4afa8e2a000,
0x4c683ea38a1c885ca4e9472114953a453550115955645955bac480011f0305199c7283e82d78cc94a005f1c718105ac2d83e01530a9c7e73fd954ced477e13f09f071832d1f00fb838e8e9484a1d57de7f4528aa593320003338f802d83f00b52fb801e3871c28e10b8a7833c11e0423ebec0019c4ce2a7225f300023e060a,
0x42ac003004970c24612108f1c4ce280009250e5071c7c03b30e310e888f1c504595d6bf13f6a0d80121230908478b8e71439100023e060a1ca16bc71c7c03b30e3065a8741c5045d7e0a980f186b83e665d5f398e8a4441e1fb0c243e25f22e685702a212900486802b015731797e88a0423349198ccc4bee08e97217dabe5,
0x48921c705b85ac7d67725fa253d412a081e90f24c2e60f22290fcd0867c115087d33499b4b825c48c0acb2312b442f218258aadd9628b9d5890000cce5af1990b585b054c2a71facfe627e13e0e306601c70b58e287121111f30f907dabf30f994895303090f880007d0a5002f954c7c03ee1f82d7c7c43e61f21e017e45f3,
0x49e60594d99d5ceb47583ac9c24e404e94d8a20d11cb155bb2c5173a00089e199c7d05af1990b6c7183302248f807dc1c705b8fc02d6b5f1f10e287121111f30f917ec26655795e88ae34b32794383ac2fa5890000b5ea4a02f954c8921c705b85ac7d677a5fa896954e56d22a8d08c865000e08bc16240002d7a9080be553,
0x45642b13809c08e06b714ef223460651b4da8b9401a75b27981653667573ad1d60eb270939013a536288344700022782db2791e04004c5e5fb92a96460005c9927c90494d1600ad141297b5042f617eabf454c2fcd7e470138126693369704b8818c0de07f46c2364a720932a002696e0b714ef223460651b4da8b9401a75b,
0x554e25a2b68d08a002f05890000c1860a33396bd48405f302154c8921c705b85acbfc5fc0889800ee4bf90032dd172600c5e41c08e06b705b8a77911a30328da6d45ca00d3ad93cc0b29b33ab9d68eb07593849c809d29b1441a2380003348f8182a27866719b0e50b5e2db2248e489e44f45fc000093e4aa1602c8c018b93,
0x4eb270939013a53628834471151548b120000cd23e060a89e199c66c3942d78b6c8921c705b85ac7245fe2fe2bd42223e55fd80009047e00032e4c93e94e4a68b005687013812dc16e29de4468c0ca369b51728034eb64f302ca6cceae75a3ac1d64e12720274a6c510688e00044f05b677327aafe96f43932ea1008c88455,
0x49d28834d8a264e44bb55892c600003348f8182a27866719b0e50b5e33216d91247dc16b1f10e28724390088aff00007e024f923c00c94c15f8ae5726bf85e42fe97f22fa2870d2caf438f133174155e3fb22b98fd6fc1b638a9c88e027024cd018c0de89b5b82dc53bc88d181946d36a2e50069d6c9e60594d99d5ceb4758,
0x51c845655591895a2a622292a74cc4b475e484bc27a1820049c5023abf15f8108ccc6bef2352b745485b908b11695762772c68008aae24854e02b01c8a975f1a0057ac7e74b72660e1abd35b8a77911ab704470c0ca369b517493c4aa40aa29902351b28d844d81fd6d899f1728034eb64f302ca6cceae75a3ac1d64e12720,
0x5630b120000cd23e060a89e199c66c3942d78cc85b64491f705ac7c438a1c90e417fa00f1d00e7970c4575c68cec6964f92870bb05f447b2478000fc001b24f80192982bf15c8abd726bf85e42fe85e05001a115b47a639912d185cbb8aa722290248aa684325990c44c1fb0e486fd7ecbfb3899c54e0270203181bca8009a,
0x48a8aa422b2aac8c0acb531114953a66208eafc57e0423331afbc8d4add15216e422c45a55d89dcb1a0022ab89215380ac0722a5d7c68015eb1f9d2dc998386af4d6e29de446adc111c30328da6d45d24f12a902a8a6408d46ca36113607f5b6267d76a2e50069d6c9e60594d99d5ceb47583ac9c24e404e9441a6c5132722,
0x511a30328da6d45ca4e94d8a238e4c00d3ad93cc0b22e63ad0b9c9e29b33ac9c24e0a8e24cd25c17303762a0026976c3692990235106b145ce80005b66672d7912472860a1c902dc9e84f25ff2fe17b0bfa5faafd1530bf210f872436c67c32598fc87e4091fd9840bba5d1001aff02f213d0978024e2671403181bca72093,
0x472860a1c905ad1a43323bd1e6866c8891f721d111e1101c530007ae61d007ad3cf247903c7a26ca8a09d38a9c88e4250e17d0034eb64f302c8b98eb42e7278a6cceb2709382a3880de8830000b6cc1477a3cd2224bfc11608997f0722bff48f2821772bd43c7aa3d0aa85442923b57f089244ca3611b2722390adc16e29de,
0x517e453550115154845955bac480002db33396bc8923943050e482d61c71991de8f343ea19b0f807c88891f70fb10e888f08830047ec63a2e586b824ebfd004affc7025c408e800d7e2bf05a3a2645ca4e94d89c4ce287225daaf4ce4c00d3ad93cc0b22e63ad0b9c9e28834d99d64e12721382a38912400016d999cb5e449,
0x56e29de4468c0ca369b517293a536288e3930034eb64f302c8b98eb42e7278a6cceb2709382a38933099a22a2a908acaab45c96986e05390498a41594b981bb150013488358900005b66672d7912472860a1c905ac38e0b7279b0095301b55f398fc83c3fb2f817440065c70a784c023ec004509c4ce44721382a38917cb09,
0x42845f42f99788bc2c01211afbccc61d70ec903c8d445a32799416fcadd55d915c5482775c696e4b1a57a19daf5822c0e41a593e57a6bb52870bb0208bf517d11ec9864d22478000fc004100d801972649f4a6252c5ac2cf15f8ae455e06f03fa24913289b450a3611b2532046954815470d1749c50e2a7223909c04e04b70,
0x4cb03f03330fa8cc08446028024f421385bd14005e071438a818d13200d3ad93cc0b22e63ad0b9c9e28834d99d64e1270547104d072600092518105b611657bb5b47146001c40e40bfc3862fe1dc9808a644012001580b1258cac5c0004484778718396c032049770c963990e404f401ebfd004ad1c75e1561d08e8073c145,
0x517871438aaa11132539049a7445ca00d3ad93cc0b22e63ad0b9c9e29b33ac9c24e0a8e2274a6c510688d447000249488144f222512a88f16da114222c070bf983c0123ce3d09c51178000925227871c7eb422844471838a1c40e4070c60b6032be5530a9a11010f111288a00005b07c43e41f305c16dede51f01970cb4656,
0x505abcb42d2121084a8f004a2491328d8390adc53bc88d181946d36a2e5274a6c511c7260069d6c9e60591731d685ce4f1441a6cceb2709382a389628b9d0000e587c865a16d98287283922790e307143881c830200127a05b5003d80c4ff178b01075e1561de0ee42ca1621cf05087261342fa17ccbf85fb2f11784ba85d3,
0x42f4133000220513c1140880e2d818c086049c51132539049a20c00124a44f2224c083e432d0b6c2203883050e5072477b2790e30714c0b0019840bb4179099000110289e08a0440712c0a1e6803cc22792001ad18f2078f3c71e3520a71338a1c5400124a44f2224c0838e3f58440c143941c91dec714391604a8212e0838,
0x4e427260069d6c9e60591731d685ce4f1441a6cceb2709382a389814c0c389ac60000448925220513c8893020fa07c43e41f305c16a2b595af8f80cb465632c0fc0ccc2db1f50440c1438c1ca303801e3bc1e69800c2278700197a0f0c7853c2059028671338a800249489e444a254c087eb3c30440c1438d606800cc205da,
0x47c065c32d19585b6c100079e80f3e79d3ce1e6cf34c0e6069c54a720934e88b9401a75b27981645cc75a17393c53667593849c151c44e94d8a20d11a88e000112249488144f222512a6041f40f887c83e60b82d456b2b5f1f01968cac6581f819985b63ea088182981ec0b5ec0be96d450e0e1875d7e4a98580a9500de07f,
0x43f41fb000492912a3e85b28f807e06663058e558221f554c0581102a6b3f697e80066111e7260d304c0f603b0148521fc4e88b9401a75a3ac9c245ce2e63ad93a4e0a4f1279a6cd3628e244ca23911a88302c9c4ce28a8444487e43f41fb213088887c000224492910289e444a25511e16c5b285c16a2b595afb76d6dede5,
0x582e00e1970cc0ee05582ad9dbcedc76d3b626e910a0b038780023e07673e08cd582cb0e3b6a3a8e5e9835c880007c46583058e20a944f013d0b5066ac15262a2085a20003c813dd828a6b3f6a6093060001cb182c72838e08bb04d534b015802bfc00065e0b81970cb465632c19987dec1210005a55306024402204f421f9,
0x513c88944aa23c2d8b650b82d45b8edcf5acb7556beb6f6f28f80cb02da3058fa983200702c01ec0da0622781488a1c5000000b68fb67d53e68b79970cc06631f105b805f60c002018c0b5548aa38ae08ba3bd9dd546a9c24dfa21867eb0f60b278911288a3869c380006040b60b6a3e07e1413a0bd06a38e27b0a00ece550,
0x40a251a27813a0ec09b94dc26dd1087080000b6a32c55160d22118307604dc0c205f22ef60ba7456e6c140bf0594e54c060ab058828460f2f997ecbc2003609aa0110e61121110388023ce54d3014e101c30eb87cc43caf90ff2be0e64a983899c515081f90fd07ed82441f2050ff111472f4c2b04487c2224448002494881,
0x561e8894451c816e60003020e382d84f619a16aa2782da60f184110e17c000227871ec1d00403801be0b505a1624ef677551aa70910c70e00047c06685ab60e00242ac1620a117ccbf65e1001b04d5008873088f390e643c3899c5130a87921f000249488144f222512a88f0b5b7947e060b1ca0facccac1b00381e40f0058,
0x47d860b1970cb0664337279b08582041f2050ff0cf667a33519a4cc664f3281910c86a9633407b08aaaa622baab88b4aba22daaf962400022407151f324a440a27911289544785b05b6b5f6100038ee8771534002106082d08284042003701b60dacb4e5a845d1c38e1e72129c824d10600019a16aa32c2db42202e583ec1a,
0x44f8b5e1f805c47c03ec3058cc065c32c19913cd846a9857e2bbc0003e81f10f907cc3f01f00fb0cb6c2247f2825736afd57d2a603e44a50001f81646b0e5c9927d29e94c4a58b0c57e701381235d1b27583ad07b83dea380f6a60930a7713b91dd0e4272058aadd97220001f40e20bfd13c1400b6cefc27e13e2d787e03e0,
0x466032d6128020ef2773504308ce1c72146c1d64e40c220f787b83dab145ce80007d03342d50e207145fe30044f05002db3bf09f84f8b5e1f805c47c03ec3058cc065c32c199309094a1f20002a60fc080b5918019520b9324fb08529894b1618afce027023909c803da1ee0f780007d03342d50e20bfd13c1400b6cefc27e,
0x530a000440a23c2283961c70fa0226b141c40e2a27828016d9df84fc27c5af2d407d860b1ca13cd84c4a50002c8c3e48095c9927d53094b1618afc402a082ca8d892e000241696a91e40ff0761c04e0470d390a36136475939030883de1ee0f6ac5173a0001f40e28c0113c1400b6cefc27c5af0fc02e2b641f00fb10880b8,
0x58487793b525c1410c25390a360eb2c220f787b83dac1f3902c5173a0001f40cd0b543881c517f8c0113c1400b6cefc27e13e2d787e01715b20f807d860b42213c8660c2700485596f65f81cb8edc38c1f654c05f83e44c32528000fc0041591801972649f4a6252c59e2c315f9c04e0417f29c824d1061ed0f707bc3ee1bc,
0x47906110bf94e4126883308000249489e44498109ec1131c40e285002db1f21968c1438c2790e518520022d31fa46e0970417a3d0202c27613307c79c7a13899c5117a3c81e49c34e4272029c824d1061f70de00024948814478e387d03342d5044d628d8a1c40e2a27828016d9df84fc27c5af05c56a0b641f6182d85082e,
0x554c45a55d116d57c46a56e1c50e2aa8460ea2251148bd30830298188bb3898f2079261158900008901c547cc92910289e444a25511e16c27b0cd0b5411389e30b001e7923c81e34e2a000925181022c5fe3001820c14391615803cf3e79d3cd1c547903c90004928c08d8a304182872ac2a5ff9e353b4c086059c511768bd,
0x47d04f632f0a005b4c2e0069d68eb27091738b98eb670527893cd3668e2441816400055216db0b401e83a41ca0b4efcbcb42d2121084009547b0ad854c0d6140908cde696324aa58cc4c205b8a7796e09d11818b9401a3cd0bf9d6ca364e92a914e49e675a3ac9d60eae9b54d8a20c15409302cb078e427095b6adcce40455,
0x4f3e79d3ce1e6cf347150004928c0860a1cab0c4f400090078ebc2ac3bc1dc859473c39309a17d0be65fc2fd9788ba85d300185fcc2671338a1c55508c1d000492910289e444a25511e1123f59e1871460a1c42c51860c2e616a33ce4c6ff444a2280006041c705b09ec3342d544f585e70660d259161e0002d50cd0c0838e,
0x4f240093cc30c8e2671438ab074e045390499548154b714ef2dcc60651b4da8b9585a4e94d8a20d862a840bc05ec00124a440a27911e8af27b44f05b61121c51828710b152ff17f0c00602619868168462f001983c79a00f60e85e000089e457845072c60c3020448fd67fb1c51828728b152ff17f0c0060230330c801e7a0,
0x42f0c3060e94e41269d1172b0b49d29b1441adcd862a84000492910289e444a25511e8af27b44f05b61121c51828710c375e49e4cf1a1780bd800249438e1ca2c54bfac360049e54f1e714000492871c38a1ca0e2070c38c300b0d40127963c81c5000124a1c70e287283881c30e30c06c3439f2e4d646b3c4eaa01969817d,
0x5106b730de000249488144f222512a88f4578fa09ed13c16d84487c43e41f30fc16dcb501f61998714c3a43caa600121c60ab059472e7a12f997ecba88bc38a06f000124a440a25511e38e1c40fa07c43e41f30fc0f0cb501f6199871460b1c604458725fb605058800088144f225422838961c2e3cf28c3361b30d586817b,
0x587aa5161d06f04846493409a5952c6620fb87bc3dc1ed2a930811060aa22aaa988b4aba2352b71876713444ac480004480e2a3e649488144f222512a88f45785b09ed13c0890b6d8785e1606050800088144f222422838b61d888553018044029acfda613001b0e55009854c1a60986e71460eb0e0e269d1172b0b49d29b1,
0x5826c3d52a2659100aee3fbaa60e267140df071d4701bc0deac60000448925220512a88f1c70e207143e88f804496a06660b8ad907cc3ee1f630fd85c9c04dda2251140003020e382d84f61400b69074c3e54c07f438cc391cb86f037a1be0e397502685d300049291028954478e3871038a1f42d40cccb641f30fb022260b,
0x43de66f32a99a152ca5151c190c38e1bd0de115554c457557116957445b55f099d55a27f55e9c4ce28889387b06987cb73058035510a76c3b69db8edec4054209e157273b3909c81624b18000112038a44b4408e3871038a0b613da27811216d2d41882c2e60e2225114b733909c800006041c705b09ed13c16d0cd1880003,
0x4ee055b05826e8e4272062030755083fc205107c44443e000492910289e444a25511e16c27b44f05b4b510b8371db9eb596eaad7d6cab695b7b7947c06581f6b10801c32e1a59dc0ab057d2ad8e28b841224e885940122490ab0e895365f32fd97888a400354018dd0f4c134c2869d4a89e14cb87603fe7f8440abcd87e201,
0x558446a56e0a955b671454209e1572c1d61c09fd57ac3b3899cec4ceaad444a2296e67213902c480004480e2a3e489688144f05b09ed13c089310d8125fb1a50594afa9d1007002481cc1619b214509cb6a54d27893c8c190e188795f21fe103a20525aaf838a30e18767134452dcce1ec1a06a9db0eda76e3b7958510a9bc,
0x438a8f9925220513c88944aa23c2d84f689e2c505b43861c62d958883bd2fe30ac006b4c004ae3d47aa42428a139836a9a215a78982c9d10f8a2010f21fc5792a61884c1221f088884c1f920f874c8143fc11e99eccf467033519a4cc46633279940c8869154b192437ec416203069878455553115d55c45a55d116d57c45c,
0x5112b733909c81630b12000112038a8f9925220513c88944aa23c2d84f689e2c51b142da62285f801221c43caa61884c1221f088884c41f2050ff047a67b33d19c0cd4662331993cca06443219a4552c66f0fd87e83f2455553115d55c45a55d116d57c45c56111a95b871461c30ece2688944506054e4c4060eaa11624000,
0x471038a1c8181866a1136241c3183897661700005b46041c70fa09ec65e1400cd188ec2c44a224988a611308310ce7626755689fd57a27855c80008901c547c912d10289e0b613da278c4652b87bc3dc1ed4cba658cd07dc54b0804cd22030fc31110a284e1e70604b76a724428469880c3e22d2ae88b6abe2352b71508c1d,
0x440266910187e08b6abe2352b70e7627f55ea225630b12000112038a44b0b619810768558f80e5072660a5b231280121560b384d0be65fb2e9800c30261360eb0e000088144f225511e1141cb0e287208453f00449628c490079e64f26009521214509c3ce0c08f2479061130822f4e2871560ea9c8e168fa000492913c604,
0x4e6073161f031cb7611a0070cc4ac29bc3940d486525583b8156c1609ba1a8962910a9bd38785e02f6c496241cad8709e260b1c2d1f447037f224d4e4c474679bfd11488960eaa1185a72639531198762675569c50e2673b13c2ae44feabd58900008901c547c912d10289e0b613d8728c4b4cba95cfb8a9643b21d50eebee,
0x5112a8413c2ae4e76c1d000112038a8f9225a20513c16c6269808f42169618b12d87cc2d4679c98dfec4613faaf550827855c9ced83a00022407151f244b440a2782d84f66262a604441c511e99e8c8669154b07f8cde1fb0fd07e58945701a129ad5040032fd859cf28c34004b0d88aaaa622daaf88d4adc1422b04542ad7,
0x55301bf5ef2ebd7786484e7a73931e98e5832bf95eeaf11fe915554c457557116957445b55f23016240000e285b47d065f6278018e04031018005ce9870051892788ec8b24d7a6b52aa8a044fa24512088f44722080006041c713dd89c00638100c40600173a61c0146249e23b22c935e9ad4aaa24512088f447220989888a,
0x583aa843809c0ce42720000492910289e444a2b511e38889e0cd4f263921ca1e78ed49f700409ed8a6c48001a61cbe684e0ab1c4d508000925227911e3881c547c066a39408b0e4070ec520019890c201950bf000113c8ad08a1e78f221161c8b1440121410ae0564bd05fa000222511e3961c70e207143921ca1e0422ec50,
0x53bcc4e60eaa1000124a440a2791128ad4478e2050113c19a9e4c7243943bf1da84f827862aad04e88006629b13983aa845919c0800124a440a2791128ad4478e2050113c19a9e4c7243943cf1da84f82780043151890a804c39e1d0a200962931458a04c32528b3c58600c169132c0004763a01cfc08201738a30ece26c4e,
0x58d4c5a5a09d100004f689e00204fec59000127890e47301800800300000031dccefc76b13eb16000046b24f11dd6e203000c00518aac564e99c053ac9de6273075508000925220513c889456a23c71028089e0cd4ee63921ca1df8ed4c575b9121c8ec01e00b00022787733cf1da8f1427962b001805e01925091dd8a8702,
0x466a3921ca1e78ed68781c604598bc0096291c5183a000925227911e3881c547c066a3921ca0e3022c39062eb12548c9080c685ec2a071338a2c640001c6925220513c8954478e2908a3f06e91f81c9638d62e00305922c825a000093ec5a3a01cfce0270300013da27877e3c580204f6c5b0060b0057e00027b13e09dc4f0,
0x510073b5892c640001c60e2912d13c16d16d0a022783e81f80f807c465a1f59dccccc8e6630296428c49015c000145249e39f00b804c00662db164e0270260d1c813bc1410000e387144f616d0a022783e81960f807c43921ca1df8f1627c1c62bf8c1400862f800cc485cb0ca84a98ba713000492913c8ad4478e207151f0,
0x58265e862f31718b0463345112553444c127a7bd3c4a9e1aa8cc08a600e31d8cd035e9d262b9a3c46c9de0f3197ccbc46456c0a855ae71461c09fd57ac3b389899d55aa47380b068e1e8e95391db0eda76e3b796cc2225582b0a6f0b148854de9dc0ab60b04dd1c84e40c47627b13983aa8413c2ae5470aee5782bc9180879,
0x41609ba6311c84e40c38389a75989cc1d5422c60000448925220513c88944aa23c5b428089e0cd47e03ee1f59dcc720394631b1200069872f4174d0a2912484050c268c3b389800249488144f2224c083888f80cd471ac622f405058ba00938a307400124a44f222511e3881c547c066a3921ca0e30720c61004a0198be141,
0x4010c653011e842d2c31000492912a60441d8e558c800c15c8b4891e4cb00011d8e8073f00b92a800cb235b8b1593bc9d31ad0d286a63340072dc0660c162c895f53c43b71d13124be85e2307800c79cc133ee267d8908793cc3184e28c3b3809c08e06c1a38783541d0a723b61db4edc76f2ac158537858a442a6f4ee055b,
0x53b618f3100a755a8463345112553487221f19fc43817e0ad8594c1e5f32fd800cc223d81e709fd57a713627307550827855c9cece04aee5782bc9180b1200007151f244b44f05b450113c32f21150a23f032c19687d67731c88458c16c6600300e006e4ab0002d00064b3f62c9c04e049d400013d850113c3c39e04f2077c,
0x533ec2b3ee3198bb41373c79e398c61c154c30884ceaad389b068e1ea723b61db4edc76f2d98444ab058a442a6f4ee055b05826e8e4272063226ed88ec4f626a91d89cc1d54209e157227f55e9ced470b1258c2c640004480e307151f244b44f0b6850113c1f40fc07c03ee1f10f987c8b511f6319c03cb2301a121c954c65,
0x400028089e1dc0ef078700409f84f8278635801809e02000f80789c44870000a0050479f3b980258d4a9b1249148b886331c406a16240000e2912c2da3ed304844cf82c6960b27893a23bd0b297f0bf672160d000112a4f616d0a0232c3351c89824222c681dea788bf83300018038be01521a989c43caab533011658c041b,
0x4edc76f2ac158537858a442a6f4ee055b05826e8e427203c71e3ce760000e2912d13c16d16d0a022783351f68e44c148a645504598dc4ab01c00018d6b216363164e027024ea00009ec28089e1e40ef077c3c39e2cf3e0086368b3949c4c50002958e7c70100044f0f2077c3c59e7c01027963612ac06e0000032c84e02702,
0x4c52607301184d83a702487800113c88944aa26515a88f1cb0e207144f614044f072839108bb1bc00c04f02700e80724e225cb1b432a16d31418187b43c24f7a7906aa3360070cb93a21653000ef53c4c694eda76031e1860bf1884c30610001b1a185627f55e8a115822a156b9c4d89cc1d54209e157270260d1c3ced876d,
0x4b66111442b19137678e3c7a79151873e4dd3068e401524ef313983ab195892c600004480e3492913c89544c98102da2da14044f066a3f01f70e4422c00813c9e7cc14c716158f6879c628308800cc487133c71e3c00124a44f22b4c088451c88458ff0b2263811b56e4012591acf16e29dd4e8275432c16e0b305f58a0806,
0x4c223ce63886558e09ef1aaa79001ca8c543a954e7c7136273075508c1a38783541d0a723b61db4edc76f2c5221537a7702ad82c137472139000008901c6925227911289544ca2b511e16d16d0a022783351f80fb8f9a39108b00204f2c724edb1b031e17e0b6a918c20463303000cd143c2634106c892c2b3ee1c4ce429bd,
0x472211630531d53c4c691deb0ac79c600308800cbf627f55e9c4d89cc1d54209e157278e3c79cec0001c5225a2782da2da140154108a3ed1c88459614c741e7003cc1ec68001984189cc1d539000113c89508a1830c082da140465866a3912fe17f8c0060208b181962ac7353da9e94e835c1a59644afa3b71d117d0bc4003,
0x450113c1f40fb8cb03ed1c8b1dd5344492251a288c6a6f310063d5e6af557b2be15f28c058900008901c522305b4cbc85132c0fb4722d970889e758ecc6e14e8a5d5a8acf2319188d14686224910cfb872139016bc2185b3088a2158c89bb54209e157227f55e9ced624b18000112038a44b44f05b45b428089e0cd47dc3ed,
0x42b61362f9974c0066111ec0f398ea19563827bc6aa00e19727442cac740bf31ccf24c6f3c81e3cf1c78d4a28a115822a156b9c50e2ac3861d9c4c4ceaad3813068e1ea723b61db4edc76f2d98444ab058a442a6f4ee055b05826e8e4272063226ed88ec4f627307550827855c89fd57a73b000112038a44b440a2782da2da,
0x58c2c770e1b19c508ac1150ab5ce28c3b3809c08e06c1a387831c1aa0e83b61db4edc76f2ac158537858a442a6f4ee055b05826e98c472139030e0e26267556b191376c47627b13548ec4e60eaa104f0ab913faaf4e76a3858c80008901c60e2a3e489689e16d0a022783e81f80f807dc3e21f30f916a2c784edb1958d4c76,
0x583470f390800110289508a0e5871c4f616d0a0232c3e854e02e4b445a42d316a1a0c5aa1ca0fc07c03ee1f10f987c8b501c98448c16c790060ae456848f24100008ec4aa5ba1cfc02eb230032dc58ac9de4e98d0069435a1a98cd001cb701983058b229e22be95c076e1671d10e5cbe85fb2f11750006a816242da8f30793,
0x58767013811c0ce1e0c706a83a0ed876d3b71dbcab05614de162910a9bd3b8156c1609ba6311c84e40c38389b191376c47627b13983aa84324115554cb1858900008901c5925220513c88944aa23c2da2da14044f07d03f01f00fb87c43e61f22d40720c7a1a0003838433054c2788ae01c40b38e5c2705fb2ea174c006c13,
0x48901c60e2a3e489689e16d0a022783e81f80f807dc3e21f30f918f600c15c8ad091e48200011d8954b7439f805c69435a5918018afa5915b8b15881c4224ef274d6e06543338d006a6334197075c3e600e0a40578684a982f417e8ae08793cc900533e00f3ee2da98f2c483cc1e58f2a7943c9b1848aeaae22d2ae8e28715,
0x401e7dc1e718440065d309b05f8384c7354c1e498eec6f3c81e3cf1c78d63d19218f04555530a115822a156b9c50e2ac3861d9c4c4ceaad3813068e1e0c75391db0eda76e3b796bc2185b30889560ac29bc2c5221537a7702ad82c13747213903191376c47627b13548ec4e60eaa104f0ab913faaf4e76a385892c61632000,
0x5870c3b389b13983a7023909c814e45b3088a2158c89bb5422c60000448925220513c88944aa26515a88f16d0a022783351f80fb87ca8aa1c8b1f000c04f02700e80724e225cb1b42ca16d0ca9800c0c9db4ec31c077a3c20c786193de9e24f21884c303551980cd853a2970072b5159e3402319188ae068a3431004892443,
0x41aa0e83b61db4edc76f2ac158537858a442a6f4ee055b05826e98c472139030e0e26267556b191376a8413c2ae44feabd39dac61624000224071489688144f05b45b428089e0cd47e03ee1f2b1f53b6c65635063c2b61950b284d8c405f331217ecba600330885f87b03ce6399f70f2499f637a1bcf2078f3c71e34e28715,
0x511288f1c40e282db1f019a8e307283f01f3b1f80182b915a123c90400023b12a96e873f00bac8c00cb7162b27793a635a1a50d006a63340072dc0660c162c8a788afa5701db859c7443972fa17ecbc45d4001b04cfb899f62421d8f30c6163e0a755a846334488b0508ac1150ab5ce28c3b6273074e02702381b068e1e0c7,
0x476e1671d10e5cbe85fb2f11750006c133ee267d8908753cc3184e28c3b6273074e02702381b068e1e0c706a83a0ed876d3b71dbcab05614de162910a9bd3b8156c1609ba6311c84e40c38389b191376a8458c000089124a440a2791128954478b6850113c19a8fc07dc3e31c831fd8c287743810f8cfe21a00023e649489e,
0x418e8f653916bc21888563f3191376c62623b13d89cc1d5421c84e40c4d61db0e0e2627f55ea91c4f0ab9133aab4e76b1758c2c49632000224071838a8f9225a2785b428089e0fa07e03e01f732000182b915a123c90400023b12a96e873f00bac8c00cb7162b27793a635a1a50d006a63340072dc0660c162c8a788afa570,
0x4222885000220513c895456a23c2284f614044f066a8aa1c88458f2060b64092ac070000635ac858e434262ca760ae0c6a0c306542ca39709b185cc485fb2ea174c0069d43089f6c2fc3d41e726218e67dc3c9267d33cc6f4371e40f1e78e3c6a43d8fe2975679188d0a929112b1ed8fa9451422b04542ad738a1c54e02702,
0x42a45f12f8000d8d000f64085f98e67926379e40f1e78e3c69c50e2ac3861d9c4d89cc1d60d1c814e4c644ddaa1000124a440a27911289544ca2b511e2da14044f066a8aa4460e4590645932faad483c271589000038a44b0b6999d11ac824edb1958d418f0ad86542ca13631017ccc485fb2e9800cc223d81e71c094e45b3,
0x4e0470360d1c3c18e0d50741db0eda76e3b796cc2225582b0a6f0b148854de9dc0ab60b04dd3188e4272061c1c4c4ceaad63226ed88ec4f627307550827855c89fd57a73b589000038a44b440a2782da2da14044f07d03ef642989032e0034f797c82a800045684509ec2da14015411183930892c09908c700caa7bd3bc3ac,
0x40182b915a123c90400023b12a96e873f00bac8c00cc561ad0d286805912be95c076e3a21cbadc4be85e22ea003d3bc9d35b8000cf3235319a0cb8c5200e0cc0d553dc1536423120f307963ca9e50f26c61641b20853aad42319a2582423357eabf15f6afa1422b04542ad738ab0ed180701]

def c_S1 : List Nat := c_S1_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → EntriesSat a c_B2 :=
  autoCheckSeg_sound c_B1 13 c_S1 c_B2 (by decide +kernel)

def c_S2_0 : List Nat := [
0x6278dc76e7b755b74dbe6e91985910a7e5842c1d60ab04581ac0990cc4f460313548eb19000112038c1c547c912d13c2da14044f07d0c87630a1b50e843e33f885d900c3b6311c84e40c38389899d55ac644ddb11d89ec4e60eaa104f0ab913faaf4e76c85626a91d632000224071838a8f9225a2785b428089e0fa07e0c86,
0x4a1c7e403680000c07d502e15319802d764583f14d45a43f380006743343c6210104882c2d116906700bd64516901ee0020041638eee7713b41d94ec63563869c380011f019a210106a0b82d1b2240182b915a123c90400023b12a96e873f00bac8c00cb7162b27793a6b7020c8fc07cc3fe210102ce0270238180009ec280,
0x4fcec8f3bc1dc8ed276638732240011f019a16a908083505c16959200e45481634ec80023869d98ed277200047c06685aa41a82e0b4a0bc647ac98ea2a7660d29dce4000016d44f0fb07c013d95205a805c2a9323800e8143a99d40e9c95c3841c800002da89e09ec5b854964693a16680510000180fb67c02a40b4d918001,
0x4e4000016d44f04f654964a1f940020075a89c1ce1000016d4658fa47d616a0b480b854e16b0b7192650a17d0004fb44f0276236c0b00523839c8162c00022244f07d43903301818faa7c43e01de8b5833616ab2480100c205f02f41c85662c69df400470d38700023e03343b8a09106a5af68882e06640bc64883e00105a4,
0x592cc942478ae40182b4241000096c74062d9cfc0747013819c1ce12c1a39000009ec2da89e1f54f9a7db3ec1f10f8077e3b98020f0227b64b9490ec2080003b2559162fa4afb2394eea753843069918c943839c800002da89e1f54f9a7db3ec1f00f0227b3bd0b5192c00128d1f940f20000301f600b854e16cb25591a75c,
0x54f2a7753e29d54f6a7439f1c218347200000b6a2787d53e69f6cfb07c43e01fe0fc800813cb2680004a324f00c805c00664b9c04e04c5900013d85b428089e1f54f9a7db3ec1f10f8077e3b980204f878164c80008d649e5b880c002870100013da27879e3bf00204fac980068be85ee2ee28513f000274f27813b00b0052,
0x62787d53e69f6cfb07c43e000244fe2d42a43274ea800753b207165e70860d29dce4000016d44f0fb07c013f8b50a902d202e154993800c15a0abc90447b0002cf094c74039f806d64600664d3265930c593809c08e069ef4f23068e409dd00013d85b428089e1f54f9a7db3ec1f10f8079e3b980219360073aa1d454ecb2f,
0x49d881b46d81600a4c9e23b806400c02000f00bc90e4a164d9c08e0e7204ee80009ec2da14044f0faa7cd3ed9f60f887c03cf1dcd93e00740d1d70ea67504ae3274e107200000b6a2787d53e69f6cfb07c43e000244fe2d464f200c00e00164593c592a2fa174a57d938a7753ab230e0e70860d1c808ee01924980a40002da,
0x4fc02d42a901880b8ca400381f80fa00016d0b785a82dc16929419460073f2200c0024f164aa9d59182e94afa5792b870738430680002da8cb1f54f9a7db3ec1f10f800093b58b50aa6ca227780045d24f027620651b60580291c1ce4000089e1f10f8027d3b58b5594248662c80840004f689e1dc84feca027780045d24f0,
0x4fc000916a32a00beca3281149100600016d0b78f9a7db0048b500c6ca7651a060a488036523295944ca123bb26003070839000009ec2da89e1f54f9a7db3ec1f10f807f83f21f80f3c77e13eb298608a7528f30680002da8cb1f54f9a7db16a017594aa761920c4061654d297149c00270760d00005b51963ec1f00ff07e4,
0x49ec2da14044f0faa7cd3ed9f60f887c03cf32ac1480072a61d8400270738400005b51963fc0b500b85531690b600c4caa0068bdc5e02ee28513f000274f27813b0e9c0580291c1ce120008cb1540faa7cd3e21f00ee42d5654801c14a0a40409d84a98526652000594eca53839c200002da8cb1f54f9a7db3ec1f00ff07e4,
0x5954c95646257d2b87013811c1ce107200000b6850113c3e69f6cfb07c03fc0b500b800813f09e0aa6cad00012108d601f009800000c0083b39dc84f6cac6518200a48caa2528b100182b3241b25400095f646121191cc943a01cfc03eb230033269950ca5654b299940c9f4ee9c04e047033839c213de9e44f13068e40000,
0x4b5ed266888cc81700bc6580008b5c5a81ea0f38c326110019704712bc33f5042c15e00044f0450174875453182c22c5a868334c5a72333657817d9465022921f99948cad64d3165950ca538427bd3c89e260d1c800004f616d0a022787d53e69f6cfb07c43e00b5195c00024211ac04001400332b00c805565194089d8524,
0x513c8954478e287e0dd27258e407243943059f8108acb23058f180065a42ea03f872e0085459fa0fd27e7000220422833a19a2268c161163e69f98b445a42d316a0b5833219b02f59625f81db85599220091c88634ba462100197f077e5940011c3582600044aa23c2283961c70e207151f019a21f87203921ca22a8c16771,
0x47c088630584585aa54a13c1e050484ee2d7168817acb46589fad9605a86578dd86763701b08cbd2e69714b825bd2dcc383869c39826c1d000220513c895447845072c38a8f80cd10ea87e1c80e4872889a45322a8c167cd3e01f80fcc8443b89facf967f32d7b2cc2f0c4900498458b83ce38a3075870713000071a494881,
0x46ea32d0071da946e008411041020a1010801698004cb41b68da8e1a70e3879c84e9c00044f223c2291962a819586685aa1f021d514c88630584585aa54a13c1e050888242771e44ecc7993f596b8170d3165a83a8b24a6a1db8e74bf05de00197cc2aca2451b9fb0fce70e390a6091a074e589800111e1148cb1540cac334,
0x597200e3ba1dc4e1e0008f816a8b5c5a42d316b066ecb80041d88eee7683b29d8c01ccb63871c3ce4200008a46586685aa43aa2a8c1611616a954cb5c5a42d316b01780b719b32dcc443d800196c8b8210f1c480210445553b5a09cef43771961c38e4200008a4658668875455182c22c2d52a996b81780b719b16a596ccaf,
0x401005d13c154cf0277b42220904facbb00404090447e93f416a8fd8cb965c0db86d836b65a9c38e4200044f223c2291962a819586685aa1f021d514c8aa443182c22c2d52a509e0aa678142220909dc7913b31e64fd65ae05c32e996e002386b2e0e4200008a46586685aa43aa2a8c1611616a954cb5c0b82d21698b580bc,
0x420810508084006dc36c1b5969cb508ba65d32cca7e4f729c0c785d831926711bc8f84c416a8aa800000c2471d0ce8474102100a00380143809c0ce1e721609b0740b609004b9d3c9d805239014c4114000440a27912a88f08a0e587144f689e1540cac3342d50f810ea87e1c80e4872889a45322a910c60b3e69f00fc02d5,
0x49d8ca93a701600a4cae4ef32ad3c49e44f78f9c7e441a2109000818a9a52a1c4ce287013811c1ce127214fea7fd402c1a390322189cc1d5422c600004480e3492910289e44aa23c7142da14044f0cac65832d19706685aa1f00fc1b8e65e6e7b755b74dbe6e9392cccc3901c90e511348a6455199197800e3b59da1520822,
0x58d49de27832a59569e43809c08e0e05827601493c29ef60d1c8000088144f225511e1141cb0e289ec2da14044f0cac3342d50f810ea87e1c80e4872889a45322a910c60b4222090fc07cd16a954cfb67d53ec1f1197a00024d91d805e01700332ed3e8cb21748be861200d17b8bb89de50a27e1479934c590009d3d8d44f0,
0x4e0e72027601498b2000440a27912a88f08a0e587144f614044f0aa065619a16a87c087543f0e4072439444d2299154886305a1110487e03e01f345aa5533ec1f9401027a13c32fc00251b2958c0c62249d25980000c00622a99f60fca9f550031ac006cbe000126c8ec02f00b80199762e917d0c249de50a28f32698b2001,
0x4cc432c30416b9982b2301300ec95449325c03a41ac0f654802d418c59a2af9634af256c5488009516a8d1b28cd92e29704b71c34e1c0001400a0a3e03342d5209d05e83540f20c907432c41f2148b587cd2d21f14fca0092d7b30000251b65d8c0c9244a624f000197c2ba0063168e867423a080ec0680300031c04e04703,
0x510289e44aa23c2283961c513d85b428089e19586685aa1f021d50fc3901c90e511348a64552218c168444121f80f9a2d52a99f6cfaa7c4661b3013c69f34fc80009ec2da1400a0a3e055019a16a904e82f41aa07906483a19616b0b5e7cd2d20024f8acc25481fb11ee8f547a23ccfb672158b800088d19619a16a87d8392,
0x546e74f27601493c274e60d1c38e1a72139025792beb9d58a2c556ec000440a27912a88f08a0e587144f616d0a0227865632d19706685aa1f00f907cc87543f0e4072439444d2299154886413a0bd06a81e41920e865860b2d621107188242d79f80f9a2d52a99f15988517000b2f49e070702c01dc9d80524f0b068e40000,
0x4b588441c62090b5e7e03e68b54aa6cc654803581c01002be9624b4e00217d95e8a1634b5489c340011f019a16a905e8321962110b5ea4b05e154c0ba7d466296201c435524f32fc0008c646280c16a6a0806b253d520a0905a8318abe5792b600098b2a8d6610cd93c670138127cd3f29844c2a3491a8a91545a5c52e096e,
0x417855202eb31d5200e90700400b225892d3800861458e28f8d71986cc500093c198870702c01b00f8a91545a5c52e096e51b9d3c9d80524f09d3983470e3869c84e40000440a27912a88f08a0e587144f616d0a0227865632d19706685aa1f00f907cc87543f0e4072439444d2299154886413a0bd06a81e41920e865860b,
0x472c38a27b0b6850113c32b1968cb83342d50f807c83e61f521d50fc3901c90e511348a64552218cc0827417a0d503c83241d0cb0c165ac4220e3104882c2d79f80f9a2d5664800091848215b8ad00000060041de0ee64f56640008af45681a58ceca144f717b8ba801a2ee27e0000aa855005d20bd0485af3e6a904a9054a,
0x48fa000157ad4d41095b504b3201ac0c806895e4ad8573658000868e33b546b300a0a4f827814b4002cc74781f6903281b6632a45516a373a793b0e9c8db46a234810a06602d81600a4c1d61c1c04e047073849c34e1c7214f9a7e53089854c3a5b92e09714f0b068e403615ceac5162ab7658b000088888144f225511e114,
0x46c2a8b4b8a5c12dc96f3871c84e40b16000111112a88f08a0e5871c3881c513d85b428089e0cd07d487e1c80e487288aa330209d05e8354192148c165ac41620c0b5e7e03e68b50a9eccb0060ae4e8073f24780180000325b32cfd8cacc864c1c04e047034ea80009ec28089e1dccef67813bf1e784fc7783be1dc0010cca,
0x403e01e3811c34e4272000013d850113c41aa068178337004a7a199801e59180d090e4aa66532c01b80d119d9604ae64f81a80d1d03805c28a141800e0013ab1491946c8c08a83886b80e906b0320b6a5882c71634af256c00116286fa8f01aaa7b8fb4a7627e1d7d2be95b4ad25645fa2f21771c08e0e708386a61d3c2c1a,
0x41e40e20590308ae85b62cd9658b125572b39c04e0470362c80009ec28089e206906483a41f214904882c19b8020172cce003004c0804715b8932022a0e20590410b6c5892ab969c00456c064121c042ccc3811c34e4272000013d850113c413a0d50348324292110178337004b3340045572c682c81d2b702550019646020,
0x4f9a2d419b802016e7d53c09f6c4f2cd16570d5466c5882af838817249f23b000199ec5a3a01cfc02e70138180009ec2da14044f103c8322d79f00f9a2d419b802016e7733bd9f54fb627b66800305722b424792080004f627c1dccef64ee278000d99e00c15b8abc91447b3a01cfc04601b00300016e4b665b8834422a0f6,
0x400ccd16680d701d234b06b0320b1c58d2bd15e4ad8002667316599a8ee3811c1ce1070d3909c812deb910000e209ec2da14044f0cb03e2413a0bd06a81a40f20c907483e42917f908882441616bcf807cd16a02f066ecd26570d5466c5882af838817249e23b00009460320170058e0200027b0b6850113c40f20c8b5e7c0,
0x4e0e7086529c8162c0002220b6a2783ea1c81980c0c5ac3e01f345a83363ea9f6cf9454c004279d3e0c5e16e3354ec252459782000011962a81f6ca9878116eb350a4800165193e59182ec4ae1f68e0e7083902c5800044416d44f07d43903301818b587c016a0cd8fb67ca02e1dc45b8cd3003b230eba7543a8a55961c742,
0x5244b155bb2c5173a0001c50fa4c006021c61698b503302a70cc8a9827e13e0b759ae000252929d9a8cd51620ad00187433a11d0406802800e1c04e06c1a39000008884f616d44f07d43903301818b587c03e68b5066c7d53ed9f28a9800813eb3580c4007280322c0022fa178149091c482651800191847c4ae334cfb4701,
0x4cc082f41aa0786586003011818b588441c6213104882c2d79f00f9a2d405e0cc0a9c336199336991895c66c1f68e0e72058b00008882da89e0fa872066030316b0f802d419b1f6cfd47f202e0b719b200704c8244a80539000949194670738400005b519616a1f6cfd47f202e0b705a4cd84a7a8254108dd46e2bad5d8921,
0x42283961c513d85b428089e0fa50ea87e1c80e4872889a45322a910c660413a0bd06a81a40f20c8c165ac41816bcfc07cd66db35d9acc594019d8565ecd959ab2946ec3701a38cec6b834b2d71698ae65662c715e8004560085040019a0bd05a802183470d387229124e9704b89df4e4272000011107144f616d44f07d2390,
0x416c33205e33740045703f50318ada00005d209cb50d12199b3700045742b6033c18ccda669332d522a8b664b0e0e1cae95752bad5d891f49024852449274f92a38e1a7214f9a7e514a8a44c1a61130a9871e7184431a6211ea18647225d21ce97780065c11c4b04d83a96e4b825c52de9e160d1c80000444440a27912a88f,
0x51483ce3088e44ba439d2ef000cb82389609b0752e296f000111110289e44aa23c2283961c513d85b428089e0fa50ea87e1c80e4872889a45322a910c660413a0bd06a81a40f20c8c165ac41816bcfc0cde66733355201002d38009522a8e3869c84e4000027b0a022783342d5209d05e83540d20c907483e429211104882c,
0x504e83519616b104882c4181688b4c5a82d21f0417ace200381c40a80532889394002ce03839c219bec1a0000b6a32c7c13f61f5c0c47da16a338594609429014f80002da16f1fb0fb42dc16a017d9c07615979d780011962a801885bacdf059a9a8ab67eb66eb370ada34266da784e1c9f25471c34e429f34fca295834720,
0x40b805f51b339400e7533a81c200002da8cb0b705a82d22a4b390164a9017202d401a55f1718b8866c4ea27800049ca74f3a701600a47073849c840011962a80cd0b5481e19616bcf820bc19802dd5203320310b559c600127f13940c005267083ad00a0dd4f429a8b0a5925459face0ec1a3871c840004f616d0a0232c334,
0x583496f3beaa44e1a72139015b0af23422b68d2caf435c2c700009ec2da14044f06685aa413a0bd06a81e41920e86585ac4222130b5e7c105e02dd52033203133999b03761b816b8b4c10a08000201642e4006b3905c62e217093a80a270960d1c38e4200016d465866832c4222130b5e7c119c0cc016ea903ed8cc85b82d4,
0x56ec0001c513d85b428089e0fa504e82f41aa07906483a1961800c045ac4220e310985af3e082f016ea90199339c000ccf23b1d00e7e017003315993011507b03881720d60642a4016a5b52cd16218b255f1be8d946aacc219b1530a5a51a278028810807602b801c0a8053672800594ace366f9c04e047033839c213e69f9,
0x4e40b1958b8000888446440a27912a88f08a0e587144f616d0a022783e943aa1f87203921ca226914c8aa4432228cc0665413a0bd06a81a40f20c8c16ce8252800058848401a008141206466bb350ebe75e62cb28d94e05103f01f0a044ed2923398e0270860d2bb11488a549125c12e2a913869c84e403422b68d70b1cb15,
0x450113c675a1097960008f80cb066c3873050e506683326751775500a4309f291ce2673b58c800038c44b1f836f910c38d67483199ce5562b600099c45971980d893c4cde4b7a5c52e096e6608e9c73a3911ea063479c5eb2ef1748c32621308800cb82a3b1c4b04d3109854c230752589394cba7c914ac1a4522a38e1a721,
0x50e2ad4567ab159044632311178cbe63c31a28113fe9fd3449a14cce654576a9414b69cc4e5a72927291f452a2915d8aeb5752ba445c2270f8075590e70d60d1c84e40455553115d55c45a55d251128a2a156b9c5187027f55eb0ece26267556a30189aa47627307550827855c9ced624b19000112038c1c547c912d13c2da,
0x51be706382a33119a8ce37fa5492a69543802c5173ab9158aadd80003881c544f47185fe3000f907cc65a32e0f88cb0332301465d9dab0e4b0a37ce0c7054baa3e4e4270c385a330dfe9523802e4400038889e97f87c46588f8b3b19d4848004b3a551ece854710707e83e82111038802cbc644280d40229d14b8a290fe878,
0x52a870020b105c83070d387b06962ab7658a2e7400038a16d44f5b8e65e1c61800cccdd21f20f98cb11f02d50cc8c0484441ac65904884c41616905a832f678311d89ec4e0000714c0838e0b68b685003341f433bd88e4411139a18d0ac4e000181071c16d16d0a006689006772395410b0e4b525a54129634b125851c28e0,
0x4dfe9534aa1c00e1a70e58a2e7562ab760000e2a27a3341c618007c83e632d19723e032c199180a32c82441621410605a42a5b3c55344012b68d088344fc28c8c045dccd850481e1664b305042cd468e3761b80cec6b800e1ba15ccb5c3382d31598b1c0022b39fa0ec68e5085040019a0bd3929c98e50731466a338dfe953,
0x47186661f31958cb465c32c47c0b54332301018104882c41816914822d80310cc59e6b0e6782330dfe95238033b19da41820bae440003881c50b6a27adc732f0e30bfc60033337487c83e61f11960b54332301211106a82442620b0b4854a16a33c8b020da00129a94105b43bd25a86ee34d5049d50ea295a4ac1c9d19a8ce,
0x506a82442620b10a08302d233d52b6a095041de8ef28cd4671bfd2a69543802c556ecb145ce800071513d1c618007c83e632d19723e03323010b585b033019cb3d00024fc27c10005dc33b54d282401c40e1a695e4acc5813b38008aee5673b283681a60ce05f1ca0e628ce37fa550e0070d387ac556ec00089eb71ccbcdcf,
0x4728387089b629af66666e90f907cc3e232c361865833267b256d412a081a20ce0ae6566001159c19a0bd00429a99e8cf33f1a3511a405b67933c4e4e8cd4671bfd2a69543801058e1a70e60e33b0e0eced20c105d62ab7658a2e740003881c50b6a27a3346e39979b9e38c2ff1800cccdd21f20f987c46581960cc8c04844,
0x4cac65a32e0f8a3e0d92199b3e198e0013a793c09d874e02d81600a47073849ca40005522a802e90480bc2d79f34f887c04178b559ee5686480cdd9ea3a71e30f60bd6a031ce8f50bbca014fa30699da3b71e726159d4c4e393a3f879241720c30719d83c830c98880006041c70e207142da14044f46688a66e39979b9e8aa,
0x4665196198152d9f2bd93a8a56161ccf72bd8d307ce3f2200103153440139495b001c0023b596bcb549f41ea0f3909076a3b49da11d08e708584081a80c66272a112143c81f61c34e1ec1c5c88002494881444a23c71c3881c50b685005522d61980f0227a13e13c09e43346e39979b9e89a2a80e5070ed8a3330f91b74dbe,
0x42da2da14044f46688aa1ca0e1d9f695b504af652e297041123511a44a837f233519c6ff4a9a550e008e44792c556ec000925220511288f1c70e2a27a89a1ca0e307243e41f31968cb8602199465865a2d567d25a9412a083aa1d452b4958466a338dfe9534aa1c0162ab7658a2e7400038a89e8e30c003e41f31968cb8602,
0x4cbc453229116553ca9b55a893c492c821388f247905cb2e197e0be061100197ccbb490a47f055829a131093047587027f55eb0ece262675569c94e4c72839892a0dfc8cc4669bfd2a49533800a5d59e46267729408aaaa6576a300ca81d522baab8514ac522f296d144cef60eaa104f0ab939dae456240000e2912d10289e,
0x514a8a2537918cd1222e6778a5d59e4626772514542ad738a30e04feabd61d9c4c4ceaad523b13983aa8413c2ae4e7672a26c9bf9624b19000112038c1c5225a2782da2da14044f4668cfc40eaf6400e82841525bd2ceb0e67d33e51e48e44719c219ecced67c0f48c166196760fb035c41820b90583c863c31d98d17bc65f,
0x46527702c515858c870b2ac22e98909bd4de26ed3748fa47623ad1d48e9449a2159f89524a8a3311964703959ca8e5070037f9bf99d64575570a855aec3813faaf5876713133aab5180c4d523b13983aa8413c2ae4e76b135c8ac49632000224071838a8f9225a2785b428067eb3ec01287f43c32099d263c5022805396939,
0x4a369b517293a51069b16273075508726616800249488144f222512a88f16d8e18c0039367f9bfd6e68cf00013d8502cfe5121d391a0b0e1f633e50ea63c20c105c82c1eb0f207888a6bde32f997953c459127aad4b9ac82138800d9085fb0a984ac2ce35519b2788f2c7953ca1e4d21472c00730598c2c623b79db8eda70f,
0x43981cb0e8072439064d326115955226128317745e813f39da3007d63ec589000038a44b0b6817c7d065e2a9b6f8ccc3910899de5a0000c5ec2dd0e7e30917d0018a4450e62b2fe82ba14760217ccbc25d42e9800cc206020bf85a0f28793487b0e187671303781fd3645390499c08e06b704e98ba49e29b35b8a7799fc303,
0x44fc79e3c509f0f2077800213c1a0800c15b8abc91447b39f808c0360065b922c59fc70238180009ed13c13f1e78f1427c3b81de00084f0001b40cc9a40822b0e715525df130ac480001c522585b422660b57e199510ed0254c21c95f286f43821b90da00092505c07d06661c8982c7e03ee331b405824a9861121b50de405,
0x45a51962a4195870c2782770e48c105fc1f00fb0cc432c68431458decfe000227911289544ca2b511e1141cb0e207144f689e1e787287911c8b41ce7c48d5c98088e4cc2d0000b6cef02796830019726b744a50b949d28834d89c08e4cc2d0000a005b627e13e13c5a0a0400031320fc00006819c04e049d467f00009ed13c,
0x40182b7245008ce0673f59e340c0007015919f800ded0768211d802e0066831c09a0ab714e98ba49e29b35b80b949d29b14ef0c0ca368834dab3f8e4cc2d62730755087143899cec4f0ab9150ab5c508ac113faaf44ceaad589000038a44b44f0e2071416d16db6f870c6661ca1de0226d094b73305448b1300011186685aa,
0x48a8654320075836ea8654c304888422a20890143a01c90e41a18d0abbc5ef1964c9a64c23111648b0456567aad5562aa960f8a5c4e226c1308f38c305f02f5177581a7840c2054029613e0048f342fe61130822ec8aeaae22d2ae928a8c044922511428a346b14e412654004d25713a270d3909c151c43eb1f614385f4bd8,
0x4012a8067fa615308c37684b41da0847600b8019a0c2845608a855ae2a556d9c5187027f55eb0ece262675569c093a62e9278a6cda0ab714ef0c0ca369b55b80b949d28834d89c9985acfe627307550827855c9cec0001c5225a20513c16d16db6f870c6661ca1de1a1457a1a5800905a56a47902f1a103912e9095554440e,
0x4bd05d30a8052c28613e09a115d55c45a55d099d55a71339da3007d63ec589000038a44b44085b47d065e6df1998ef27d31c6b4300065fb68005958a000967fb0d4e28c3813faaf5876713133aab51428a34e88b949d28834d8b0b59fcc4e60eaa104f0ab939db4280001c5225a20513c16d16db6f870c6661ca1e04718d0b,
0x4c54d0063786740129e067fb42d86ad0c2830bd1a142845608a855ae2a556d9c5187027f55eb0ece26267556b3f989cc1d54209e157273b441a285146726616800038a44b440a2782da2db6df0e18ccc394686b04953041120287303961d00e48721778bde32c9934c9845922c115956aab155489c44d82612f817a8bba003,
0x49128b145833f8e0470300013da27879e3c509f09e07793c0000da2245855899644d8415589000038a44b0b6999d116d1022b2aa4c9a261204ac480001c522585b4cce887687b0495faa9861122050fc87d43e21ed100a2f3d0b0c5a1aa8413c2ae4e768c0450a28c7d63ec000071489688144f05b45b6dbe1c31999a1c003,
0x45b683a05e20f90a481f2d7b4551e4cc13edac5c00044619a16aa32c6621c918207d85ae68a1cf97264a9591b449a22701381274c5d24f14d9b4156e29de181946d36ab7017293a51069b139330b59fc00027b0b6cef27806899f8000000625300c80002800030a084fc27c2781e000049f76890b1094a00c5918ad856ab72,
0x51248944da14c811a8833869c84e0a8e2589000038a44b0b68b6ccc488c43c222872ad181bc96dd51a0003f28cd0b5483a41f47c10a40b968baa4016c0fa07083641b055d2cf9618b0089244a0c0ca368834dab0b4e4270547100005b60bc419a07d06284105bb45800455e5468cd52dc89244a26cd36870d3909c151c4000,
0x548e8c038127453a62e9278a6cda0ab714ef0c0ca369b55b80b949d28834d89c9985acfe627307550827855c9ced6320000e3071489689e0b68b6db7c38668cb45c004d160bb9834514ac522f19dc426d1468a8530bd812d0aa86642e05cd2f92020c526073d0b1918627a048a25144feabd1422b04542ad754209e157273b,
0x4cca8323c6182cf968353ed9de817082c1f6b46c01082e4180d2c1ac0d707215e8af258d0012a4512470d3871c84e0a8e22870be985a06f44180005b683241a9de817082f05e34696ccd0409f97740069d42fdb41c2cac6f004b3fd86ace968c3441a1e3f66412c2533cd0e1422b04542ad738a30e04feabd61d9c4c4ceaad,
0x438a44b1c705b45b6afc1c60e487285fc43a844db14d7b1f20f887cc65c1f71988cca8323011de1a380eb6451649a34391644b240ba4a9512a8a29544ac520711508bc65432019dc3ae1b8109915d55c73b4492250a6408d3871c84e0a8e21f418d08a4a9b12494385f4c2d037a20d6240000e2912c71c16d16d8e510ea113,
0x476e3ce00613e461400f1680bb16784ba1e613093aa00068211d8fc073f01e805d646006683116d57c94538aa2491288a146ca57ce02702381a7453a62e9278a6cce1a721382a389a0ab714ef0c0ca369b55b80b949d29b139330b59fcc4e54209e157273b1e40f2479a539441824c3421ac319914953624958aadd9624000,
0x5412573473833561c73f0061c0d62ab765c880007104f616a0b6227854a2a709f89e06581c617f87c43e632e18089e40b72d220b09e8d1e3f00018000b9324f92252962bf15b0c0ca368834da9c04e04726616b41400028016d89f84f8779279b4740045932161fa81de66e50487f12e2a9868a346c73a5de60faf60a42d02,
0x4984bf75fd0b40568d1e1ce8390cfe5de2c6b23c878d021db8f388aaaa6031a2491288a146ba3652ba95f38734156e29de181946d36ab7017293a51069b139330b59fc3c80011c34e427054712c480001c547c912c71016d27b0b6ccb0afc1c6044db14d7b1f00fc07c83e21f319707dc6653011e049e40b805e182da3e344,
0x4c221a10d618cc8a4a9b124ac480001c547c912d13c3881c505b45b665857e0e307243942fe21d4226d7b1f20f887cc65a32e0fb8cc46654191809a4200807583a81cc0e508103fcb245aa4491c38e427054711484614c2d44180005b678142220d417ad20417002105e342064032818c56d2b61004c901c354c14004382f0,
0x51f244b44f0e2071416d16d99615f838c1c90e50bf8875089b5edba43e41f10f987dc602332b48d05a8396752169090a8f4c2a248e4270547124152149100000e385b6387301b489a3ec1f6900edc79cc2968eb44da38267556a2491287054712dc16e29de67f0c0ca369b517293a51069b1627307550827855c9cece4cc2d,
0x52bec2d3869c38e4270547100007142db13f09f07186001f20f98cb465c30102e10805a41960cc86700bc69328201f294f2d0a8246d29714b82c5173ab155bb00007142d616c1f9ca9854e13f09f07186001f20f98cb465c30121006640b72d7b49400458d3f383900000ba41a82e0b4432d692348483899720b90600001c5,
0x4e4270547100007142db13f09f07186001f20f98cb465c30120d41708404190cc9a500080708398fd058b2c9349860651b441a6d585a70e6482251a48c894491c34e4270547100007142db13f09f07186001f20f98cb465c30120d41708404190cc8670d2765c1dcd4d0008417a0b9a4a00244922511b08d9299023510695e,
0x5a6045658900011c2e26697915562400046d3885a5c45458900011b2e1e696914d624000469b861a58452589000119ee14695aa65722b9d5bb000089844621d112089444469516b86ec00241816491ea10b073950110609a3869c84e0a8e20000b6d06a0b84260ccda5258b548038d1ee8f4479b49d1289b5692322512470d,
0x5a7a464589000120ce4d69e118d624000482b929a764625890001202e4669d118562400047d3905a7246058900011f2e3e69c117d62400047c38fda6e45e58900011eae3a69b117162400071ca3c9a6a45b58900011dce3569a116962400047438bda664595890001c588e769911616240007152395a6245758900011c4e29,
0x56300000e59125a8c80058b80003964476a29ffd62c0000e59115a887fb589800039643b6a19f756320009250fc0ccc44a6a11f716300002240fb87291f03321829a827db58b800232c3ec2231988c1039219c16b9a807da58b00022783362d60fa88886063300e405b855269fac2d6240002268729a7c46a5890001210e4f,
0x4b5ad4d519ac480011f01f719987e03943321829a98a095bb2c540003e632e0cc84fc6022a70b607184f42d4352d410b9d58a00004f865a2a60b58c0038a1f20cc0b4c4f26a52c3972200032c15285a85a42ff13c07103e219709e9a92a245898000a902d21c30f80cac4ee13c17f0b4432c6a420096320000e5912da8e801,
0x47288414229120c148f80b6b5514a8b1800047c0728656333196089060a332354d4a6b1200047c0c1439433387187dc8885ac05b5aa4a52589000088c1c622407288947806a8a93162e0000e31f9088ed50525ac4c00044a0e31121c7e4464671e45a9ea4758c800038c880225b539476b1758c800232c39233298207e03ec,
0x5abaa6f589000088c1c5224392d15679d6ae29996240002248fbc38a81b0b6b56d4cab120000fbc8928410b6b5694c8b1200023bc89044a0e3111977cd59531ac60000449420b8edab0a6158c800249444a332b55d4beb1300021048948ce3f21f80efee346ab29756240002251f8089077f0e3b8d1aaaa5c58c00023e08f4,
0x40100628cb1fd8f947812a98e28fb654c0028cc05a86003f51f59ac6b535ce80005ac54c1f21968c0038a198169800677b6b12c8173a0001f20b586605a6300196871454c0019e2dac2a7f589000038a16b333adbd13e44b6b029cd62400042091289dc4460e389e5abea7158980008908d80e5b5794e0b13000112119c1cb,
0x489689e6df359c1c6586693000936a70d3909c151c40001c50b6c4fc27c1c618007c83e632d1970c040b8420169065833241982f1accb835ce800249427c16b19687c854c1c68cc0b4c4f26b2ad7d73ab7600019684fc38a1980b60cb85531990e305ac6001f30f90c045a82d31df0006d645ae2e7400065a1400b687c85a6,
0x4b965f03088924006bf13bf17ccbb491048523f83341560a684f026212608eb4647d83eb6982ab9a68abe152ab6d87027f55eb0ece26267556a30189ad4e44922511428a32990234aa40aa2a002696e070d3871c84e0a8e25b8a77860651b4da8b949d28834d89c9985acfd67f313983aa8413c2ae4e76000224071838a8f9,
0x53bc30328da6d56e02e5274a20d362726616b3f80004f616d9e01ad010d4ec8021a2611c0731fa0b62d202df9649accd28694b491912c901ea0f18c3260b14b8a2959eac569d34d8d0c67860f91088663e11db8f3950cd53691b48982441820b879175ebde32f9978342d2c69918cd53cab5695893d9042711e4aa6cc5c5f8,
0x4c0838e3b51e190f060b05e844066ed6c4b7a0b8fd070547100005b60bd19c0cbdad60083b89d94ec68923871c84e0a8e20000b6c65833219c168dad496e3f3a0b40100eb075039c1cc0e54491c38e427054711484614c2d44180005b678105eaaa9ad2d0359e344894c7e05918019a0cd133809c093a62e9278a6cda0ab71,
0x479c5cc308800dadcd6c2fa0edcb240e46b49c4ce282e9278a6cd3a22e5274a20d362c2d67f35a189cc1d542000249489e44aa23c5b687830582f5ade808609800072c38e30582f422ed6e4b81fa505e0086b5a248e1c721382a3880002db05e8cb066c33219c35b4006c132e6319071c5982b183c417071338a0002494895,
0x44f84f03c81de1ae80090b285900003961c70e207147861ca0e4870cb0b6b980202021002d30dc1ae289229ca20c12670e3909c151c400016d82dd08833219c0cb066cd7200420bd05c8923871c84e0a8e20000b6c6643381960cd8b5cd710070d6c6ba3591ac0d5c0005aa2d81e04fb65a269035c1ada0ba081158cb5438e,
0x4c789844c2800038a44b440a2782da2db6df982c16e1136bb21bd26ed4a68eb5d1a0e71338a23612bc9d14e98ba49e29b3682adc53bc30328da6d56e02e5274a20d362726616b3f989cc1d542000249489e444a2551328ad4478e207142db32d1998c003941981698722d755b33410e049d467f00009ed13c13f1e18f3c78a,
0x50f066630582f016e1176bbaa68808416326997da5ed32554aad44c22712eead6827c0096ba8d781dc5942c98efcc00d731f98e3824c17f3d09730b9661045e8a115822a156b9c5187027f55eb0ece26267556a28ca720934e88b949d29b167f313983aa8413c2ae4e763ed1f70fbc5d24f1441b0b47e29b31fa893d53cd2c,
0x55822a156b9c51870c3b389899d55a9d117293a51069b1616b3f989cc1d5420fc53663f54c235bc49ea9e69618f04f0ab913faaf4e760000e2912d10289e0b68b6db7e60b05bb5e110293a66083fda2a5a509686003321700b497358267f2314981cc0461338a3075124894382a389310000925111913c89544ca2b45b6662,
0x4522d4e39daab5572abd56db4dd592000224071838ae3f225b5e9a2e1990b805a582662930398080066111e7301d83e0026bc35bc4ceaad13faaf4508ac1150ab5c4f0ab93899c50e76c1d449225136870d3909c151c424f54f34b0c780000e2912d10289e0b68b6db7e60b6bcb5cd9fe1562f997ec0067a16bbb5d928a284,
0x51cc54c16b18007143302d309f09e465a6be09f1a549d11470b94a724e9616a6c511c883049800089044c5df90e979044a1400b6daf6009615849879a3c91e43034b9661145db1416dec37618b5e5ad024f54f34b0c78d674e88b94e4c539274b0b53669b1441824d9facfe6273135876c3860eaa10e2871315289e04fe267,
0x5b00c404d61bf89600001c7199cc0828016d2254f0c8ce19a3608c228881e5800113c6056c0a7f58389ac390b068e406fe258000071c28016d2254f0c60443a0cd1b006680fbac240008e9333a23c7e2d7f53f1fe960eb06582ac0d604d426abb5f400044a9251999afcd424cd2c1000044a925196dafabde3fab5280008e3,
0x4e20612000227872876a43c0e28c103861c60e2022ed850079e6475e3bc6b997d0bf85fb001b074e287153881849b0200044f22547287861c5223c2245fe300182870c3883010459b08c2b62e854071812c1e70f247901792f81730b9661130822f4e206126c0a9c800089e1ca47c0f8a33543c223071488f089b60c7d4634,
0x51ec3530070cc0ab09ba3b69dc117476e3b79db0e1e7213901bf8b149bd4428f1c79400032d1958cb828016d00184fc7c11f00cd44f83e41f30e29b166001c60e18a982d66c38ee4bf8d84001b61509e8514271848e4272037f12c000089e44a8e50f0c3353b521e071488f0891808c1060030536180121293f9173583a714,
0x466a386300b62994652459b2cd00024f927325612ae2ea17100005b47db0300b78f947c116e1535b1200127c1394fc805c029b61ce0e72037f0000cb465632e0a005b400613f1f28f823e019a89f07c83e61c5362cc0038c1c31531b104946b220511a60006a41f8192802b0032a1c93e94c4a58afda94702474a3ad1d8835,
0x49da5240000b68fb62de3e08b700c6d8c2fd800c2c8c136c43619b14c1d38a1c40c24b7019a1585378b714ef0d4c01c3302ac26e8eda77045d1db8ede76c3879c84e4058a4dea2153a09ac37f12c079400044f1968cac65c1400b6912a3943c31f28f823e019a95307c88781f30e2911e1126c5982070cd8b51ea6100011f0,
0x400028016d00184fc7ca3e08cd44f854c66b0b505ac4f36c7801d028b3018c930c0007e0020b52493e94c1678afda949844c1a1391f670860d23a91d676d3b71c84e406fe18b0000cb465816d0e5000c7ca1f10cd45b877e13e15319ac2d416b0f907143876c7014994a4e50000b6a32c7cd3ed9f54f8205d6c6814594607c,
0x44f89d04d612c154aaad56bb4c155cc1d6beb5f8e206126c0b5ec4e6ab955e800089044c0e2af2089489e14022547287866c8a139b149840000e523e0335300b64000e8145980c649860003f0010400ca8724fa5312962cf15f9c08e10c1a41aa3d86a600e198156137476d3b822e8edc76f3b61c3ce4272037f162937a885,
0x471839258ab64c0066102fd9fbc2f4163309000113c8953000e2db2400330817ecfde17a0b1b5f1b20d8f02e016ca744f8000b635b18d895b8a7786a600e41a8cc0ee058a2ac22e8ede76e3b69db137a9ba47b23ad10ad8269934ad56aa9b137891d3de9e2387a7958347213841c1c4ca28e13a896453e27d39034a96e06fe,
0x4ea00a40399c24e080002a80180ff079f3eb15305aed9623e800055ed616be00011c665a1981698c0078b0030020ee08e61c50f90a9827c16b36554a268a5311128b826201ec0e2431ec2b0004928cce16a30220690a26003cea3387c43e048204582225fe3040e45b280090be85e183a714388184800089e1ca1e40714388,
0x51748853b71dbced870f38213ad82c70b47d00011c61141c71968cce16a302225472876719a9f80ff078b3cf9e4000c76b0041dc04fc79d46723491cc8e41f10f8120838a0890459b304c40210001b2ad616cb00011c665a2a80cc0b4c6000301fe0f1679f3c800180107704730e287c87d62a6365ca96001516144cfc8751,
0x47c43e0482045db325e21d1103cafa6541a5875ca140013f1b0540824c400011b129c2aa6a59450eaa95b4ac0bf05eed970efaa604661e40d7af78d1265832f18ed180a515312a54c1084e0b88025b283bd1dd8ee42ce1640b117f0bf600338a1c4133299b06aa24d1488eb47616881f65b3088b64001c32e2ac26e8eda770,
0x4eda76c3879dc0b14558385a2e8b66a724dea6e91f4893442844554aac156bb4c155cd3355d34d157c7146abb5f533099933d90f9afc71030934ddaf627355caaf53a2d916bd2b2552ed3e627360583a0002240718394e3f44f0a0112a39419ab668d12233528b50545ec134cc26640004481c70e58cc86670b50e510a31f0,
0x4394e3f44f0a0112ad9c1f527f4c689ca452a289112c474ce313800038e33398105002da44a8cd1b3668952888cd276d411e71845b30d996c934ed778baf698ab51a64d2c5588a6956aa9e69589a53b6c591370931536c654ea31a93bc9d33811c0448c28c14f0a044b07354f7b545a5435513e80393c432e6c83058ede76e,
0x4c6863c6ce8fd87d45cd517aa0c25a7a1618b4f957a27355caa5d3309996bf224d3749bc000112038c1ca22549282d460427b0a005b43351cab67d3c824d6a8000038c4f61400b68aa0ba2223b678fe6a965f726600006670b50fc02d8d9d6323669376d9b60eb5f8e206126c0b5edaf4ac9139aae557aa9769f00008901c6,
0x29d112309f1a54d9e54daa79a56d2c]

def c_S2 : List Nat := c_S2_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a c_B2 → EntriesSat a c_B3 :=
  autoCheckSeg_sound c_B2 13 c_S2 c_B3 (by decide +kernel)

def c_S3_0 : List Nat := [
0x5572abd560ab5da66aba69a2af9592714388266133267b69b90b91269ba4dd96cc222885385a3e80004480e2b8fc22838e332199dbc84f61400b691283351ca1115b42a9811987f843821a584af78d1266e33fa301a60aae69a2af91485b3088a215778d3355d26600001c547c999dbc8dda19a9e40fc08e61f124102dada0,
0x5126885552aab55aed30557355dafa67b21f35f8e2061269bb139b02c1d6bdb5e959227355caaf552ed3e6ce00008901c60e538fd13c28019ab6880065ff2e08f00712d4153124ed7dcda06ccb4ed778baf56a34c9a58d2b14d2ad553ca9b4f1276c4dc24c12330598ca9de4e9a7458d470214609d053c28113e0960e6aaa5,
0x552270d45d00006685aa8f820bc17232c1970cd9064da3307800c79c6103f7a1402f4d7c6c781700b6b7129d13e13bcb70000b4c86a67286c6362556a47000720d44ded8d60b0cd93ca9ef4f12790e107071328a384ea25914f89f5aa07376953685b20d9f3b79db8eda76c3879dc0b14561385a2e94e49bd4de23e91ec8eb,
0x4e02702381a7456e072600013d85002da2a84658fb67ea3e91f58aa67663bf817db4eb3f24000c803400014044f0f207703be1e044f2da6000126c95402f5918018e027020000a0227827e3bf8010f0227c13c36956e47df0032dd1294d745b31c093a2b705b8a7740004f614044f0ecc79e3c51e40ee07786d20381520589,
0x491ac656d30c2567c2ff17a0bb063205b28a14189f253a27c00059beda84e81c1ce109e53811c980004f61400b68aa11963ed9fa8f827d23eb0170aa67676d48159b184ed0000b68fb62de3e09d9c0c6da815e803092a74300011c4e847410160051b4ada6184ad9967c2ff17a0bb063205b66f9450a0c4f929d13e116c9e5,
0x452a2881328a384ea25913e9cdd54aaad55caaf5144ac569b296d59ed3a342889d5a8d3b344a22445c0000e2af209ec28016d0fa488edab3f0316d6e80066d30c256e2da459f27785fe2f41760c640b6cdf6d39450a0c4f929d13e116c9e53812dc0e4c00027b0a005b45508cb1f6cfd47d23eb154cecc05f6d52c8c0484aa,
0x5b58c4e6c0b0740004480e30729c7e89e6d6b1953b6c6a3810a6853c27c12c1cd5a9ed5169536ad5a8d3b344a72911222e623b689af6d3e552aaf55ae27355cab25338d7e3881849af4a97627360583a0002240718394e3f44f0a01b58b3d4019f8db180016d536a52be95d4ae1c99666b356c6a7b13d29e54f11c20e0e29b,
0x44b0aa514f2b5ce0428c6a896cc2229e260b27444f89ef1aa80386685614de274c502ac13b69dc0ab60b04dd1db8ede76c387962910a9bd623a671afc722390b068e4073569535edaf4ac9139aae557aa9769f36b9b5e0002240718394e3f1c718107d04460b6b6c189c89844b00009eedaf62733f912e8950000a05b5ccfe,
0x445a22c00023bc7d06671f10f810a27e03cea4102d8b7a6d8b6617b642e33718883fc3d854c3665a8244a119879034c41e1f52c257bcd9f3451a24cbc63332f98d11808be6982ab8e029d462c9c4ce28d576beb4ad536246698aac44d2baf6962a78498d3455f2665778d3255a89b93bcd3355d2661a76ad414d276d8cac6a,
0x45b478189e0020ed677f332199d1cc3e23e01e40f3a9045bd8f982d6db3004855831e1670b117ccc405fb5a4aa0000641e31119747b0c134c28799a82a983899c50e44b0945f800089038e1f41dfe3e0664333a3987c43e04289f80f3a3e60b58f911028894478fb112a8aa1ca18007dcdb20ff19a5530a9658488c046668b,
0x4afa5700fa876438adb26c8319089442e0ff108c81e4025ef1a20cd4669331198cc9e650322190d17ed2e55334c155cd3455f1c098b27225de34cd57499806383541d09bb2d984453c49e419b27bc6aa00e19a158537876d3b8156c1609ba3b71dbced870f390962910a9bd623a6718347206d736bc0004481c7181038a3e8,
0x44e6ab969f2a5db5edae000112071c6040e307287d044a16d1118f2016c6da800cb925ff1c68f003662036a098f4cde93b6ccaa597dcd9f3899c51aaebaf69a2af952e9996bf1c893769bc2d9844510adae6d7800089038e302071839444a16d47c11a43e019aa4102d816a6da1310082da50033285934cae1ae0d2c684591,
0x583472039ab4a84e6ab954bb4f9b5cdaf000112071c6040e307291f03e82250b6888c7906db06fdb666436da36c5a5caa66abaebda58a9e126274c502ac169a2af9332bbc6992ad44dc9de699aae93305b3088a2153c4c16623a671afc722390a74583472069dab505349db632b1a84b0aa514f2b5ce04d5113e2af4e6ad2a,
0x517cdb569db4c55a8ab114d09a53b6c654ea34c155cd51380b1658d42585529c08e267146abb5f5a56a9b1232ebda58a9e12634d157c9995de34c956a26e4ef0a795aed3355d26614e45b3088a78982c9d113e2af53de3550070cd0ac29bc4e98a0558276d3b8156c1609ba3b71dbced870f2c5221537ac474ce35f8e44721,
0x45b44463ce8f982d4db959b0bb12ba4f067b816195c70760d1c34e427206d736bc0002da89e1f001785af3e21f60ee27ca4121f6d05e7d53e6b6e069857c0eb8e8cca85e320780011c666705c96bc2da60b1f684455fe8886dbb661b2442e33718443fc3ce54c3505b32d900f2069887e221584af79b3e65e31999f8cfa8c0,
0x5778d3255a89b93bc29e56bb4cd574998060031c1aaa722d984453c4c164e889f157ac1a19b0d5401c3342b0a6f13a62815609db4ee055b05826e8edc76f3b61c3cb148854deb11d338d7e5bf34b55442524eab6d9a60aae6be9c88e4272039ab4ed5a829a69509cd572d3e54bb6b9b5e0002240e38c081c60e523e07d044a,
0x489038e30207183948f81f411285b44463ce8f99b745d41cb9008ae06481a1070db7034b2be8e88bc4db70f9999c84614162e80242ce1640b13649b285fb2b490b800633a33718443701fe1e72621306a986a090fc43a2215849900cfc67d4603665b20db46cfb4b954c71338a355da56a9b1232ebda58a9e12634d157c999,
0x5a58a9e12634d157c9995de34c956a26e4ef0a795aed3355d266018e0d507426ecb661114f130593a227c55ea79066c9ef1aa80386685614de274c502ac13b69dc0ab60b04dd1db8ede76c387962910a9bd623a671afcc1a5bf34b55442524eab6d9a60aae6be9c88e4272039ab4ed5a829a69509cd572d3e54bb6bdb5c000,
0x5afc7223909c80e6ad2a139aae552ed3e6d736bc0004481c7181038c1ca47c0fa08942da2231e75b7600c1550aa48de74039f804db4a006650b26995c35c1a58d08b2257d2b807d43b21c56d93640894c6434410b83fc4232079009b6266a3349988cc664f3281910c868be6dcb4b954cd51381b1658d42585529c09aaebaf,
0x4e4272039ab4a84e6ab954bb4f9b5cdaf000112071c6040e307291f03e82250b6888cb506df000cb925ff1c68f003662036a098f4cdea2f49daa597dc713391266133200022423be3e0664333a3487c083b40f05a872816c6deb674cbc9380f20000cce8e60b50f9db78d9d32c190d2701dd0dfb6e9a62ab1134a771a5caa6,
0x4ae06111a10f398261c46a0aa6080443f110ac24c9067e33ea301b7adbc6cf8708c86d2e553096154a71338a355d75ed2c54f0931a68abe4ccaef1a64ab5137277853cad7699aae93300c74dda9c801c3342b0a2153789d3140ab04eda7702ad82c137476e3b79db188e99c6bf1c3d6fcd2d55109493aadb66982ab9afa722,
0x5a66aba4cc03001aaa724f130593a227c55eb06866c3550070cd0ac29bc4e98a0558276d3b8156c1609ba3b71dbced870f2c5221537ac474ce2df9a5aaa21292755b6cd3055735f437eb09324b6f9a5caa66bf1c88e4272039ab4a84e6ab954bb4f9b5cdaf000112071c6040e307291f03e82250b6888c16a6df975072e003,
0x47d02da89e1dcccc86671f10f80f223e41f30fc02d6881444a23c7d88951f73700696db82be8e883e65e2333b6dc84614162e80242fc1670b20588c1e5fb6c9000cad242e3088ce8cdc3ce609870c3701fe6a0aa6087e21d1109900cfc67d6c82a59b3e71338a355d75ed2c54f0931a68abe4ccaef1a64ab5137277853cad7,
0x58b2c1a390a7793a69d16351c80e0670214f0a044f825839ab545a54d3e552aaf5582ad76972a99a60aae139aae5a66aba69a2af952edaf6d7000089038e30207183948f81f411285b44466e085f98e6c6321f99f18269874c2a60d30421d6a0aa60e2671438ab6418c89bb391311d33872139036b9b5e0002240e38c088f8,
0x5942c9a6570d706963422c895f4ae01f50ec8715b8042e0ff108c81e40233519a4cc46633279940c88dbf584992437edbe6ddadf9a5aaa21292755b6c9ef4f20d5466c00e19a1dc13c458a2b0956cede76e3b69db182c9bd4de26e910a0e806a831c160c475de2ebd3389994cc34c9a58d7e6beb55d56aa9e3911c3c4dc24c,
0x5b22c3b61c0d0087e57033e07144422595529c4ce280c75390d4cb149bd19a158510a9bc2011911a5caa62079941a60aae211998da66aba21919c5a6aac22271a35a78ad863210b8cd4d3455f35f93767223909cddb5c0002240e38c0844c0e2a3e089444719a9e1a2785ad5a885ac7dedc20060b685b24d73a01cfdb4a006,
0x47d044a2239f14fb28d219a9d996a216b6e2800199e476238add0e7e01700980198ac702381adc0dfc4704e9b6bdb5c0003b31da8f3c27c3bd9dcdb880090a284b024e1262f3172c0065e21d115f4694c130000e38f8a1141cb2a901725ad4448e50c168781c50e30ef4dc3001aa05890c065b51e60f2690f4850a358aec62,
0x58269850d887a1a82a986e136418c842e0fe103c80466a3349940c8871338a355d75ed3455f2665778d3355d266018e0d54dda744668b714ef0d4c01c3362b0a6f0eda7702ad82c137476e3b79db0e1e58a442a6f4dfc4700dfaf79a60aae6992ad44deb09324b4b954cd7e3911c84e6edaf6d7000089038e302113038a8f8,
0x55aed3355d26601aaa724e88cd16e29de1a9803866c5614de2791aa076d3b8156c1609ba3b71dbced870f2c5221537a6fe238305988e99c6bf1c88e429e213eaaf552ec1a39bb705b5cdaf000112071c6040e307291f03e82250b696a2dc600484d82581270931760b960032ea0e5cae03406e2370d6b4b491fb1078c7465d,
0x5a5caa6699aae9a68abe54bb6b9b5e0002240e38c081c60e523e07d044a16d371db8640f0b21951b245fb0eb10b8006dc433718443821fc1e7304d530d410d40fd887e22131998f0cfc67d6c82a59b3edc5584af78c921bf69f34b954cd305571c4ce28d57695aa6c48ebaf6962a79b3cd3455f2665778d3255a89bd3de29f,
0x4c081c60e523e07d044a6e40e5cba85700018d00c221c21e7304d530d4120110fc442b0932419f8cfa8c06deb6f1b3e1c432186f9b8c00e19b1dc0ac255b3b79db8eda76c53926f13769ba442831c160bbc5d7b11da64d2c4ce2665330ab554f35f9aae71438989bdb3c722387a7bd3c8c1a390896453ed5039bb70554aad7,
0x5b98cb83b99dc80011f02d516b0b5c3376e5aa411e88f36b8a2491280008f80b6c1785ae1990cb066cdca6b8a0c105a7763be25cce420008cb0b6c1785ad6e4b7105f42f028714004ca2596952dc44f89de4e88ba46062e539313c4a364e9616a6d53669b144181bc0c6dc769f2a9555aabd139aae552edaf6d7000089038e,
0x5572d3255a89c5a6cac5145000038a3e82259978f3c7d4420a2351366676e7802428e1780b2858c2c45e1307301cbf6a800019c4d3a22e5274a20d362c2d4c2b04ce28daf6d7000071d24a440a22512a88f16d9f5108a3943058449b9c83047ab729b98dcb390a251b920008cb0b6c1785ae6e6a0b51e40008cb0b6cb5c32d,
0x44aa5d21c8800038a3e82259f9cee2841412982c2268871f70fc07c03e61f105c07c8afc332b7454aec1249da4c526092f4972c015feafd57e2bed5f40004848fa0cbc8553330fbdba0a8553e87e43aebde5f3aef0d18669327a2fdb3a41e64135fc89e99f4cf266d3349994cc34c155cd3355d34d157cd3c56c0a855ae278,
0x5b5e0000e28fa08962db2771dc4b448414128cb0c1611344399987dc3f01f00f987c43e43311959baac2257a80007d03f01f00f987c43e432db751530af657800007d03ee1f80f807cc3e21f21975ba6a9632819f881843b000238d1f07eb3ea05c0cc6dd254c06dc42663f33b2a587f443468134d958a28a3058f19a5aaa2,
0x4a4230a616b5a1106daf00007151f03e82258b6c9dc7d43b89689082825196182c22688747319987dc3f01f00f987c4dd754c2bcd5dcdd50000fa08962db2771dc4b448414128cb0c1611344399987dc3f01f00f987c41c51f21989bacdd109e2a197368a32990234e4c98251c19a17ae52118530b5106d68699aae9ba6dd4,
0x47c2dda54b1930c861c90df99a1baebd76972a99a66aba2908c2985ad68441b4bd5522616ec34b55442552e90e45b5e0000e2a3e07d044b16d93b8fa87712d1210504a32c305844d10e8e63330fb87e03e06ecaa58cd264932007e437a1b56972a99a68abe00007151b03e36ec3759ba4bde3342f5da60aae699aae8a72093,
0x54fc7fa5842c1d60ab045813765470dda6ec3741b9ed2d6992a8956a2551389778ba460b2f8b73875c39d1c88f19a66aba69eab70e7626755689fd57a27855ca28d3bc30328da20d36ac2d6d7b6b800038e0e2a3e07d044b4408b6c9dc7d43b8a114b44855420a09472832c416a0ccc16ddb56f99097781b400023a51cc8d8,
0x47dc3f032c0f802e2ddd5a7b0d4012c345ccb14171e84a424a1216d4ddb2c495d11cc0e0067899d55a29956989e15727146b42768a1c2fa037a5b8b783802a902a8b463692990234ad033b27c8bb185a883632165c6c49b213faaf4e76daf6d7000071c6040e2a3e07d044b440c7c05b67cd3bd13b8ee20b942296bc666ddc,
0x4728332305378152c6623f987b1bbc67e21ea649322b086a0b4cd57400022407151f03e88f80b6cef48451ca18287dcddf54c07e43ae1d60e986fccd264f321aa59bbad2e55334c155cd3355d34d157c50e17d30b40de88300007147d02db3bd0fb87e06580b60f81bbcbd73fa19a0a4230a616b5a1106daf00023a47d02db,
0x4f3c7d42d4210466460244fa26d1566676f08025870c3b6911e41ac0d4b54b2e94cfaa576e808ac44293b498a4c125e92e5802bfd5faddf5b534f55b8d4e133aab44feabd54b9c4ce2873b6e4228d1b2b703930b949d29b12870be985a06f441b6bc0004481c7181038c1ca47c0fa23e02db2a713d0f9a77a42296a10aa84d,
0x46646024820f88ccc3ee1f8379042ebd734019a0a4230a616b5a1106daf00023a51f03e816d8f887dc3f00b8b78dbbc42611e99a8d228be69a2af9a7aadc00007147d02db3bd0fb87e016b6f108b4d10d4b6cead68cfc44a6e790fdafe99b699aae84f0ab93899ceda76ad414e800038a8f81f4112d10265e16c15384fc4f4,
0x4a8e0a02a902a96e072617293a53629de181946d36a50e17d01bc9f22ec616a20db5edae000112071c6040e307291f03e88cb0b6c9e87cd3bd13b8ee279105cb7950ccd4b54c111845a21d10f8864d1468933eaa59bc6de2699aae91b2539049adc0e4c2e5274a20d362c2d6d7800038a8f81f449285b654e27a1de8f225a8,
0x5608b035810000cbc6661f8b7994fc7fa5842c1d60ab04581ac09bc8dd06f0b761a5ad3b5512b504aa29d2e91888c166116e70e447b03c61e72615bc0ddc63215a0b685b02d196f0b2e33b1bc0dd86d23801b125c5b9ac1f45d34f55b873b6a7099d55a27f55e89e1b90ab954b9c85124894451a36536475a2990234a8009a,
0x471c881444a23c2283963c09fccfa83941c9223114c6096f52a615beafa579abb95caae257000007d03f00b8195dbd2a9633f194086e40a000238d1f017032db7a0cfca9621cb789534c126f3228dba450e17d30b40de539049a20da60aae00007151f03e816d9de8f226660b81970cb066432b1969bcea7e3fd2c2160eb05,
0x4fa80b83331988cca16d1f60f9dbdc3a45df976969214a099800110288908a222911838b6f684c98a05da001b7adad09d117293a51069b1616b6bdb5c0001c72205112895447845072c2db1ca0e4822438a6f60559ae61622f997ec00038e44aa23c72c7861ca0e487141116f5800cbc46195a62d247423d34c025fd2fc000,
0x4be05dd6f637b59d23f32af00095163354b8a5c12de96e68a3535bd429713889b04c2acf55aaac5552d3a69934c5a5e4013429978cb064c32421c10ee87e11307903ba1c90dfb4b954c9456a7099d55a27f55e89e157271338a1cece1a70e3909c109e489244a35a0a8009a441b799146daf0000e3838c1c52259f105b67cd,
0x42da3e21f60fa91ccdf26092bec00065e33305c0cb465632e0fbdbe2a9810e8860cfaa966f1000038a8f81f40b6cef47911f805c07c03e41f30fb07dcdf013897c156a14d6990025bd886d43a2ef10c687b4332191a66aba133aab44feabd13c2ae4e2671439db7991460001c7071489688116d9998cac3e16f7802429a13d,
0x55ecdf36f7b7a5a9cde6451800071c1c60e2a3e07d044b3e20b6cf9a77a3c882e0ccc1706fa37b9bcedf010c90d843e67e33eaa59bc4df16e914385f4c2d03794e41268836f434c155cdef6f4b799146d4e0000e3838c1c547c0fa08967c416d9f34ef479105c19982e065c6f9aa603c865e5ef00011c63e81f805c07c03ee,
0x4d006686fa3799a5caa6699aae9a6aac269e2b60e1a70e3909c109e4892451a6d136c4ff178930c59e00c39f9c0d7f404100013513b4dc40241c04fc000662b274c5d24f138134156e29de181946d36ab703930b949d28834d8b0b5b5cdaf0000e3838c1c547c0fa08967733e20b6c1706666fa8864cfadf06ef2ba131aafd,
0x555cd3355d1c85124d682870be985a06f441b6bc0001c51f446585b67cd3bd02e07e016b6fc0008af4a8b1a5a5cd2e29704b7a5b8e1a70e00047c06687cd3ea02e104e82f2d7b7ddb3a8c045f8000cce3f00b8b7d80100c908903d0adc5b52cd04081fe3431be8d94b4a77d6e6800847620a0e30881016de30f69a40ce8649,
0x58707136fd09e157227f55e899d55ad4e39db6bc00038e0e307148962db0b6a2787141126fdb3fcf2a90a000492910288944aa23c5b689e1c9b7e9a4a1501d50f24be05f130880005ac2d82a61538fce27e13e1968cb888c1f222787143e62d782dc664840089b7e4b24d696e6b7dc3ea1d90e2b788cc464f321b4b954cd30,
0x40184d43f01cfc09004100da76800cdc4682b1596e29d34ef13fd7f4b703819c08e022e91818b945e2726278946c9d2539616a6d5362883049b4cd574d4e133aab44feabd150ab5c4f0ab954b9c4ce2871539db720e084f26d7b6b80004481c7181038c1ca47c0fa0ee67c416db7f1a32d7948830ddbd82a556d9c50e4cc2d,
0x558227f55e899d55a7013811ca9b5cdaf0001120c081c51f4112d1027733e20b68ccea9a54e2a915540b919820c908a5a22d21698b500bc6830e51a145aa3002278722770089b7f4f42009007854029a3aa1d40f347983c91e43144be05f1308a2f5bf6dfa61c37b487ed1064119f9b3adf86bfb7d5bca4c323d8b3c55e000,
0x4cce89e1c937f92bcd9567bb2851a4c6a65732acad235c1a10ce869635519800386685912be95c13a61f50ec87142da65b331193cc866064f2b6747843cd64287a526000f6a08f38c22d2e55334c155c7153869c3ce429e460d1c109e499a4cfb5fda66aba2c51e34f1c7903c931bd876c383899c50e7627855c8a855ae284,
0x4be65e22ea1890c060036fea7502fcc733811e498de7903c71e34e54c611422b04542ad713c2ae4e28715387a7918340c006383541d08eb3b61db4edc76f2ac26e8ac29bc2c526f510a7702d5840d4e4d9063226ed876c6261c1c4c4ceaad3909c109e4d9b13faaf4e76dae6d7800089038e30207147d044b4409dccf882da,
0x5a66aba0638354ed876d3b71dbcab09ba63226ece765614de162937a8853b816ac206a723909c109e4d9b13faaf5b5edae000112071c6040e2a3e07d044b4409dccf882da333a279bfe0412620019b4aca165732693de35c1a10d2c6aa5912be95c001cc591db8e8872e32e60b31a93bc9d3615a7442b61950b6b1a1bd65f4,
0x471c6040e2a3e07d044b4409dccf882da333b805a766886ae11280004480e29118cce16b3ceaded156e005b8b7113bc34a19a0d4c65c7280070d08afa5700ec8714c9e6436ce99f4442d41609800d50460362405bcf307963c9a43dbfcc3861db4b954cd30557099d55a2845608a855ae71338a1c3d3c8c1a4cfb5fc4f0ab9,
0x443a1fc39835054faa98110881c3f21d30df88f5ac068c33819a4cc464f3219a45b3a67e21fb7fdb20c642d9b7d94e49bd4dda214222d7f227b66d33e99e4ce266d3349994cc34b954cd3055734cd574d3455f34d5584d3c56c34f55b8945133aab44feabd150ab5c4f0ab93899c50e767214f23068e084f26d736bc000448,
0x4c9e650322190cd228bf6972a99a60aae699aae9a68abe69aab09a78ad8387a791834de606383541d0a723b61db4edc76f3909c109e45584dd162937add02dd846910ad3d56e36b9b5e0000e2a3e07d07733e20b68ccc65e19a96a82d6e022f7107400665c31136c9c002304eda7898cac166352744e043d81d6b04d3bc1f1,
0x4e2671439d9c84e084f2700b6bdb5c0002240e38c081c547c0fa08968813b99f105b41120b6380c0824c40033695942c9a65727bc6b834b1a10d5401cc5919730598d421d4e9a7793a27022c895f4ae067c0f8881446c1fc398108881c40121eaa6150c43010390983f21d31fe06fc47ade96f41a30ce267033519a4cc4663,
0x4e429e460d1c109e4e016d736bc0004481c7181038a8f81f4112d1027733e20b68224e0439500258821560b18588be65fb001aa018f2c134c2b50532e7f854c070842e1ef0f707b4c926803342a59c04dd03b81560b765993b79db8eda76c4dd22142340f0063b191bccc4761f2229a5caa6699aae9a7aadc13faaf44f0ab9,
0x51802266d736bc0001c51f41dccb602da2a81f90ccc16d5b71968cb05a22d21698b50d0668534787dc6642d52dd96f465c1f0381550cdd3436a1c1a020090ab05bc2c61622f9980cbf6003540304d30ad416f490f4442c646f329c937643610c8861bd0c4f67799f8cfa8c0701b4c155c27f55e8a1158227855c9c4ce2873b,
0x53789bb4dd221422210c07810d9bd0c4f67799f8cfa8c06982ab84feabd38a1cece1edae000112071c6040e2a3e07d044b3b9c7c05b45503f2199822616d70331b58d42360fe1a3ccdc44c215a7bd3c435519800386689db4ec274ce04230114087440a730339aa60860af954334d157cd3556134f15b021810cb7a5bccc4f,
0x5bf872138213c9a5caa6699aae9a68abe69e2b61a7aadc6a709fd57aa973899c50e76dc86d736bc0004481c7181038c1ca47c0fa0ee67c4703aa690c2862004a1b50e88634332191c0a4403449a18d0ad3b69d2b5159e29d14b9888c323d81ea3504ee0de921e8884b145616321560b665af2ccb798ede76e3b69db14e49bd,
0x425412239500256b45f05ed970c4e2249093849956aa9b2e5b4c9a5624f33098dd53c87a4c2a6083ce1a769635053dc9e131eb37d32e2390ff86c10147f8579aa61ba8dd30e1085c3de1ee0f69a40cde64934019a152ce026e81dc0b765996c81dbcedc76c47623ad1d288508d03c18c8de6623b0f9114e0670238053c8c1a,
0x43acdd3327adf9bd2a966f4382147021a10bb4c155cde644537600001c547c0fa0fca6660b60fb8ef478133223616dee0954c08203e41ee33a19a1a66aba69aab0842e21a00007147d07e51f80fb8f023e25b785c5c10d6424a20511a68d100035209a87e05ba3250e7e048015a76800cdc45b8b1593bc9d35b81c08e02152,
0x471c6040e2a3e07d044b3b99f14ccc16c705abe550ca982130ff037e23d3351910c866916f4aa59bd021d3400865c12dd8696aa884aa5d200197887223a2609b505a5caa66982ab9a68abe69eab704ceaad3899c50e76de6445000089038e0e2a3e07d044b3f299982d83948f80fb8ef482e3c09e4504a6647052be5530a86,
0x46724c325291ec59e2c3157803056848200015f49a87e05ba1cfc09004100d8d293b4b2300337118acb714e9a7796e07033811c046683531971ca001c3363b79db8eda76c387b740ee058a2b09560e165bb2cca6f53789ba47d22142340f006ab191bccc4761f2229a60aae69eab70e7627f55ea78d3669b86d7b6b8000448,
0x466c76f3b71db4ed870f3b837a487a2212c515858c855838596bcb32de653926f53789bb4dd23e910a10c078035486c21910c37a189ecef33f19f5180e0b6982ab84ceaad13faaf4e2671439da6cdb5edae000112071c6040e2a3e07d044b3b99f14ccce0c52b9fd8fea7f43f9aa58ca040e4cba6593289934c92645c14568,
0x489038e30207151f03e8225a204ee62da2a8199e27876616e09ed05c7914128fb9c1a00943121d10c686654c2be55344401131a18d0ad3a21c887559e4c30a2850852e2cf2f3186401800315a17889043a200015f49a87e05ba1cfc0900411a5276800cdc462b2dc53a69de5b81c0ce0470119a0d4c65c7281ea304c01cd41,
0x5ac068c33819a4cc464f3219a45a5ad3b69d3675544ad456799f84aa44a14e911452e43f2e91888c3261100197887223a21ec0f5079cc136a0b4b954cd3055734d157cd3556134f15b0d3d56e099d55a71338a266933ed7f13c2ae5a66aba53916bc2185b3088a214e168fa63226edb3627f55e9cece0e70839036b9b5e000,
0x465c7280070cd8ede76e3b69db0e1e7702c51584ab070b2cca9c937a9bc4dda6e91f48f644283c01aad7f6cdb8313709b3703b4c155cd3355d35384feabd13c3721572a976d7b6b80004481c7181038c1ca47c0fa0ee6e0e6d52050002d8c4f627a59b0ca54f108c845421f53607cc3ae1c30ff370037e23d5bf3760d10684,
0x4b320f04dd9c84e406fe242b6b9b5e0002240e3838a8f81f4112d1027723338b6866a3942d73841b3a64333e871444200046da3e0cce3f0422a0987dee0f6ce993ccfa1d9110b834ad033926191ec59e2af0060ad09040002be9350fc0b7439f812008201b1a5276800cdc462b2dc506a9d34ef2dc0e407033811c04668353,
0x4d106846b01a30ce0669331193cc8669169db4e9b3aad456799f889429d2228a5c87e62230c98440065d41cb8f607a83ce609b505c1e5701a00cb906a00e6972a99a60aae69a2af9a6aac269e2b61a7aadc3899c50e767073841c3d33ed7f13c2ae5a66aba60d031d1eca723b61db4edc76f2d78430b661112ac26e910a770,
0x4e4272037f121533ed7f13c2ae5a66aba000112071c1c547c0fa08968813b9199d08a3943f00fb9c24a980ff07e43a61c10df88f4cd264f3219a45a5caa66982ab9a68abe69eab700001c51f41dc87e07e01f705adc22daa5990005b12d8c4f627a53cacd8652a78846422a10fa9b03e61d70e187f95301f90e9870437e23d,
0x4ae067d7078885c249e21aa8cd8660e102c515858c855853926f53789bb4dd22141d00d5063b66d834d2e55334c155c73b13faaf4e406fe242b5fc4f0ab9699aae9b5cdaf000112071c6040e2a3e07d044b4409dc8cce2da709b12426c60f2e9800cc22ded21fb44190467e6ceb84479cc136a0899d55a27f55e9c4ce2873b,
0x581a3cd1e70f247906116f6314180edfa61c30edac02214a2899d55a27855c9c4ce287214cd266d33c89244a2365ad075a39014e41269d117293a51069b1616a4c12629346320800cd2d3455f09fd57a73b6d736bc00038e302071489688189e09f8cce2db1f785ad08ae1465732a46b834b2c895f43ea1d9331193c684d9d,
0x4896772333b85d53cd2c12798f07ead190a697c1bf6ded21fb44190467e6a7099d55a71339d800071c1c60e2a3e089666716d85b5c2c3422b6b734004d2060fb8503ea1c5331190da5caa6699aae8e1a7213902249128d686d7800071c6040e2912d10313c13f199c5b67cc1f785adc2ad4b691253d2e20095cd30a5a28c2b,
0x557cd3d56e1c3ce4272037f1215b5cdaf0000e38c081c547c0fa0ee46661f819782d6e19178140185a8830318000ee47cd16db8615301f90e9870c3821bf11eb854cd264f3219a45b3ae162800bc185a883031b84dafed2e55334c155cd3355d34d157cd3d56e35384f0ab96501bf890adaf000112071c6040e307151f03e8,
0x48dab720092c8d678b714eea7413aa2370fe87c84382064049c09b5cdaf00044f02e2b5e5b7ad916d0b7c1f5b86801c3301a00d24ab05702be9dbcedc76d3b626e910a0d5063a78988ec1a70c1038802a9a0e1abe5c22a9860910983f21d31ff0ff03821bf11eb7a5bd066a334993cca06443219a4517ed2e55334c155cd34,
0x4402c643b79db8eda76c44283c018ec3e623b0684feabd3899c50e767213901bf890a88a324b4b954c66f69a2af8ce8d355611a41a78ad80f707bd4701ed33434cd574dae6d7800089038e30207147d044b4409dc8ccc3f00b605c47c03ea16d387001c3421a01c3ce4272037f12140007722d11690b4c5a82d51f31a26e1b,
0x5a68abe69aab09a72ace69e2b61a7aadc3869c38e4272037f1215b5cdaf000112071c6040e2a3e07d044b4409dc8ccc3f00b638740121360938534bb05cb2f8000cba83972b8386d6b4bdb138893c492ab554f2a6da64d2c6959984c7a63743d304d30a1e70d8069daa69ee4f1a78532e1c411c88203fe7f8579aa60ee0599,
0x45b63ec1f538815301c10df80007d07721f80f887c83ee1f00fb16a2e1f6092bf40006660b81978cb465632c0fbdc3c00808d844c21010708316e8b6a5ac0010e006fa37268b9df5b9a23b1120828402dd0405a77ca7c5526f1b5a136c9b444a22491060aa04b3871c342170f69a40d046743379a00cd0a9670ca229a66aba,
0x52e29704b7a5b9a28d4d3869c39838721000111a32c3f019a1f84f986621f6199504e39241d82e0c10e2100484f42a014d2ee97c1bd8ded1360985562aa9138b4c5a5eab532c1931a6487043ba1f83ba1c96f92a61a60aae133aab44feabd13c2ae4e2671439db7bdbd28c00000e3838a3e8225a204ccc3f00b68f887c83ee,
0x5a68abe4a2899d55a27f55e89e157271338a1cece4272037f121443021970f10d9bd2c4f46036b9b5e0001c7181038a3e8225a204ee46661f805b56dcde432d0cd1c467ef001b7b0c325d41e98e552fe540441826800038e440a22512a88f08a0e585b67cc1c90e5114c60971100201e67eb2cc9fa4fce00266e15b5768342,
0x5c42c1f7110a5d59ed3a34288a08589d833736913a81fc10ea2010f2e2020090f55343fe1fe1921c3e9d34ef274443e43b1748c0c5ca539278946c9d2e186f7b0b536a9b34d926c510609360e311da5caa6]

def c_S3 : List Nat := c_S3_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg3 : ∀ a, EntriesSat a c_B3 → EntriesSat a c_B4 :=
  autoCheckSeg_sound c_B3 13 c_S3 c_B4 (by decide +kernel)

def c_S4_0 : List Nat := [
0x4d1e673337113086042b4f7a7913c435519b0cc1a68abe69aab09a78ad8133aab44feabd1422b04542ad713c2ae4e2671439da2491265584dd158537858a4dea215b5cdaf0000e3838a44b44085b466a39430017f0c046061f58e48f206631c81f3513e5af71285594dc5f30000e391328ad4478e5872879044f9fe0222e24,
0x4edc76f2ac26e8ac29bc2c526f4ee059907826edb209824c2a61c7a8d536f4a300e4272037f1214b5e10c442b6b9b5e0002240e3838a3e8225a204ee46661f805b56dc65a32c0cd47286641f5b89801212708e972cb86a827122d69692271127892556aa9e54db4c9a58d2b32f18ecc661e60d786993bc9d34e888d840a1fc,
0x5126d906d736bc00038e0e28fa08971f03330fc02da3e21f20fb866a39408b364c7d43e0331b89d59e29769d1864d0aa8211417513b03976d215c13a69de1a00cd06a632e00738958f44004392750c90a8610e87050f2926491abc1a5caa639d899d55a27f55e8a115822a156b89e157270f10c0865c3cc4f063a248ed876d,
0x51800001c707147d044b3b919987e016d32d0f887c865819a8e50cc81166c98fa87c0e29543374dc3cde90000fa0ccc3f00b81978cb43e21f21960cc83e03310f99c500036f598653a229760b2b3d3c4b4969d10ac4e26853372ad50ee2260fdb4c9530df257cb4c155cd3455f099d55a27f55e89e157271338a1ced180892,
0x48968812241dc8ccce2b54d21850c0862004a1b50e88634332191c52e261ea304daa643d63216bd4e49bb4428431c4643610c8861bd2de862799f8cfa8c070eb4c155c27f55e9c50e767213901bf890a0002240e38c081c547c0fa08968813b919987e0e2a1ff2a68c90ae80dfb8a1c4ed2e5531c84e406fe242b879bd2c4f,
0x58d470256a0a784f825839ab4edaa2d2a6a79a25b569ca44488b954aad76bdab25af427355caaf552ed3e6d736bc0004480e30729c7e3e971719f511221b716000071c6040e311203948f8716b8adc2ee0e6a7372152e0002240e38c081c60e523e07d0e2c53f1fe9610b075832c15608b0358138a800038e30207151f03e8,
0x582c24719b1dbcedc76d3b61c88e1e58a2b0b678b665af2cca795b1a9ef4f12790e42708383a6f53789bb47b23ad12688508884301e028e13289d44b229f13eb540e6ecef6d8230117caa5556ab5da60aae699aae9a68abe6bdab25af427355caaf552ed3e71734e1c5adae6d7800089038e302071839416d717a76d8ca29a,
0x47c48e63cf0f8104c3f07182cc9b54cd84f48a553d8acf14db4e95a868569d88acd14df222507f0c4066e00190b87b05f05ed9fbd0a018c0a7b529b1e09104810787d453a29cadc436265f5ef2ef0c680014ef2dc175e63b69934adb12d8c1a99ca1b20b094cca661a58ab54e891c1536835007367dafcd7d389aa78ee026f,
0x5332df6327b4c155c66969a2af8cf41bf321b675a5caa66d7b6b80004480e3113038a8f91f405b1538aa405c9541a14d1e2d516c0b445a42d316a0cc865a3338fc0f0ce32340888d61200047ca27ccce3f171888794fa1c50df99e8d1a68c321af79b3adf6445266133299b4cf00011b68e3483a3e47d016c3321968cce7ea,
0x5126885078035418ec4761f2229c5ee2e6bdb6b5af4ac969c38b44e6abd55caa5da7cdae6d7800089038e3020718394e332be8d283b2dc454c0d0043c1fc2b82f79c60b715de2779a643341a9aebd56a00e69609bc66ca9e4f7a791b3c28e14fb541a546fe13e2740960ad7699aae9a78ad86bdab25af4d38139aae557a998,
0x582c1fd4e886883461a94dd36b9b5e0001f42d147c03e61f847c066ab643c3b8d8c287a10c0b0c4000604925227d08a39571a800cb825ff1c48f01826d41000112071c66443a845072d1f041da0687dc8941ca38d0518db569509f53c4c164e8b8c9c62d7e6beb55cede76e3b69db0e4470f3b81628ac270b2cca6f53788fa,
0x51004f20890459c72a90062831018600005e47c06685aa1990cd9538e384f0869c3fea980d2a741c6c66b217b8d1c6a1a953926e9126c3e623b00d3949cd10b8868cf41a20d198c133eb0921f19ec524acc1f498c552c80d6953515a86d476a23575c6671338a1cd1b5edae000112071c6040e305b0ccf1f016d38dc34ea98,
0x5124883055024c0d2e373871c291748b8601a72854cade12e2aa04f2abc325098955821710d19e83441a33180f9161243e33d8a495983e9318b57488868354b2034530d2a6a2b50da8ed4456938cce2671439a36b9b5e0002240e38c081c60b6199c172e3a0c19859a940035f100007c865a43aa29c2282d62a616984f8330,
0x42fe1650b18588c28601609b8e57c8d6568e8bcca0e4031a31914aec1c606615bc0100ae056b8e08480b105790bc8a26642ac99acd261cd0fb06a44022432c816f0b2eb7154c0d7470077d1b10cbd2e0e354ef06953a25216e6b07d6e03031728c292be95e0d39c1585e53928d93a4aa4d68616a6d53649b147123651b0894,
0x510ae3a584a72939a63e6af18e04a0aa132d89c9570675145ab20cac26d55a19284c4aac10b8868cf4292566068834663054b2035a54d456a1b51da88d5d719b6b9b5e0002240e38c081c60b6199dc7ada408203081a2dae6d780022787663cf1e29574a9a5510cddc78d1600100001702db05d207d06684141882f1c76c08,
0x4178e3f39033b0e4298a48b1c88e247116bf38f47c61a231898c152cd5d406b4a9a8ad436a3b511c660002240e38c081c60b638f820200807038f020a10007215e0ad658c2d5b5a5c761cd0f008503721e90d908815309d34ef0694e1c70d1748c0c5ca7210d394e49e251b2749c81ad0c2d4daa6cd362883049b0bd88e886,
0x41ae00807883b418c0d30721660ae257e6b4b8fda2eb7111d88284021c60ed06a53bc9d154c0ba46062e50f9069c9e251b274b5a185a9b54da26c510606f5b6b07188e1d13871c84e40daf6d7000071c6041f419796b0b505b22da16f8b5e1f10f907cd13c1f82d14668e401979555b9a0023869c853620008cb0b6d0360b8,
0x40004461f42df07c43e41f30f822786621f80b686703ee6853478724608689b46da427c01f6390da801a8198000088d1963312d10670d061c91820f82e424f0869c3fea980d2a740352e364dd224d124e400e89c84e40daf6d7000071c6041f419796b0b505b22da16f8b5e1f10f907cd13c1f82d15c82dc417d3860a1c0ca,
0x43a270f3899c51aae99e21799b4806647208194c8486661f498d5c82b09406890047e23e34a0a995bc66513caaf0d1c2a256d19c850aac4336300cc8c25c55419484d0d2a6a2b50da88ab04e6a729abae3e6bf1c88e427206a3b8cdb5edae000112071c6040e344f066ae446558d706963421aa8cd846ed4054c1c81b5cdaf,
0x5ada7eb3f51f9c0002db19c1688b505ac05eb918162d6d2ada0c1b9adcc17293a51069b1616800232c2db40d0ce0b5ce456e22dc53bc34a19a0d4c65c00e70d8d2c3881d8721b908b2257d2b8057c29213a2fc979cbb27a16189e81228e343b81628ac22012ac22e8ede76e3b69db137a9bc4dda6e91ec89244283a01aa0c7,
0x44f2abc11f08fc4806941532b783a265271f09a1a54d456a1b51da88ab0719b6bdb5c0002240e38c081c689e39215200ec08d84642301172caaf08004e461c00d892e69714b7391454cd2a6a2b50da88ade386b5f8e44d4760e1c8536455244182a93bed680d536bdb5c000224072c7c11965a20cd05b63ef41d02e0670e47,
0x448023f11f194ccda66c3291a51c7c2684068a9939a9ca695300dabad476a2b511a86ade55838cdb5cdaf0000e388906040e33924ab6a90059a3dd1ea8f4479a3c9c8ed170d508ec41420154c07c83fed684da26c9362c1c623b911c82b096bf1c88e427204e52735aba80d323097155066c60199c850aac43470a895b4665,
0x5a82a723899c50e4470b47d000089038e19a8fb905c66444f2224728e4b54b193cca8d30557899c81e0000e385c16b0667225a221c945e73d0852586257d71a0d2c7d21d831aaa61c6c410217ac2401cd7e38a1c4cede76e3b69db0e4470f3b810b440270b2ada6ed3748fa4428354160c4761692c0e607283931bf9c901d1,
0x471c6040e38cd627a1701f119607c83e61f80fb4cb865a3333938012b6f427a14509c7143911ca866c00e3941db4ede7702ad82c137476e3b61c3ce168fa2b0a6f110a0001c7181066b13d1ca21e071460a726800cbc46111d10f39826a723899c50e4470b47d000071c3354170e5113c889305b9300065e23088e8879cc13,
0x4d0868833e19a552c67e6c8112488643d14e8a444e224f124a205534d7e54e2a7d56caca56ab4e1596d3a568b4ed5ac8a6475a3b14e45af08616cc2228853899c50e44726398a33119c6ff4a92550e007290071ca0eda76f3b8156c1609ba3b71db0e1ede952db4d958eaf90ff278982c47037f1c2d1f4892449b6b9b5e000,
0x51d68ec53916881f65b3088a214e26714391233119a8ce37fa5492a69543801ca401c7283b69dbcee055b05826e8edc76c3879c2d1f40002240e3866b13d1f70f88cb03e41f31970cb466444d2279154394727a56da96b2946a30559f21790c6983cc400033088f6079cc134c2b9357b627f4f4a7b13caabf11508c843ed34,
0x510a89344918dda56a9d724a8e0342dae6d7800089038e3020cd627ab441f70f887c83e61f83945506c317278a7452228a124aa7158caca56ab925374722385a3e80004481c7181066b13d1f70f88cb03e41f31970cb4664225b9412b6d4b6a523511a4c1567c85e431a1723079880c120033088f6078c3ce609a615a82d90,
0x54fcb08583ac15608b0200019782e06581f8b9498c8e4f217112886a43f3371a28cf067e6d888c5a6829b6ab34a9ca099f72707f9ba8dd354c2b5448aa9c69c2b2da76ad669f230d4b6d36563a6ecb440fb2d98444e4473039a92809b29e260b11c0dfc9e419b0038e5076d3b79dc0ab60b04dd1db8ed870f385a3e8ac29bc,
0x49d69e260b11c0dfc70b47d2249126de972928e03428a631bb4ad53aa5b69b2b1dc92dae6d7800089038e3020cd627ab441f70f887c8e546a536591d64e04669bfd2a6700275b0588e06fe4f78d5401c7283b69dbcee055b05826e8edc76c3879c2d1f458a4dea2151248936d7b6b800033589e8f90cb438a3001f58a98e53,
0x4c1e0031e7304d306c486a0b641870bdb632096c4fe291138892554eabf6aab4b8892d3432b992cc86688334aa58c98ae857388b43f61dd0e486fdca2a9c55b2b29a5eaab698aacda70acb69dab581aa8ea4dda9c8b661114429c4ce287223951cace624a04661bfd2a47003948038e5076d3b79dc0ab60b04dd1db8ed870f,
0x51268920d098dda56a9d724b6b9b5e0002240e38c0833589ead107dc3e272b352ceaa95b4762338dfe9543801ca401c7283b69dbcee055b05826e8edc76c3879c2d1f400019ac4f47cc65c3010e30a9ae55133b92d55e57d6980d2dba450a0009f8d3cad4928a2cd52b02fc17bb94c828407210aa68846663699aaec4f0c49,
0x4868a966982924c80bde572247845820d10207e836ce546f4b949470a9c55b2b295aad2d55234c956ed3b56b296da6cac7060031d14c8ea47626ed4e45a207d96cc2228b83899c50e447263951cc49408cc4671bfd2a49543801ca53c4c162381bf93c83360071ca0eda76f3b8156c1609ba3b71db0e1e70b47d1585378885,
0x510a89244998dda56a9d724b6bdb5c0002240e38c0833589ead107dce5712d975154e39769715c0c8834220033dda9295a6a5acc1caa56919d0fe5534423331b4cd57627862e85bc2f218d301983cc400033088f6079cc134c2a60dc96d415edb19050827f1338a74522271124ab0d57ed5522334d5a6863f34419c0cd2aaf,
0x57b6c6413f8a74522271124910087a43755fb554d0867c69a2a5975e63b570a47523622510c06b9caca9c55b2b295aad2c55034e1596d3a568a3ad1d89bb53916cc22271338a1c88e4c4a02702334dfe953380278982c47037f1c24e529e419b15853789ef1aa8038e5076d3b79dc0ab60b04dd1db8ed870f385a3e8b149bd,
0x4718e590bcb524c1e8d2001b3e5a946230c623a91d68ec3899c891988cd37fa5492a67003948038e5076d3b79dc0ab60b04dd1db8ed870f385a3e93069844c2984479ca720000cd627a65832d19707c43e41f3227915454c3058e31640e582a5a8b19487e43a82348148d4a72ab3e431a62000198447b03ce609a615a82d90,
0x42188853899c88e168fa0000cd627a65832d19707c43e41f322791548a62a6182dcb4d4946933e5a947ef0019880316e5847523ad1d8713391233119a6ff4a9254ce007290071ca0eda76f3b8156c1609ba3b71db0e1e70b47d260d3089851ec16cc2228853088f394e400019ac4f4cb065a32e0f887c83e644f22a8a9860b,
0x4c14e5c69509a849ee53726b6410a0c3172d2a7d56424554e34f9186722385a3e8e6a92f49824c487e67c2251a204665b3088b4ed5ac4453422a58cfa22153934e159622b2d7843110ad3a568b0495fa637695aa75c92afa57e2bedcae8a6000112071c60419ac4f568854c72d800cc2e7f00c23964c223d41e726154e45af,
0x510a000224181038e33589e8f887cc54d32e39780066173f80610c22e551ea0f3930ae5c72d911487e68433e2a58cfa22b110b049262afd57e2bed5f4e5731bb4ad53ad38565b4e95a2e4945329c8b5e10c4429c4ce4470b47d000089038e3020cd627ab4472eb95548485142730c4e4470b47d0000c0833589e99707cc54d,
0x488ee6054b1974fe61e26e9a63160a4186992add4b6d36563800038e3e21f20f982d83ee32eb97d0cca384ccac0da92b365cf9fc11fe18472a8f5078c9854c1b971a7c8c347516881f65af0861c4ce4447f4661bfd2a4700275b0588e06fe1752560a363001aa8038e5076d3b79dc0ab60b04dd1db8ed870f385a3e8b149bd,
0x4e6a4e039493ad82c47037f27bc6aa00e3941db4ede7702ad82c0edc76c3879c2d1f458a4dea21512489372f397c3529ba319b4ad53a1a30d20689cbae496d7b6b80004481c7181066b13d1f0b98400eb326cb2ca566027514a89a84be2531472a8d554ab25652b41124893384000038e33516e1548f3f1960301fe0a98bb9,
0x5a58aa069c2b2d4b6d36563b92512489345326ed4e45a207d95853788853b8156c1609ba3879c88ed876d3b71dbce168fa6d7b6b80004481c7181066b13d73139350a0c3172d0a7452e291127b4a9cc03ec20b98e8cbaabb54b34ccc84dda0f106d035aa9f5652b415aa24554e34b1540d2d55234c956ed3e4619c88e4a726,
0x53749bb4de26f94e47136aba661332d7e3911c2d1f4dae6d780008906040e38cd48943f17320a79a549de13eb55448aa9c69f230d57edae6d780008901c722538d17ae7e0731b6f5c6ad341113558d008bf7283949bccb085822a61470e6172f869c3526330d2068c344e5d4f2278866cc1600712808e07303941bf9a56a9d,
0x627844573336913bc9d313709784a424c14634a982c24754faa8d554ab65650915538d3e4619c2d1f4dae6d780008901c719ac4f08947c173289f13a2d2a60b091d3c4e6356cb4f0d2023c313800d57e5c169a0f6c712dbd6a0b8d444468046022fd4c4e52517a4ed26a24554e34ad53ad2c55034e1596d3e461a2491268a6,
0x5652b305991c20e12b350000b68aa11963f51f28fa47d63f91fe0fb62dc2a939a4cced330f9aaec4ec0000e3911c2da3ed6ea2ee1cd0a7d0ff07e8d1a68c33480007d065e1f30f88cc865a32b1960cb86620b81f811de9073cf0f807dc16b733b6913bc9d313709784a424c1230a31538a9f551aaa956caca6d736bc0001c7,
0x533621933ea61431a6201ec16cc2228852251a29a76ad60bc983c79ca7221f99f9a70acb59aa5752bee694f789bd56c29556809a956425f555094d54628e565224d124daf6d7000038e33500346587cc3e232d199c88e27e3bf09f02da3ed1ca0e28c161111c39f6c5b85ad66b0b485a8e6a192952c01a75105233619c8007,
0x557e27d4f122491263ea31a34ad53a41e32fb4c956e7133911c2d1f4dae6d7800038e33500346587cc3e232d199cf804473b309f8efc27c3c81de42da3ed1ca182c2223873ed96b9cd6648697100954e5d40e1896472e4fc2b80bc06804820001f8182a4974a70af45682ff6a594491aa0736c7336018e8ec3b79c2d1f4999,
0x4e26c136a09c50e4470b47d000089038e0e38cd4cc86672238fb82da3ed1ca2bfcb5e7d47368004a087e303300000c07d22a5017997e2d57360004a087e303339a99182f46d50c612ba95c734803906a8f63b8156c1609ba3879db0eda76e3b79c1c51caca129aa8c4beaaa1352ac852aad04f789bd56cbdb21719b83fcd34,
0x4e267143809c81aaed7d4cc266533699e6fb3991afc722385a3e849aa9f69a2afc4fa9e2732b4f15b229f4f789bd56c892449b4a9ccc24554e34f9186e494e8adc16e29de7312761b5cdaf000112071c60419a8f987c444a3b31df8f207791f00fb9cdcdb7698392d55e57d1328d2c1aa885001984479ca7221f99f9a70acb,
0x4c9039769715c154e1c31a10965956e6d73589d5cd04230a0b175ae61670c305e431a5fb30b983cc400033088f607a83ce609b5057b6c6421719b83fca98225111483c1cb1f510fc43268a343197cc9863433f19f5b3ae67695aa75a5eaab6992adda70acb69d2b45a76ad652db4d958e0c745326ed4e45af08616cc222885,
0x5596dae6d7800038e33589e199c7e07c02239d98efc76a3bc8fbcfb6e71327b4c03b2aaf2be8994696cab737835510a892126aa7c4deab66ce99f4442a7269c2b2db5cdaf000071c66b13c3338fc0f804473cf0fbcfb65af738383da5c5705538d084b2d38565831d10aa72000071c66a6671f8111c7de5af3e639bc8045d4,
0x4aa42d852539c954ed2e12cb83c9f85701780d01b8834a2be8764c9ed305578994a1206d0038264a7ecd8736323063c2f46d525752b8e6900720d5ce00c706aa2151ec7702ad82c137470f3b61db4edc76f385a3e8e0e7083900a39594253551897d55426a5590a555a09ef137aad91248935b8a7793b0d9d33e88854e4d38,
0x4f3c27c3b50fbc5b85ad3ea39d400e05f02a0148a044ec00094300da00016d01805bc7c016e1f50f9a05c525b9d00ec00728cacd86002ea0068bd85ea50b036b9c80c42f017713ec9f88b545a1c1ce107090000b68aa11963e51f605b87d43b91f340bae730069d48ea200767201b00d670838480005b45508cb0b700c454e,
0x4fc07da3fd0b700bee773f229dc0020076722d440dc06c0359c1ce1000016d4658f807d23eb1f605b805c52539d8002b5128781b00d6e74739896554ed2e70795c0680dc41a515f43b264f6982abc4ca707384094d54625f55509a956426f55b3674cfa22169c2b2c0001c754e2a901722da2a8211632c6671f81f0088e766,
0x5376a723b8156c1609ba3879c88ed876d3b71dbce168fa3809c08e1072012faaa84d4ab2137aad9a68abf13ea7891248935b8b6913a69d54ef36b9b5e000302071c66b13c32d199c7e07c02239d98efc7703b50fbdcf2510000b9d8e0e00016d4658f807d23eb1f605b87d502f0171cf0ca30540204a4055229300005b42de,
0x530ac1338a1c88e168fa6d7b6b800038e0e38cd62786673e0111cecc27c3b81e28ef216b3eda1e11183941c5182cb5ce7a2552c8c000a5524491f52962b6157b5285ee06d2851425cf0e7773a8d6801c8351ae16443ea662699aaec4ea9f1738b649b20c6421710fccd467c6ce99f444293069c2b2c18e0d507422151d68f6,
0x48046446972a9c72e2592b839cc68048215a003055e47b0001f816e873f00dad5400cda617f9448a12073036801c0d030928214799b0e6c6460bd1b5495d4ae39a401c835063a2151ec7702ad82c137470f3b61db4edc76f3899c04e047033839c20e4028e565094d54625f55509a956429556827bc4deab6449224d6e09d5,
0x40da0070341411cd830917a2575cd207b66f9474a3c8b545a1c04e047033839c20e4028e565094d54625f55509a956429556827bc4deab65b82755826daf6d7000071c1c754e2a901722da2a8045072d13c333911cecc27c3b81e28ef216b3eda1e11183941c5182cb5e05d73d80242701360938534bb05cb2f8000cba8b5a,
0x592ac8c0368bd1b5495f4aea571cece693839c213dedae6d780005b45508cb1f00fd47ca3e91f58fb07f23b31de4fb605c16e39f08045d83220e5da5c5705538d084b2e7309b12080122b40a3849c2a014d0061798b965f0157800c8f65e2000103cfc0b7439f806cca0b5500334c0744da655795f45fe2651a59448a12073,
0x4c66dda0f106b4342e6e73cb6913a6d2b54eb4b1540d2d55234c956e0c706aa21537671338a1c81aaed7d6bf1c88e168fa7320a39594253551897d55426a55909bd56c29556834d157e27d695399848aa9c69f230d3c4e65449224dc92b714ef39893aadae6d7800089038e3020cd47cc3e22251d98efc7703b539f400ee6c,
0x4e109e24f7b6bdb5c00016d154232c7c03f51f10f947d23eb1f60fe42dc3b58171d00c933f11f8c0024f1174a57d2ba95c38380005b51963e21f48fac2dc3b581705ac55373f93b00aa7615979d780005508cb1f00ecc2dd73f13b00aa761597b9f1cf6e7a6a0af6d8c8b3520f0fd87d442e13a9974c746323352aedb3ad33,
0x4e109ef45ab6bdb5c00016d154232c7ea3e21f28fa47d63ec1fc85b805d2a93a1064e55159482a00005508cb1f28fa47d602e9548ff42d5741803460230017394649de74d03b015ce128b5000154232c7c43ec0174aa42d37412cc0eaa0002a84658f9455216cba0400e05a02a01489f44ec000b9dd3e2e6973f81b5cec707,
0x512657d1a580386685614de1db4ede7702ad82c137476e3b61c3d10a0d55ef34c155e2656953999cc424554e34f9186df673235f8e4470b47d34c956ee496d7b6b80004481c7181066a3e61f11128f3c76b3ea1f69d0cd9d33119f43ea22100023e108a6671f820d11d23ef7428c1dce451f036b28c00ee837413a053e2e69,
0x5b5cdaf000112071c60419a8f987c444a3b31df8ed6e883f0316d6e8daf00044f0ecc77e3c589edd0ee4b632103c85c654337075c3fca980d790fcc7667e6ceb99dd0adda699964557635c13ab4b1540d2d55234e1596a5b69b2b1c1d08a64dda9c9aaed7d4cc266533699e69a2afc4fa9e2732b4f15b229f4f789bd56c892,
0x5548d3255bb4e1596a5b69b2b1c1d08a6475a6ed4e45614de2214ee055b05826e8e1e76c3b69db8ede7133809c09aaed7d4cc266533699e6fb3991afc722385a3e851caca126aa7c4a6aa312faaa84d4ab214aab41a68abf13ea789a78ad914fa7bc4deab644934a9ccc24554e34f9186b7073f3995c92720449adc53bce62,
0x5126daf6d7000089038e3020cd47cc3e22251d98f224f43bd05a9d1446d5b9004800113c3b31e78f1400813cba25ac2d905edb19085c66e0ff2a6083c1af1f50864cbe63b31a19f5b3ae67742b7680dad332849645576e861ae09d4a3c30925180008f046d0190058024006743a579d08e800070cd13a4d2b54eb4b1540d2d,
0x443a22110c9a28cbe63331a19f8cfad9d695aa75a64ab769c2b2da76ad652db4d958e0d547626ed4e45b3088a214ee055b05826e8e1e76c3b69db8ede71338a1c1daae99b6bf1c88e168fa7320a39594253551897d55426a5590a555a09ef137aad9a68abf13eb4a9ccc24554e34f91869e244927456e0e7e732b924e40e62,
0x4ef416b1ca0fb9d180090a2851c24e14d2f3172cbe00032f11c4ce280001c74928ef439408b21e111838a3ea2224718d74745b92c81e57d32a0d29a6000e557b9b43ae2652853255a962fa4afb9a44eae682118505bd6d730b385e431a5fb30798800066111ec0f3930ad996a0af6d8c842e33707f953044a20f06847d443f,
0x435a1a16a0b99da56a9d6962a81a5aaa46992add4b6d365639c3ce267143911c1ce109984cca66d33c28e565094d54625f55509a956429556834f15b229f4f789bd56ce7e21719a9a68abf13ea789b5cdaf000112071c1c755202e45b455032f47c0b545a22d21698b511961f30f88cc865a33385c0f804473b31e78ee2548,
0x5a6000e557b9d44cae7e000071d538aa405c8b68aa08452d516c0b445a42d316a232c6671f81f0088e7663cf09f0ed416b1f79f51d1a00e1a50d2cafa3a2745ad688046446972a9c81e25932813eda60062557801c4ca05c28513dd9b0b366d50be85d895d64639a44eabdb55d90787ec3ea6999974c74632609a615bb41e2,
0x4e4470b47d0a3959424d54f894d54625f55509a956426f55b0a555a0d3455f89f5a54e66122aa71a7c8c34f122496e0e7e732b924e408935b8a779cc49d34ea39f5d10daf6d7000089038e3020cd47cc3e22251d98efc0087478be8a14e840000b68aa11963f51f10f947d23eb1f60fe42dc3bd1f540bae8e0ec95f4c9e34b,
0x508a5aa2d81688b485a62d446587cc3e23321968cce3f03e0111cecc79e13e1da8ef216b02e3a4000e07902c0204a344f029301b5cf0e767473a35d18c6421719a9d1448f15c80305a04c200011d96e8c9439f805c00ce89063835510a8a64dda9c8ee055b05826e8e1e76c3b69db8ede7013811c0ce10d576beb7d9cc8d7e,
0x5a7c8c34f122496e0e7e732b924e40e62449b6b9b5e0002240e38c083351f30f888947663bf3a45ccedda746b4cdcf0abb73b89d53e2e7c696aa91a64ab752db4d958e7084cc266533699e6fb0a39594253551897d55426a5590a555a0d3455f89f53c4d3c56c8a7d3de26f55b39f9b5edae000071d538aa405c8b68aa065e,
0x47c444a3c31f50ef482e0b5ba49d18e8d4ae3a39d08e9063210b8cd4e8a4a6924c91a7df013008800c013238ba3d3a8e7d7442dc53bc0c706aa21514c9bb5391dc0ab60b04dd1c3ced876d3b71dbce04d576beb7d9cc8d7e3911c2d1f428e565093553e253551897d55426a55909bd56c29556834d157e27d695399848aa9c,
0x40ba7d47498541d165f05ed800c83c3f61f51788cba63a3190e898261e20d68685a82a98632103c3b242e0ff07f0ca064f33519a5a56a9d6962a814b6d36563a6ece267146abb4d157e27d4f139951248935ef34c155e2656953999cc424554e34f9186df673235f8e4470b47d34c956ee496d7b6b80004481c7181066a3e6,
0x5aaedf673235f8e44d3455f89f53c49d10070d4cb149bd4429db4ede7702ad82c137476e3b61c3ce168fa036001c0f27086cb25793de9dd38381d8a323037420a555a026a559097d554253551893553e28e5652249d2226f695399848aa9c69f230d56ce7e732b924e40e62449b6bdb5c0002240e38c083351f30f88894766,
0x4e168fa000181119c8e647c0fa066a3e61f11968cce3f03f023bcefe54c16b09f09e43ee1f005b5d2a00602000500264c8238b6b80002823b309f8f2000974a392d8c840f2171950cdc1d70ff2a603cc1a121f8884cbc63333f19f5b3ae925ef34c0afa2fb5578d2ca16265695aa75a64ab769c2b2d4b6d365638355376a72,
0x44d4ab214aab413de26f55b34d157e27d695399848aa9c69f230d3c48924e8adc1cfce657249c81cc48934ee80386a6e912c526f510a76d3b79dc0ab60b04dd1db8ed870f385a3e9b5edae000112071c60419a8f987c444a3b30175d2cd4a6c82f6d8c842e33707f95301e620f0fa843265e32f98d0cfa8eb4dd9db8e26722,
0x4c866696ceba55bb4d336972aed54e2757378964a3cca9184b33c94673e01900185722db014013491e4dc247136c000e947473a4d6cc31917a0bb0a70e6c59b024000e07903b1465b2c3034af2575d088b4695aa75a5aaa46992adda70acb52db4d958e7013811c0ce0e7086beb5f8e44e641472b2849aa9f129aa8c4beaaa,
0x49f44ec000b9dd3e2e81734ba5c0dae7674b3a45cfc7073841c813c4e651472b284a6aa312faaa84d4ab214aab413de26f6953999cc424554e34f9186ab6724a249126daf6d7000089038e3020cd47cc3e22251d99d30c933f19f8800251b181a57d2ba95c38380005b51963e91f58fb02dc3bf81705ac55374bb87c3fc1fa,
0x5c92daf6d7000089038e3020cd47cc3e22250b5cfb4e9c036ba65cece8474d27bdb5edae0000b68aa11963e01fa8f887ca3e91f58fb07f22a93a6d65e75e000154232c55216eba6800e05a02913e89d800173ba7c5cd27073842789d02daf6d700005b45508cb1f00fd47ca3e91f58fe47f82a90b580b82dc74c801c0b4052,
0x5afa9984cca66d33cd3455f89f53c4d3c56c8a7db2c7072be8d2c01c32e74c1560eda76f3b8156c1609ba3b71db0e1e88506aaf79a60aaf13294259548d24f7a3551a27e44af3a6c52aad0137aad84d4ab212faaa84a6aa3126aa7c51caca732a24d124720036b4a9ccce62122aa71a7c8c36fb3991afc722385a3e9a64ab7,
0x53a0e984af3a6c52aad0137aad84d4ab212faaa84a6aa3126aa7c51cd2a7330915538d3e461ab29ccae4939039891268926d736bc0004481c7181066a3e61f111285aee9d725b19081e42e32a19b83ae1fe54c069887e63333f3675ccee856ed34ccb22abb1ae09d5a56a9d696aa91a70acb52db4d958e0e845326ed4e4d57,
0x5b5e00089e1d9cf0277c3bc1df84f8ea1000122c8d6023009800000c7673bc00204f6ea059180489544726d700005047673c089f0012e9f59192a9b4cc654ea1c09b5cdaf00044f0f0e7813be09f0f20e9e59181409544e4632b6986503092a814793e0e9c18c8bfc5d853828913dd9547e446aa3491a20910398170e049ef,
0x40bc2d63ed8b480baea400011f08ee46b00e00600280000031d9cee076a13eba8c91ac980123a8545830317a276ca965192820c8c14a0790342cdc00e708384a7bd2b895d66fa2d4e40daf6d700005b455089e1f48fb07f63b3954c0bc2d61690174f022d4751000093c479017006800cea062cba7d3aae9e3809c093a0dae,
0x49f400164aba919189f03809c08e067073841c812b895d4af93a45cadaf6d700005b455089e1f00fd47c43e51f48fb07f63b3954c5ac7db752800092847601500598d6c5974fba79d463191748bd05d8538277b9b166c09002c3a8861251e3809c08e0e7204e82575b5cdaf0000b68aa113c3f51f10f947d23ec1fd8ece553,
0x40182e016f8b789c600023c9cf8034b2359dacf00d405e40182ac1000072a99490fc6508]

def c_S4 : List Nat := c_S4_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg4 : ∀ a, EntriesSat a c_B4 → EntriesSat a c_B5 :=
  autoCheckSeg_sound c_B4 13 c_S4 c_B5 (by decide +kernel)

def c_S5_0 : List Nat := [
0x5b5e00089e1d9c01000513dbaa00182d416c133c9b009b0509508a92c93000ba88560a7c23f1cf809204500d1c0ce0e7204f7a5712be4e9172b6bdb5c00016d15422787c03e21f48fac7d83f91fd8ece55316b002000a77116a1e044f2ea70061cf85882c31612c8c94eb3c3811c0db5edae00044f04f80080029dc4f00ea6,
0x47c465a3338fc0f807c43e51f48fac7d83f91fd91de7672a98b587c03ee13e002000aeaa5ed90787d4d4a32e98c9b201e60d3319153042e0ff07e8cd46696ceba551d69bb3b71c4ce4470b47d0000c088ce47323e07d03351f30f88cb46671f81f811de7672a60b587c03ee13e1dfc9e4ea90060aa855246f3a01cfc026703,
0x45522a801b91b09560007553164e02702381a741b5edae000181119c8e647c0fa066b13c1f30f88cb46671f81f00f887ca3e91f58fb07f23fb23bcece55316b0f807dc27c0043aad66cea7176129c8fa2c3157baa493c02e0033aa0e0470739027891248934aea5789d22e562cb6b9b5e00030223391cc8f81f40cd62783e6,
0x4e1e88507429c9bb4d3355d89d5d4ad2d5523a75d3628e5651c81a68abf13ea78912489314dab5452aad0137aad84d4ab212faaa84a6aa3126b4a9ccc24554e34f9186a9f732b991afcd7d3911c2d1f4e6252db4d958ed38565b4c956ed2b54eb925d30dae6d7800089038e3020cd47cc3e222509f0efceac39f003000c2aa,
0x5a7c8c35653995cc4893449003865ce982ac1db4ede7702ad82c137476e3b61c3d10a0e873235f8e4470b47d29c9a70acb724b6b9b5e0002240e38c083351f30f8889427c756a00dd000012850be9d0c49323b80a403200601792853bc70238393a45ca0122393aadd0a5911ae003865c5583b69dbcee055b05826e8edc76c,
0x41d0e646bf1c88e168fa53934e1596e496d7b6b80004481c7181066a3e61f111282d4eae6891d19298ea975612a5d3e8b1755b4ad53aa5b69b2b1ce027026beb4d157e27d4f12579bb4d2d55234c956ee85699aaec4ea5911ae3a95d3ae9b14aab404d4ab23900a6d5aa26f55b097d554253551893553e28e695399848aa9c,
0x4c6667e33eb675a56a9d69dab594b6d36563a6ecb440fb2d98444e267146abb4d157e27d4f13769a5aaa46992addd0ad3355d89d4b2235c752ba75d3629556809a956472014dab544deab612faaa84a6aa3126aa7c51cd2a7330915538d3e461ab29ccae62449a24801c32e74c1560eda76f3b8156c1609ba3b71db0e1e885,
0x5330d7e6beb55d53eaa35552ac956caca5682b5448aa9c696aa91a64ab769c2b2da7c8c352db4d958e0e8449224d14ca722ac2214ee055b05826e8e1e7223b61db4edc76f385a3e8e027033903999cc4e496d7b6b80004481c7181066a3e61f11129d5e0032fa184476e3ce6ccb5518c842e21199b9cd01fe54c069887e219,
0x51f4291565392533e0002240e38c08335225999c7dc8ef41a05add602c925b803040a0003a1aa609c41fe0fd399cce066975711ace8474102700ec028ead742b769a6659155d8d704eaea574eba6c01c32e74c34f1a6aad95618a7c504d344f7a79157e29b14a89bc4d425f129893451c27d6952789ccadf67322679336999,
0x54b6d36563a6ed4e45a207d96cc22271338a1c88522aca0070cb8ab08853b69dbcee055b05826e8edc76c387a78982c70b47d224912699f53134ad53a249757aa71c92daf6d7000089038e3020cd47cc3e23b3999c7dc8ef1f020d1d62d33331aaec8462782fa000cc223b76098f39a82c6421719a9376a723899c50e4470b,
0x53a09e260b1c2d1f4892449a67db5cdaf000112071c60419a912cece6671f723bc2d6eb40281391d3cc654efb6b9b5e00089e1e1cf0277c3c83acda6666355d908c4f00000e3912ccce16b4473ac9a6666755d908c4f05f4001984476e3ce6ccb5518c842e33707cc3fca980d30864c6667d6cebac06ba59069c2b2da76ad6,
0x4d0ad3a5689a25a76ad610c99f5a70acb0d318cdb3aeb45310925d5ea9c695aa75c92daf6d7000089038e3020cd47cc3e23b3999c7dc8ef1f03ad42fceb34ed863c2b6c5d2f9bac82ce1790c697ecc1e62000198458263d81e735057b6c6421719a9376a722d9844510a71338a1c89cc424954e09c556c2915650a755aae49,
0x489038e3020cd47cc3e23b3999c7dc8ef75b3acc63230917f94e167c51273b1f911b88d204881cc0daea574dacd446422a0ef873037021f54c0d70b22eb152db4d958e0e8449224ce40e624e8305866c5614de0d5401c32e2ac1db4ede7702ad82c137476e3b61c3ce168fa2c526f510a640696aa90c98d2f5559961a62ab3,
0x431a1562fd983cc405f3001bac8c22d9d6098f6079c66d6a0af6c85ec6413faafda68eb64dda9c8b661114429c4ce2872273109c556c2915650a755aa9d04f13058e168fa449224d33ea62695aa74492eaf54e3925b5cdaf000112071c60419a8f987c47673338fb9d6e1a175a98cdb3aeb453134ad53a249757aa71c92000,
0x58bab6f427a144e4470b47d0000c0833543c2278f8888f1ca0e287201163053ae98563d863418800065fa2e1863c2b81223c72248b661114429c4db20c644dd9c88e168fa6d736bc00060419ac6590e88aa3b3a23d12a7813ce8e45d7227f217aafccd6d34000071c8966675b285ad1dceb84edbacc31e17e0ad80242ce179,
0x5b26b6f427a144c26c1338a1c88e168fa0000e38c0833543c2278f883941c51e4022eebc62e859c2f218d2fd983cc400033088f6079ceba53916cc2227134f1305912489319b003865c5583b69dbcee055b05826e8edc76c387958537888563226ece4470b47d36bdb5c0003020cd50f089e4551d9d11e8951c50e4022cebb,
0x4f246020bf0598f2078e3c6a248e267156c83191376722385a3e9b5c0003020cd632c89e3c3a254f2239175f276dd72eb30ad97cc0065c30913aedd78713390274066c00e1971560eda76f3b8156c1609ba3b71db0e1e5614de22158c89bb3911c2d1f4dae6d7800071c60419ac4f10e887844f22a8ece88f44a8e28f20ebd,
0x4c14ec0004adbd09e851427304dd76ebe75eaf6d8c842e3353ae1d64d9d33e8884402eb753134ad53ad38565a6ed4e471338a1c88e40e62124aa7049ea9f138aad8522aca14ebabd5aae494e80cd801c32e2ac1db4ede7702ad82c137476e3b61c3ce168fa2b0a6f110adaf6d7000089038e3020cd47cc3e23b3999dd7ec73,
0x62783e61f11d9cccc8e91f71e45bb616b761aa6887243d45329c80003353331960f2265a32e1988cacde476119f043a43d54c38a03fc1fa69c2b2d4b6d36563a9c9bcc8a651c109c8568bf000071c66a3e61f11f80ccc3e01f71e45bb616b5b2bb04012b6f427a14509c7143911c2d1f40001c7181066a8783e20e50714390,
0x5d369ec4f488c84549e53441a1043e1f3224910d530e2810c99f1d841fd760b7a4cc48bf69c2b2da74ad169dab594b6d3656396bc2185b30889c813a03362b0a6f06aa00e1971560eda76f3b8156c1609ba3b71db0e1e58a4dea215bcc8a651c3769a5aaa46992adc84e428215a78982c70b47d2249126dae6d7800038e335,
0x552c67d7623b0c856427697aaada70acb52db4d958e701381278982c70b47d2249126de64533769a5aaa46992add3aadae6d7800038e33589e0f987c476733323a47dc7916edbb14cfc43d54b38a0d0021969c2b2d4b6d36563a9c9bcc8a651c000038e3351f30f88ccc3e032d19882d4b6e76239d8a708dc04881b4632ea5,
0x4e027036d780022787673b889f5d90af95432a6080a43710e8864c9a67e33eb4bd556d38565a96da6cac76f328e00001c732f0f987c46661f00fb8f2265633205c02daec754c069c3467f731bb4ad53aa5b69b2b1c0001c71f30f88f803f01f00fb8cc017176311e400001a7532c8d676b3c0e520243e4a983341fe0fea64e,
0x62783e61f1112cf805af3330e50c163e01f71dc4cac6640b805adbaa3e4765899d55ee4b69815f4ca034b206035510a291565000089038e0e38cd48965af1ca0fb8cc816b3319f51d9425b2ea2a9c72ed2e2b81910684400063a2140001c719a912cb5e60b08885accc67cc7648aa801846f3a1800090246b3a11d04038014,
0x5470dda696aa91a64ab76d736bc0004481c7071c66b13c1f30f888967673330e50c168e91f71e45d9857c6dc0d31d94ec92b48ce87f263f0dbaa60842af95433751ba6d2d552296da6cac70602248ab60b04dd0cd8ac29bc1aa962937a8856f322980066111e729c8522aca389b04ce28722385a3e94700002240e3838e335,
0x47dc77033185add9adb82b4b92c6742671fcbb29d92421557bb08824d3033e195cc7ebde57208643b81b6765998d52cec776310a885a425762a755a62ab369c2b2c1808924dda74182c3362b0a6f06aa00e1971560eda76f3b8156c1609ba3b71db0e1e58a4dea215bcc8a6001984479ca72148ab28e26c1338a1c88e168fa,
0x45dc4ef28513f0a3cc9a62c9d3c002c6a27813b195274e02c01493bccae6559085d94ec93319c04e047073849c8182c9e419b15853789ef1aa803865c5583b69dbcee055b05826e8edc76c387962937a885449224c0066111e729c8522aca389b04ce28722385a3e932edae6d7800089038e0e38cd627844b3b38e50c168e9,
0x4f807c43ec1e416dcb765bd1f6c7daed021bbb10cfc67d45f34e15960000e38cd47cc3e23330f80cc416d767aa6034c21931999f552cecd57cbb19320d2b54eb4e1596a5b69b2b1d82c70b47d3769a5aaa46992adc0004481c7071c66b13c1f30f888967671f80e50c168e91f71dc0cc6ece754369400cea31748c2401a2f7,
0x4d08422224910d50cdd46e98865a74ad169dab593a0a386f4b7994b6d36563b6b9b5e0000e3aaa81722da2a8197909a85189e0f987c47673e016bcf887d83330f807dc79033105c02d6dd55afadb9da2eb317f8c24a24b3e73b1f911b88d203981b5d4ae9b59aa7b13d29e511908a843e7204e836b9b5e00016d1542278767,
0x489038e3020cd47cc3e23b3a254720ed3759904c840a9a209195c3b8e2821e90dccf8ed1331198d52cde9698aacda70acb52db4d958e9d06f328e1bb4d2d55234c956edaf6d7000038eaaa05c8b68aa065e422a1350a313c1f30f88ece7c02d79f10fb06664748fb8f206620b605c1da49db75988c03e2a987680d70b22688,
0x4bf660f13c000dd766116098f39d80d2b54eb4b5548d3255bb4e1596a5b69b2b1c1d0a722d78430b661112dd8468e28e62127aa7c522aca14eab553c4c16449224c66c5614de0d5401c32e2ac1db4ede7702ad82c137476e3b61c3cb149bd442b799d7e8a663226ed7b624954e09c5d5eab67249c4ce4470b47d36b9b5e000,
0x4e267223903988492a9c127aa7c4e2ab6148ab2853aeaf56ab9253a0c1619b15853783550070cb8ab076d3b79dc0ab60b04dd1db8ed870f385a3e8b149bd442b799d7e8a66d736bc0004481c7181066a3e61f11d9d12aed454c068c4387f831b9a01da4ecf7672751d98dd069eab7454a62a0cd3768012d330b385902f2abb,
0x4e28722385a3e9bcc8a60000e3838e3351f30f8913c8a63c39f80ccc8944778fb872860b76aaa604387f83403b49d9eece6e834f55ba2a531506753c0eb34ed863cc403d8699b0ad576c6813c000dd7a9d4301170dd7c16609121bd0da78e769b6417b6c6469c2b2d4b6d3656383a11248934dda9c8b5e10c2d98444b7611a,
0x466c5614de0d5401c32e2ac1db4ede7702ad82c137476e3b61c3ce168fa2c526f510ade675fa299a68abf13fbb51d5ee496d736bc0004481c7181066a3e61f11d9c7dc39476b3b10cd287a10f07f9530dd443a21e50ecc0600486102cc1610bd05e4c2e5fd307800cbfec131ea0f38780a5b69b2b1d376a722d7843110a713,
0x47c476776c2a0d8629ba3911c2d1f40003020cd50e839576b97cc2b6278759aaed3b6d3300188c1da4ebc54c3b043fc688334aa59d8c5c322490b532e99609121bd0dad4c76035510a0ed569c2b2da76ad652db4d958e0e84dda9c8b440fb2d78430b661113899c89cc424954e093d53e2915650a5d5a09d04f13059124893,
0x5db4d8b59aa7a53ca9e20ae861c2fe16748517cdbd66172fd983c0066116098f5079c988449224d4e45af0862214e267143911c2d1f4dae6d7800071c3358cb0f990f089e4530e50f0c65632d19707c03e4447a25471460b76c98ddc3c1a957e2bed5f4ed675fb4ad53a8a64dd3b5c492eaf54e39240004481c7181066a3e6,
0x509e84e5ed9c4ce44d90385a3e9daedaf6d7000071c60419ac65888c87443c223113c7863310fb111e8953051f05db8d401c42dbcb88d8347b1c88e168fa76b8cc0ab09ba4428000c083358cb11190e88784462278cc43ec4478e28c147c1089bb6c772d842fe22f117600044f0e50c00786447a25471460a1c30e20c04111,
0x54e471338a1c8928a24f54f89c556c2915650a5d5a0d9076b892553870b47d2745b5cdaf0000e38c081c719ac6587cc44b3b30fbddbc009091848400038e1cb0e50ecc38a1c30e307107c0575bb742d0b4230126052fc0036c33b6c66800e19827851248932ac15853788853b8156c1609ba3879db0eda76e3b79c51db4a42,
0x477a38830017100065fb6158594f1c8924499c4ce44d9076b9c2d1f4dae6d78000c0833543a1e18c1489508b0e45dbe3bd30030adae6ec05b78f45b06619001971ddba9e276e3b6948484f428a139db2bdb21719a9d70eb26092a58cfa637110880435293449824b9600afd57e2bed5f4d2b54eb4e1596892449a2993749bb,
0x64943e61f122687287861f70e1871038a1f81988cccde144a045ddc41684f08025dba121301171ddc08924499c50e449d1427214509e850385a3e9daedaf6d7000071c60419aa1d0ecc60a44abb8401e7993cc1e50f2600976f9c50e2a7226c8214509e8505212139dae70b47d000071c60419aa1d0f0c60a44a8459dc09e2,
0x4c123ed773001c0a805359a139516800016d01805bc7c116e0b50fb654802ebb942b85f51ad0ed8b221f32111988cc6d3355d89e01d0885000071c66a44b3328e44c123ed0b596b422288e772003cf327983ca1e4ce2a0003024928c0060a3010458726ee35249fe0426a980baa1d10f28766b99804c1aa5b38a000071c8f4,
0x53bc3341a9800c01c8352ff8cc13d89e94f28ef93c4232115087c3fc68834219f0cd2a963fc34e1596d3a568b4ed5ac892449a3d8ab05614de162937a7702ad82c137470f3b61db4edc76f3899c88e168fa3839c2132e43d539110cb5e10c22496cc22288569a2afc4fedae6d7800038e3358cb112cecc16c332a25022c391,
0x557e27f77090d133e9974cb2c21a82a426aa214109e85142734e1596a5b69b2b1d4e45a207da214e287221452b19b20ed7124aa70e168fa4e8bb79db0eaf3903989c92daf6d7000089038e3020cd47cc3e23053b9d664daa66c0005dca30459f363166a3b52fa3b914d867034634d5a78ac356c8a1054260331205b432a9d3,
0x4f208943bc23bc2e0eea54d3405bd242921710a084e42610119a8cd28a63911c2d1f40001f40cd4f0c3ee3058e451288ef0b819902d6ee9439aa5953067e437a1b487a99f58434e1596a5b69b2b1d4e4722385a3e80001c719a8f987c43ee3058fb0722170332bba0cd2a960fe1fdd530ee6615a1bd0da0095c7bb8ddc4d34,
0x54e42915651c4d8267143911c2d1f43d42d7843110a29756836b9b5e0001c7071c66b13c1f30f888963943b30fb8c163ec1c30e49dd6da44ef274c3cc1af54c394834243610c9978c7663333f19f552cee977434ad53ad2c55034c956ed38565a96da6cac745327453a8dae6d7800038e33589e0f987c47661f7182c7d8391,
0x4522aca0000e3838e3358cb0f988963943c3182ccac3e01f21968cb86675b205adddaa980d2868c44421731b9a01a56a9d69c2b2d4b6d36563800038e3e61f12278ecc3ee1f605c5dd8a980d1887044421731b9a01dd4d3455f89fd3b05fb0c305f9ae6009695aa75a70acb52db4d958e9d10bc85e8c1e18430b800cc223ce,
0x435e21d32f1930c8063b33eaa59dda1fc43caa61ba6dd46962a81a5aaa4697aaada64ab769c2b2ce4470b47d1c813a2de97760a45594a5b69b2b1db5cdaf0000e3838e33589e0f987c444b1ca1d987dc60b1f60e4c7e03e01f23bb84feabf76cb4d1d64669127aa7c52ead00bd183c006611389b04ce28722385a3e879ca72,
0x46683530070cc13c41672fd89fd57ed342be99a5c96a964cfb928c808760fd074c36cd2d552031c1aa8924499560ac29bc2c526f510a7702ad82c137470f3b61db4edc76f001984479ca72148ab28e26c1338a1c88e168fa6d7b6b80004481c7071c66b13c2258e50ecc3ee30585c07263f01f2bbbdb489de4e987983961b7,
0x5a56a9d06383551248932ac158537858a4dea214ee055b05826e8e1e76c3b69db8ede0033088f394e47136099c50e4470b47d3bb0522aca6d7b6b80004481c7071c66b13c1f30f888963943b30fb8c163ec1c98fc1de2d2e55399104b6402000071c8966670b5a201de0d2e55399104b64022ea0e5cae03406e22dc53bc34a,
0x47d676a3cf1991de8267557b92da6057d3278d283acdc41a0035510a291565000089038e0e38cd48963943b30fb82d6d131f59da8f3c27c33216b5de6e525818000cbc1701f8bbc9a60aaf328099c81ee4b2be8d29b883402b80e5cba8ef05b8a7786683530070cc13c41672fd90b8cd4eb854b267cc668740fc0685ddceef,
0x438e33589e0f987c444b1ca1d987dc1701f005accccdd56898f907d676a3cf3bd5956eca1a10d5466c3300073bcc842e284491560ac29bc2c526f510a7702ad82c137470f3b61db4edc76f385a3e9470dd477922994b6d36563adc53badae6d7800089038e0e38cd62783e61f1112c7287661f705c07c016b3333755a263e4,
0x5a263e43bfbbdc57a00c24a9d0ce847410163694000da65b3276d3b0e944ea08c045021d3441a10cf844922190f5a70acb69d2b45a76ad63809c08e069d15b836bdb5c0000e3a11509a85189e1d982d63eb3c09dfcccaef66d227613a822810e9a10cf844321ebbd1a70acb69d2b454e45af08622153a6dae6d7800089038e,
0x4eda76e3b79c04e047073849c81b20b704c28610c2e3d42d7843110a29756837a5470eb2331b751ba61f154c3769a5aaa46992add4b6d365639989a66abb13c314920aeeb778bbc9dd88a60bd05e4c1e0033089c4d8267141e729c8522aca3911c2d1f4dae6d7800089038e0e38cd62783e61f1112c7287661f7182c7d816b,
0x4522aca3911c2d1f4dae6d7800089038e0e38cd62783e61f1112c7287661f7182c7d816b6898f91df047c00e0001a94d624a78be9a9600d1770bdc9f850a0009d3c9e04ec3a723511a40580293a5195c9d57651085d96e2877b0d086aa33619800386a6892449a3ad1d85b30889560ac29bc2c526f4ee055b05826e8e1e76c,
0x5a3679e13d9dc9df4b260068bc05dc2f703693f0a145093849c8192800016d154227827b3b91f34faa2d402ebbe40004a323c11b40640160090019d0e9d277aadc53bcef70f8aa614b6d365639c04e04b706ed34b5548d3255bbac8cc6662699aaec4f0c52482bbadde2ef277622982f4179307800cc227136099c5079ca72,
0x4ee055b05826e8e1e76c3b69db8ede70b47d1c08e06b705b8a775b5cdaf0000cd627876632b1960cccdd56899969bc865c68d9e78f02008001bbec00e0543f11f909d8a77000bbe5cee9f1655b2a5cfc9e21a58d5466c330007386c6807073841c81928daf6d700005b45506833429a3c5aa2d81688b485a62d444f0eccd13,
0x56e29dd6d736bc00033589e1d98cac6583333755a2665a6e93790cb8d1b3cf1e04012efd5ba00198b42c501b127c95c4ad3811c0d3a2b705b8a775b5cdaf00044f0ecc79e002bbf1d84421261b2ac59e34b1a10d5466c330006003856834a2413711df49d262dadd008200616080c89484a3449224cab05614de162937a885,
0x5b5cdaf00044f0ecc79e3c009e1e00006019004c9524716d7000050476613f09f0f0000977f8001df6efd380bbf000033589e1d98cac6583333755a2665a6e93790cb8d1b3cf1e05dfccab1a58cd866000e70d8d0090e01e20d1085646ec22553a511245582b0a6f110a7702ad82c137470f3b61db4edc76f385a3e8e04b70,
0x47287661f7182c7d816b689bc0993434b1a100393c8a555462a1ce7cf0077fa7bc83442154d1081dfcb714eea2491268a63b8156c1609ba3879db0eda76e3b79c2d1f47025b836bdb5c00019ac4f0ecc65632c1999baad1332d3749bc865c332346cf3cf016d22755a22b3c62dadd16460060003bfd6e29dd5b81c08e02efc,
0x41f65582b0a6f0b149bd3b8156c1609ba3879db0eda76e3b79c04e047207332dc130a9870c2185c7a85af086221452ead06f4a96da6cac751c3769a5aaa46992addd64663699aaec4f0c52482bbadde2ef277622982f4179307800cc227136099c5079ca72148ab28e4470b47d36b9b5e0002240e3838e33589e0f987c444b,
0x47cc3e20b80f802d666632e1990efe66232d3c0c00c01c00d91f000048215a3269a96c6a4afb6e19528d469f95a595c9e473f27bc67434b1a10cd866041a1fc908401ca9a1a990653bcf012beb92c4ceaaf21a1049a6067c5249974cae63f5ef2b9124a219106878c3b81b677c34c5566d3856583001aa892449a3b11e25a2,
0x4fb67cd16e1dc8f947d800409e04f67c03ea3c186864000073c0c6a68a62c526f4ee055b05826e8e1e76c3b69db8ede70b47d0ff0802570442831c0001c719a8f987c41701f019682d6666689371cefef056112b900003e81f30f887d81701f80f80cb6f0432e90643c6a9a71434c956ede9779296da6cac751c000038e65e,
0x45b87723e51f600baf0a739b634002d8c3839c200002da2a84658fb67cd16e1dc8f947d802f1f05e1200704801e40f007629c94680002da16f0b70fb07ea02fbc2191ccad6529c81928dae0000b6a27827e3ed9f34fb07f800409e04f67c03ea8b51e0ec8e65681b1ce8e733839c20e409ef64a36b9b5e00016d154227827e,
0x5e12f0821d90687f267c32e98fc4321e30db387c68200e41a8d0c800421696aa91a64ab769c2b2d4b6d36563a2491268f63b8156c1609ba3879db0eda76e3b79c2d1f4707384000038e3358cb0f887dc3ec1f80f802d6dd56892d45b8e6637858034e9e2f765294285e02ee18239cc9f851e45a9c240002da2a84658fb67cd,
0x472e570781198dd64d31559b4e15960c74429c04e047033902dc1bd2a387823769a66abb13c314920aeeb77885e82f260f0019844e26c1338a0f394e4722385a3e9a5aaa46992addde48a67760a45594a5b69b2b1db5edae000112071c1c719ac4f07cc3e22258e50ecc3ee3058fb02d6f0c651817c0a450229213b0002f0a,
0x5a64ab769c2b2d4b6d36563a2982f217a307800cc227136099c50e4470b47d0f394e429156536b9b5e0002240e3838e33589e0f987c444b1ca1d987dc60b1f63c340182af15a11ec904b7439f806c00000674a3699d844131fc19f0cae63f1ff10804321dc0db2a69c50f0b77e2dc53bcf052008ff0c886436972a9c4b65d4,
0x445468569d2b45cfc1a8319b4ad53a7205b8a774000e944eaadc0e0470177e36bdb5c0000e3aa701722da2a816a8b445a42d316a227844b3b3182c2223ed0b6999cf3c7db3b81e29e1cda44e9a7783961b70d788743cca9810c9978c9864031d99f552cf0c6ed34cd5762786292415dd6ef17793bb1a58aa0696aa91a5eaab,
0x5a70acb3903bf1b5cdaf000071d5380b916d15406603322d51688b485a62d444f07cc44b3001d98c161111c50e307da16d3339e78fb6770787b4b954e64812d9008ba83972b8386c386f0a2410ad0018b7415b0ad400ce7c244ba25b4870310f99f5a70acb0dc1901a5aaa40e61931a5eaab0ef9961a62ab30f41979a64ab7,
0x5a70acb7869c811268925b8a775df8daf6d7000089038e0e38cd62783e61f1112c7287661f7182c2e016d3cf1f6de20d4b46a8b25ac24b47870001d289d53809c096e098557aabd925495e4afba6c45468569d2b443d065e6992adc350633695aa7439864c697aaac370640696aa9036263b6962a803be658698aacc43e67d,
0x41609ba3879db0eda76e3b79c04e0ed904c185e42f460f0c2185c0066111e729c8522aca389b04ce28722385a3e87a85af086221452ead057a2bd525499f767abe5250f0873f1c212b895d4af3a6c45468569d2b443d065e6992adc350633695aa7439864c697aaac370640696aa9036263b6962a803be658698aacc43e67d,
0x485ef110ff2788350633695aa75124893767abe5250f0d773bb78e40ed876b8925538eaf7313925b5cdaf000112071c60419a8f987c41700b69f6de24d343372afc85c27f000071c89616d333ad91128f110070d2869657d725b9283aee8e6b10000fc0d494a635280b84f766c2cd85d8f0f646031c1aa8ea475a3b0ee055b,
0x4e02702383b999b20b704c2a61c2f460f0c2185c7a85af086221452ead057aabd95f092a496a4e933e9ef78439f8e1095c4aea5792bee9b1151a15a74ad10f41979a64ab70e61931a5eaab0dc1901a5aaa40d898eda58aa00ef9961a62ab310f99f5a70acb0b297ec0066111e729c8522aca389b04ce28722385a3e93a266d,
0x4e168fa1ea16bc21888514bab41250f0d773bb78e40ed876b8925538eaf7313925b5edae000112071c60419a8f987c416a0b83c4dc9657d7250d2c3aec926b10000fc2b6674a8bb05e894f59b39b1a9600703c946401ce971818d4db2c9de78832314b6d3656383551d68ec478962937a7702ad82c137470f3b61db4edc76f,
0x47da17178b328c0d607c28614800002da16f0b70fb47d402fbc540024fe27281800a4ce14f41c1db5edae0000b68aa11960311f04fae7da3e63c504826954f8b4f5e24add2280a94c5419a004859c2ca5fb78887f93c41a8319bb3d52caf9695aa751248934e885e42f460f0c2185c0066111e729c8522aca389b04ce28722,
0x5d8c80a32d18f4d00d2c55034c5566d38565831c1aa8924499560ac29bc2c526f4ee055b05826e8e1e76c3b69db8ede7073841c8049ea9f4e885e8c1e18430b800cc223ce5390a455947136099c50e4470b47d0f50b5e10c4428a5d5a0af357aabd95f092849524e9b5edae0000e3838e33589e0f987c444b1ca1d987dc60b,
0x42f41846d736bc00038e0e3aaa8172d0a68f16a8b605a22d21698b5039689e112c7287663058445628b1c1f685acfb4f17003823c0a805302914d89ca00178a8760caad30557899db86dc41a015c072e5d412daa9da5c6490e23c503e8668699aaec4f0ed913fadc557e9de69a0cd06a666f00707fc6609e166f877836021e,
0x40066111e729c8522aca389b04ce28722385a3e87a85af086221452ead0579abd55ec928495000071c1c719ac6587cc44b1ca1e18c163ed0b58e4111ef196d227613a81860bf36b9b5e00089e1d99628b1c3cf1e28722f186d2274d3bc3341a9a7613a800e0c305f86b80092c885742ac3b72f997d04f0abb69999883e6179,
0x4c223ce5390a455947136099c50e4470b47d0f50b5e10c4428a5d5a0af457aa4a125493a57cadc53badae6d7800071c1c719ac4f07cc3e22258e50ecc60b1f685c02d679e2d6bc6d54ed2e12d9910ba84011cb800038e44b30584442d66654133c68cd2d340ff2afc2d05fd13fb175db224f54f8f013761790bd183c308617,
0x55a060f001984479ca72148ab28e26c1338a1c88ede76e3b69db0e1e7702ad82c137470b47d162937a5614de22141d0dae6d7800071c1c719ac4f07cc3e22258e50ecc60b1f685c02d679e78e2abda60267328393081c57d1a5371068057078d38a1d64f1978c274c668a5b69b2b1c18e0d545315853787204e8983cc2e003,
0x4ee055b05826e8e1e76c3b69db8ede71338a1c88e168fa3809c08e0e7083903999cc4e496d736bc0004481c7181066a3e61f13c744ceaaf72634c0afa64f1a5875d9563422b83c69c50eed0ff27886aa3361980039e36a5b69b2b1c18e0d5449224d14c55839027455e6af457aabd925092a49d2be5e2e6171ea16bc218297,
0x5c50d3477699a43fc9ef73f27886aa3300070d4d3bcf1c78bbc4d5f2f1649d24b525492857c2bd95eaaf4579bc34308617307800cc22c131ea0f3930e985773bb796e09d176c3b5c52e291124babd538aca56834e1596d3a568b4ed5aca5b69b2b1c18e0e8449224d14c8ec478a9c8b5e10c2d98444ab05614de162937a885,
0x435cdaf6d7000089038e0e38cd62783e32258e50f806613c816bcf027cd3b33c7c00e8180368bc00c450927e13ece107200000b6a2787cd16e09f4ee47d516a0175e3c2f466439b1a960076350189e144fb74bb231b2c95f4aea57166ad3f4f627a5e109e50b28d0846422a10f97ecae068834219f04fef1a224910c87aabf,
0x53e2cae6548d2cafae4b133aabda60650664102c01848e3a180a1b4a0321608b6c9464a426e00013bce945b33691cfcb704e88354e027023819c1ce1072049790f4cf8d3856588614e429156527891248931fc18fda5aaa40da9018c96d2f555872066c5614de0d54b149bd442a74c7e063a54b18ecc6e1a2695aa75a58aa0,
0x47f03f02103501d84a9a72122991ec5584dd2214e027023902b81252ae131d0fdcc7ed2d55206d480a64b697aaac3909454c4350525e43d33e2a58c761ae6962a80c6e1a2695aa75a70acb10c29c90ea722385a3e926cdae6d7800089038e0e38cd62783e32258e51a266666ea9989e4000703d81500a65232760005e3ce77,
0x5d92eca1aa8039d9ac1619703011245582c526f510a7702ad82c137470f3b61db4edc76f6a0a4bce168fa21e99f1a70acb10c29c87e463a1fc98fda5aaa40da9084cc6a9631d86b9a58aa031b8689a56a9d000112071c1c719ac4f07c61112258e511d26633b3bc8400049423b00a802cc6b62cba7dd66ea34e83c7c684406,
0x4f807d916abc8d9902f4635352dcd895f4aeb2a51a8f0869fb2b9956e7e764bb286aa3304b9a2491268ec478956137458a4dea214ede7013811c1ce10720733261da8270b47d26416e0dae6d7800089038e0e38cd62783e61f50fb82d665c33204448963941c618087206633e21f48fd47db3b316bde44db82be15a469833a,
0x49ca05802900000c07c43e081885aaf2617939b0e9ed4b27813b11a80580293c919187070000b68aa03322d446587cc65c1c61808f887ca3e91fa8fe47db13f0b70ef454827a1f54f80f25740801c5f406d28514259b07080000b68aa11963e51fa8fe47db16e1de8faa2d216a3c9000251727813b00ee05802900000c07c4,
0x4ede7013811c1ce1072049224bd26c63a31fb4b55481b53420895a74ad1202992da5eaab0e410f4cf8a9631d86b9a70acb10c29c91782915652f6c492a9c138aad8e26722385a3e82c41642fd8eecbf827f55fb4d175eae131b8689a56a9d6962a81b5cdaf000112071c1c719ac4f07cc3e3088912c728d133333c9c0024f0,
0x93c00ae0017923b95e4cd8c7929030ca0d30557899c574e4b2480000afac9401392a8694006591bc01b88c5677e2dc53a69de1a00cd06a600e41abc896e0f2121091088764071fc8fc9e40663699aaec4f0c5d43721d41aa892449a3b11ec5614de162937a8853b8156c1609ba3879db0eda76e]

def c_S5 : List Nat := c_S5_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg5 : ∀ a, EntriesSat a c_B5 → EntriesSat a c_B6 :=
  autoCheckSeg_sound c_B5 13 c_S5 c_B6 (by decide +kernel)

def c_S6_0 : List Nat := [
0x4bf627f55fb4d175eae13911c2d1f4a9631d86b9a58aa031b8689a56a9d6d736bc0004481c7071c66b13c1f184448963943331d9de52ebe75ebaed3a2eed7591c8049ea9f148ab2853aad576baf6c492a9c138aad8e26722385a3e9b5cdaf0000e38c081c719ac4f07ccb6432b0f807c816b32d197022c44b44a982cccef28,
0x4840701381a7453a8e945b81c09b5cdaf00044f1b7cdcc6eab71cecc790330bca800049423b00a802cc6b62cba7dd46eb32030fe07e04207612a69e429d04531c04e04ae031d0fdcc7ed2d55206d480a64b697aaac39043d33e34e1596218539198da66abb13c31750dc16243aa4d8522aca5ed892553827155b1c4d178164,
0x537470f3b61db4edc76f3809c08e403f7202b640c88d2e553896cba83972b8221418ed41385a3e887aa725b836b9b5e0002240e3838e33589e0f98cac3e41f50fb8cb016b6df3711b98de46f604448963941c50e30c046661c83449baa7663c83cace86da500600c85822db25192909b80004ef33216ccda44e98ff880c3f0,
0x5e5a2b3006120c5a0b7439f807c9840060003a24e02702381adc1df8daf6d700022787663c89dc8f3c78a13e0021e58e721780bb89f8cd83f223551a48d1036b52856c4890003691df8b714e9a7786823341a9803906af2259a900084244221d901c7f23f254d3ca9d289d4449224d14c8eb47b158537858a4de9dc0ab60b0,
0x51d68ec47b158537858a4dea214ee055b05826e8e1e76c3b69db8ede7133911c2d1f470239039883f2ae048ca46d24892f49b18e8d0822569d2b447ee63f696aa9036a405325b4bd5561c821e99f152c63b0d734e15962185392afda68baf57098dc344d2b54ebc75a58aa0724a2f1b5cdaf000112071c60419a8f9822244b,
0x438e33589e0f8c894f2e18d14f5a96cd846aa3491a2d4a4a6a52cfbe00600991c5e58b714e9a7786823341a9803906a9e77912cd480042122110ec80e3f91f93b09e56b707949911a5caa7331896da665d455d8e5c4f057062ebc9d0dc8757940eec2c81626a0b640bf85fb5edbb5c4fe2911388925538ab6565031d124893,
0x4896394689b790f807663333754f22f3000198458263ce6a0bb5de5a291124bcb887a67c54b18ecc6e92f10c06b8344f1d54e2b29a56a9d6962a81a70acb724a9c8e267143911c2d1f4e62000112071c60419a8f99e5e9e2731b99512489369a2ebd5c2ad969e1a3152c63b0d734b15406370d134ad53a2356d736bc000448,
0x414a079031001c0b84f766c2cd99182ec4aea571cd2f084f7a794834414210910887640776127541aa8922b0a6f0ee055b05826e8e1e76c3b69db8ede7073841c240066111e729c8522aca389b04da824432d7843110a7143911c2d1f4e7e390224db5edae000112071c1c719ac4f0cac65832d0fb8cb816b6e637b1ba0dd2,
0x401841a20a108488443b203add056c2b554d00189124060003a25b48efc3809c0dcfc7204ea3a516e07026d736bc0002da2a81978b545a22d21698b5113c32b1960cb465c6e637b1ba0dd2332344dbc87c03b31999baa79013e1e28f3cf316982abcca0267206392de4857d6e20cd1e02b7100728b0606e1b764952ca324fb,
0x51e25614de162937a7702ad82c137470f3b61db4edc76f384399930e0033088f394e42915651c4d826d4122196bc21888538a1c88e168fa73f1c81126e947982dc0e04dae6d7800089038e0e38cd627865632c19687d43ee32e05adb98dec6e83748896394689b790f807661c81999baa27c3b53cc9e14e1b2410ad1cf89e5,
0x4eda76f3b8156c1609ba3b71db0e1e70b47d162937a885449224db5cdaf000112071c1c719ac4f16b265632c19687c83ea1f719702d6dd06e919908963941c50b707206663b800204f878b2d61e7de66da523b0c2402e51e00339e1934f084f7a79082842121d901dd92eca1aa8cd9534d3f00710646a69de798a74d1248a6,
0x4ed876d3b71dbce168fa380910cb5e10c442b9f8e408934ea3a51e60b7038136b9b5e0002240e3838e33589e2d64cac65832d0f907d43ee32e05adb98dec6e837488963941c5344dbc87c03b30e40cccdd513e3cd0ca2d95206b6592bceca20a34fd5344194ef34c956e8a6475a3c4e027073903999b209876a0a7bc6aa00e,
0x556c9870b3a7891248932fd800cc223ce5390a45594713609b5048865af0862214e28722385a3e9b5cdaf000112071c1c719ac4f16b265632c19687c83ea1f719702d6dcc6f63741ba444b44a8e51a26de43e01d99e6a420251aa68064eca0030d30000e87780bbf13baf330070cd13a4f3245315853787702ad82c137470f,
0x438e33589e1958cb065a1f719702d66642258e50ece66647489f5e6c50a73c36a85f4eca20a10848764071aab4fd53400e20c8d4c93a48e00031688f87423a080c005001c79a3a513a8f30331b4cd576eb213c37ac2cae7e5b8274514c8f12c526f4ee055b05826e8e1e76c3b69db8ede7013811c0ce40e665ed8925538271,
0x5a82931385a3e888668454b1930392d2f55598dc348d2b54e8899a74ad12d7843110a0c76d736bc0004481c7071c66b13c1f3912c728de43e01999e70eb32099081d84a9a453000066b13c32b1960cb465c6e81991bc87873333754cc4f3721012a953400076691f08d6ec801a00700288a6380b504e168fa331800089038e,
0x5270688116b4ed5acbdb124aa71870b5a4c289c556c1674f122491265fb4e80cd8ac29bc1aa962937a3420070cb9e6a27f55fb4d0cd21fb32eb4c956e1e432b8775a62ab3325aba124c91e573ab995ca1d42ac1db4ede7702ad82c137476e3b61c3cae03972ea000cc223ce5390a455947136099c50e4425b553b4b8c861bf,
0x4cd21fb2b80e5cba80033088f394e42915651c4d826714391096d54ed2e32186fda82ed7124aa7126270b47d110cd08a963260725a5eaab31b8691a56a9d1133cbda74ad172496bc218885063b6b9b5e0002240e38c08335225b790f80f3946932b9d4ae9b4f2bb28890414210910887640779b998da66abb13c31750e0720,
0x4492a9c4989c2d1f44433422a58c981c9697aaacc6e1a4695aa7444cf2f69d2b45c925af086221418edae6d7800089038e3020cd4896de479d3af9d7ac5d7593ce13a0f350b3a78912489339039883a8ae55732b9d23c926574192ccae1dd698aacccbad3255b879049ea9f14eab557b6c385ad26144e2ab62fd89fd57ed34,
0x46803341a9803906ab704e88cc182c9e179c835512489347b1560ac29bc2c526f4ee055b05826e8e1e76c3b69db8ede7013811c0ce0e70839039895caae6573a4e15d064b32b8775a62ab332eb4c956e1e45ed89fd57ed3433487ec4e2ab62b80e5cba80033088f394e42915651c4d826714391096d54ed2e32186fda82ed7,
0x466b13c5a23731ba0dd22231821a263926ea9d98f82f3c5a881d80cc51a28280005b42de16e1f48fac7d802fbceca4a30e000b9a5b18421331b4cd5769ef78427944f041a20a11088764076f5bb090ee40f32834c0986aaf167899c018e4b16b95f49a60005ba1cfc0900411a52768954006591b711e00c5677e2dc53a69de,
0x51267083902249b5cdaf000112071c1c719ac4f07dc170332112c728d133b31f00cc67d23eb1f60fd67db2d6bcf40a4ee52728005e76c9400331596e29d34ef36306803341a99084834414203803906ae4219822491ec5582b0a6f0b149bd4429dc0ab60b04dd1c3ced876d3b71dbce168fa3811c1ce107205b836b9b5e000,
0x5126dae6d7800089038e0e38cd627865a1f20fa87dc1700b5b731bd8dd06e9112c72838a689b794720dd53b31f00cc6f3e3a7801c01a09218b8be85ee06d29b14dca1450945ab9e1ba4d30557899dc96c8c2beb2506940066e231596e29d34ef0d0066835369c2b2c1aa5614de162937a8853811c1ce122915652dc1e76e7e,
0x400c00c00b8b4c58a47626712b999000018f0ba59342f46b114fc9dec6a73632a59248d204b8161cf0cab65727912bc95d7650d0866cd3f0073cf5e769ef21090e8834414221101d320892475a3c4ac29bc3b8156c1609ba3879db0eda76e3b79c04e047033839c21cccd904c3b504e168fa22196bc2188854e8adc1cfc720,
0x5e8800703401980002da16f0b705a42d65243d0dcf0f3b38400005b51963e00b70fb07d502e1f58fa4f4200381b5d045097a00be85ee50a17701889f84fb45a9c200002da2a846585b87c43ec1f34ef47d502ebd0401a74f3a71c240005508cb0188a9c54c2a90b55e800495919368954dae0000a08f0279c13e0025e7e743,
0x53aa9de1a10d5466c43822390647ca4206a02a69e7ce7e4f13cf16e00d5449224d14c8f62b0a6f0b149bd3809c08e0e70839018dda56a9d4a2a621a8270b47d110cb5e10c44290f8522aca6d7b6b80004481c7071c66b13c5a21958cb065a1f20fa87d83ee32e05adb98dec6e83749be044b1ca0e29a26de51c90e41baa766,
0x5e902e5273ba080024e80289c1c0005508cb1d9cf807c43ec01885a6f4764a93eceac062383800232c7d83e681885b2f46003817c0a805328113b00002da16f1f00f9a2dc16a018de8a00702a01480a67e22760005ceef4164a27c595634b2beb92c4ceaaf6981941910dc41ff8fbde589d262d80180344790003cfddf8b71,
0x5e92ea12099018840a9a4eebb294585092a58004a3475105201e00da0076723d1de8cf454531c1ce10709390305866c5614de27bc6aa00e1971560eda76f3b8156c1609ba3b71db0e1e70b47d162937a885449224db5cdaf000112071c1c719ac4f0cac65832d0fb8cb816b6e63740cc844b1ca1999baa76713e1f345b82d4,
0x5a829e44f7a24c80ecab7650cd8ac29bc60b10855348a61aa803865c5583b69dbcee055b05826e8edc76c3879c2d1f458a4dea215124dae6d7800089038e0e38cd627865632c19687c83ea1f719702d6dcc6e819908963941c51998720dd53b389f0f9a66016e3d29d42419209901884000089e3731ba0dd26ea9d9c4f8661,
0x4c966570eeb4c556665d6992adc3c8688116b4ed5ac4433420899a74ad12d7843110aabf69a19a43f6aa7697190d52c64c0e4b4bd5566370d234ad53a1bf797b925b5cdaf000112071c60419a912de9600664d3a80e8cc6a17a3529cd82f04af34fc9f80013a793c09d88d202c0149e908eb4789c04e047073903999b20987,
0x51b6cae7a53b28842a9a7a48d086aa3360073cd982c32e7a2198da66abb13c31750e087721f3ce8ae03972ea000cc22b5a6098f3930ad4161c2f6ddae25b13f8a444e224954e2ad95940c744922994e45582b0a6f0b149bd3b8156c1609ba3879db0eda76e3b79c4ce28722385a3e9cc4ae55732b9d23c926495a4c5270ae8,
0x4ca0aaf207899c0001c7225999c2d68887a714c910608d6238a21338d2a6bf2b1848aa9c69f230d4b6d36563bd31ccce493911c84e40daf6d7000089038e30244f0894f4d13ea789a54e657a5aafda6866954b1930c6e1fb0e48691e5ee66731224d12424554e34ad53ad2f555b4f9186e496d736bc0004481c7181066af4c,
0x449ea9f1362ac84e2ab6148ab2852ead04d9000071c6040e3c4f08962db33385adea20090a6bc603086102f81861bd871417293a53629d317493c53669de181946d1069b5616b0e0e26dfa3911c84e40daf6d7000071d13c446227914c2db447a20511238a44a8e51ea0d343352afc85c27f000071c8966670b5a251e9ed30,
0x466ef55059b918ab69b10000b6d0345a22d416b017af543f63915b9a0008cb0b6d0345ae7a9b6903961b75d52a614b6d365639901a5aaa432634bd55621810c887ccfad38565b6b9b5e0000e3c4f07c07eb1f81d98f1479e1f305b47dcf522cb8d89c7edcd541b5bd8c8c317a83d3dbdaf4e7783ac8e267223909c80492a9c,
0x506888f1c50448728f590c10024c2ed223c80f48e280001c7492914c2db1c50e5072438c088980deb05f40018edd82671338a000071d24a41a223c224394305bd5da6666755d908c4f00000e3912ccce16d5af2239eacda44ea276020810e17293a53629d317493c53669de181946d1069b5616b6b9b5e00089e0b6d574ac2,
0x4b5e0b71990cd865a8344478e50714f5b541b0c400060492521d10343957ad05e4c1ec351e4b49423af58001afc57e0bb25b7bd5ce26722390a3611b29b33ac9d68e40532046adc16e29de181946d36a2e5274a20d362c2d4cd266db5edae0000e38c0833489e21d10f089e4530f805b66671f30f910805af05b8cc866c32d,
0x4a720932a00268a6408d779228cc6ed2b54ea74c5d24f14d9adc05ca4e94d8a77860651b441a6d585adaf6d7000071c6040e38cd227844b5a20b6cccef5c7acb7e51b08d93ac9d68e40532046adc16e29de181946d36a2e5274a20d362c2d4cd266db5edae0000e38c0833489e21d10f088c44f22987c02db3338f987c8840,
0x577e5d12e39e08f029000b9052826011f7adbd69eac1f56922a41eaa10b0808400b5c5a60013d506ec3704b9a5c52dcf5360f88ac42a2210d53d4843268533b99f552cdbc7a8a66da64ab769b2b1da70acb69d2b44e1ac1c3899c54e44721124aa7049ea9f12aaa8c4d8ab2138aad8514ac6148ab2852ead00d0a364eb4720,
0x557e27f5ed89c556cbde6992addc3cde86982abc4ce5e1001971c23e24954e1c4cba213012aaa8c284d38565a8e10ca7223909c80342de9779228cc6ed2b54ea96da6cac76d7b6b80006040e38cd227844b5a20b6cccc5af1c58cc87ccf5d6972a9cc901c512d9008ada5d41a10e51c3000f5fd0f11a966091d2bd5cf06003,
0x4b5e38b7afaa58cd264c0fd87240008e00b823bc7cef5e5bd3c68ba856d12d800954ec1f69710f4c8667c714070c43eaf954c0d08fce1fc70c2e6ccd2bfa4a6aa59a96f526e99c3583871546c9d68a720934e98ba49e29b34e8adc05ca4e94d8a77860651b441a6d585a96e4b8a3f12007813c11e0c74abbf0a509b1564d34,
0x5a92a380000f805a854a278169065c5fe13d0e207c4f6039fb5257368e74733d75ebcd3455f89fd470bdb4329e08f028fd47e34bd5567133911c84492a9c138aad83428d73ac1c81bd2ef245198dda56a9d52db4d958ed055b8a77860651b4daadc05ca4e9441a6c585a96e4b7b6b9b5e000302071c66913c225ad105b6666,
0x4c14f643c6ae6c012b994242dbdec458960fb070e287223909c8136696e070239800038e3020cd227887844622787c02db32b16bc7143331ca17f87104ee05cbd8cbde0030a698457363ae1e7304d30471338a1c88e427200000e3a27888c44f0f805b66562d10cb07284ee422a0ccc16f625d7ab840008d20b823bc7c6f61,
0x52dc96f1bc151c1403802a9220c154f5f7ae0318220119473239deb4bc30579fa92e232f4d89c34492a9c3911c84e40a387b098dda56a9d6962a80342dae6d7800071c6040e38cd227844b5a20b6cb5e3331f323bcbfc3887b2af24f1a7845cda1216de7223909c813668e60000e38c0913c43c0f805b66562d10ccc7284ee,
0x438e33489e112d6882db2d78ccc7cc8ef2ff3d995f2a98714109c3f81fa33519a5e34a967a93741a7aadd15298a800619a3112e6c7b0c134c13d90b7456c2d90009ec673f7b01c4ce2824f54f89c556c2915650a755aa8d73ac14e4126de9779228d4b6d36563a74c5d24f14d9a745a0ab714ef0c0ca369b55b80b949d2c2d,
0x400038e30244f10f03e016d8fc0cac6662d116907143331ca1829ed0009424a120f2878e3c2a60ce287220000e3a3e038a1998e50bfef6700116b983e3d41e7185cc1e0032e59fb90921820bc849decac1c389893d53e2915650a5d5a03762a0220c13410b7ad2f0c15e7ea4b88cbd36270d124aa70e44721390000071c604,
0x401286e43aa19dec073f5cd9c50e4472146b9d60e40d055b8a77860651b4daadc05ca4e9441a6c585adae6d7800071d13c1f00b6c7e06563331688b4838a1960cb87285fe2fe0e2070cf69004a1b90cef6039fbd910928485b79c50e448d74d99d61a0ab714ef0c0ca369b55b80b949d28834d8b0b51cef673909c81b5cdaf,
0x5362f5f7ae000071c6040e38cd227844b5a20b6cb5e3337b6000cbf65cb0b1049ded2f6a3869c4d304c1338a1c88e427200000e3a27887443c22307c02db1f81958ccc5a22d20e29552ab01960cb81783942ff182d12af6b0011624b263ae1df97bcbf80032e1853423a00005d04510e888c554aac017860b08b225470ef6a,
0x4c1632e19602f0670aa97b70009ae45671e70e44c1e5d0001972c2f212f093800017411443c21f913c2db199182c22c32c05e0ce066ca9b1c4bdb5eccf5e69a2afc4fef6b7b43d9deb4bc33f5239d1cc0ef07002bda5eaab3869c88e42720124aa7049ea9f138aad8342de9779228cc6ed2b54ea96da6cac74b725bd2e232f,
0x44fef6b08c03b817ca90070b4b1540d2f555b4c956ed385659c35838713124aa7049ea9f12aaa8c4e2ab6148ab28342539049b7a5de48a331bb4ad53aa5b69b2b1d3a62e9278a6cd3a22e5274a6c53bc30328da20d36ac2d4c1260d8267143911c84e40daf6d7000071c1c719a44f0896b4416d9998b445a46a08e28664394,
0x5b5e0000e3c4f0896b4432f0b505ac2d82a99528fd67663c51e789e06662d21698b50d411c50cc8c1632e1982ac15963881c604452120b77b7abe550ca9821610a03f8bde6f419a8cd2d3054b2abdea42676e81788b74d3d1d100095baa912c48a947803ae31517f4bde0032e186682c214d08ebda5edaa387b0bd79a68abf,
0x46603371c40e302220b91f70f987c4f716b2374dba89844c280007d03e016b0b60aa63f013f1698b5038a199182c66038c1f70f987c40033be0f91ee0d6424a10a084e1fa00019a8cd27e0015aa59ec0f527b0bd79a68abf13f97f1ba03bf2dd164da58aa0697aaad4b6d365639c04342ef231bb4ad53ab7077e260d308985,
0x48664342092924caeae41068771ee04940001f80056f6051c34c556670146ba3611b27583ad1c81bd2a5b69b2b1ddf8d055b8adc12de9704b8a60d30a5a31b494c811aa967a9277860651b4daa74c5d24f14d98b949d29b1616bbc9146539441824c342637695aa75b5edae000071e27844b5a20b6cccc5af1c50cc8c1632e,
0x43901b57b8aa59ea4d2d55234bd5561a146c2364eb275a39014e4126ef245198dda56a9d4e98ba49e29b35b82dc53bc30328da6d45ca4e9441a6c585a9704b8a61130adaf6d7000038f13c225ad105b66662d78e2866460b1970cc066e3881c604441723ee1f33dc8ba825b1cbaa9cae0d2e1a11910190e181ff2fe9534d4b,
0x5bd2ef245198dda56a9d52db4d958e9d317493c5366d055b8a77860651b4daadc12dc96f4b825c47005520550dd8a8009a4c1260d308c1338a1c88e42720078a7445ca4e9441a6c585a11b4efb5a1b5edae0000e3838f13c225ad105b66662d78e286643943058cb86580bc1980cdc710f734a7b52da944051fb992cc7e91b,
0x5b5c0001c7071c66913c225ad105b66662d78e286643943058cb86580bc7ba099d55e5e26980e88ca057d2058d2d53450e221110c5f40d63422f6152cd4a3262ba123cae75730898392f726e816c0b780027b7b4f55ba2a5315000cb868fe0cd0475ed2d2f555b4e95a270d38989255381a1037a35d1b08d93ac1d64a72093,
0x56882db33316bc7143321ca182c65c32c7ba969820800274a307c0003ce252183c5820035cd972d1f6179093bdcd5200df7b71df4e02702386b070e2624f54f8a455941a16b437a5de48a331bb4ad53aa5b69b2b1d6e0efc4ef0c0ca369b517293a5362c2d4b725bc6e05390498e00aa488305526098267143911c84e40daf,
0x460651b441a6d585adaf6d7000071c33489e223113c8a616db479a7238a30582f070c388088a0cdeecf690938534b945ef0018eb871c5c42c5958c7140e305d3d51c8cf74389892553824f54f89c556c1a14d9a6d5bd2ef245198dda56a9d52db4d958e96e4b7a5c52e69824c1b04ce287223909c8000038e0e38cd227844b,
0x5ba817e437a1b90e00090bf9c50e4472146c1d64e40539049a74c5d24f14d9adc16e29de181946d36a2e5274a20d362c2d6d736bc00038e1f444f07c02db1f81998b4c38a1ca18006603861c40e31628f7778c185cc1e3d41e730182a05b060f97bc0043ae2c39c34e44c1c3909c80a7209317293a53629d317493c53669de,
0x5c9294644da2641bc0f74721f9d2dcdaf6d700005b644b305ad10b5e3861c40cb5604f796e9b495c3cdd451c21bd0dc87046c2364a6408d4af257d6e07223909c151c4b714ef0c0ca369b517293a51069b139330b53089856f4bbc91468a16d7b6b80002db3058f802e06662d78e2866438c05ba100722f7868eb529b489d4,
0x45b6874305ad10ccc3f01cabde9ba6d2570f375147087643ba1d4012f782cf8008b12f760019841eee7a12f905411b08d929902352bc95f5b81c356e29de181946c5ca4e94d89c4ce287223909c151c427155b0a45594297568261130a1a16f4bbc9146637695aa751429701aa26d46ec5404418269ebef5c7b61c9985a892,
0x466038c1f30f91efa64b0e42a5953064d57eabd95e04050000fa11c03e00b80fc07cc3e432ebdf1edc7e947a23951c80df7bd3bc8c6ed2b54ea28c492a9c4b725bd2e03802a9220c154f5f7ae3db0e4cc2d449392528c89b44c80005b644b305ad10b5e3317bd86a9530a83440a1f90fa87c4402284e44721382a388342000,
0x51c437029ca20c126f5f7ae3db0e4cc2d449392528c89b44c80005b644b305ad10b5e16b68919950880b77bf18fd52c1b5320b0895ea3f76a5253da96f7c450a3611b295e4afadc16e29de181946d36a2e5274a20d362726616b4b5548d2f555a61130a1a177918dda56a9d451b6bdb5c00016d871cc16b442d316a0714332,
0x5ed8726616a249c9294644da2640002db225982d6885af2772254658f807ba9fa0fcef7a77918dda56a9d451892553896e4b7bd7deb8f6c39330b5124e494a3226d13200016d912cc16b442d782f5efef790a68608be0618001bdd5e341002b69698e2627155b0a5d5a0c137bd3bc8c6ed2b54ea28c492a9c38a1c88e42705,
0x583e89438989c556c291565304def4ef231bb4ad53a8a37ae1c9985a892124aa71c9294644da264e287223909c151c40de0000b6c89660b5a216bc65a0b97c0958176838e1df9728bf80032e1849823a0b55cdbdd4e1a713127aa7d3041a16f4a285826f7a77918dda56a9d45189255387143911c84e0a8e24b725bdebef5c,
0x441a1fa0ee06d9efa8d929902352beb7017293a51069b13869c4da5aaa4698aacc4e2ab669b2b1c522aca4c2b7a5142c137bd3bc8c6ed2b54ea28c492a9c38a1c88e4270547125c12e2f5f7ae3db0e4cc2d449392528c89b44cbdedefedaf0000b6c89660b5a216bc7183901f33e09ef214d0bc97bcc1e0033088eb879c589,
0x5308de9450b04def4ef231bb4ad53a8a3124aa70e287223909c151c49707afbd70e4cc2d449392528c89944dbdedefedaf6d700005b644b305ad10b5e38c1f3be0cbe014d0018024ba8c3812daa9da5c6441ff2a6872ef7e2b69694004f8107fbe00684e1813fafe929aabf6a5b4d082466932b90cd52ca4932021d95c8ae3,
0x52e09717afbd71ed8726616a249c9294644da265ef600016d912cc16b442d78e31f08a9a207102cca0d30557899dd163a22bd0009f0234b7c0143888427f17d1a1157ebd84a5aa59a68d4a3263d795d091e573ab9844c1c9037a361ad054004d2578e1ab714ef0c0ca369b517293a51069b1127aa7da5eaab138aad9a74ad1,
0x46f096e29c824ca8e0a02a002693a62e9278a6cd3a22e5274a6c53bc30328da20d36a70d3898985554d2f5558a5d5a029d56a8685bd28a1609bde9de4637695aa75146f5c39330b512424954e392528c89b44c9c50e44721382a389b5edae0000b6c89660b5a216bdf0a86f7c13df5f067223909c151c4ef231bb4ad53a8a3,
0x53bc30328da6d45ca4e9441a6c4e4cc2d3899c50e44721382a388492a9c695aa75c9294644da265304dae6d780005b644b305ad11f0c422714198d5f2d3354c2aec3f8278334bd5d52cd247a93dd582410a6ea3df0b5cf5e00134d0b68abf1ea0f604fe61731017ec006a382eea19d0d018d0c2059027cf847bfbdb1ebe376,
0x4a369b53931c4ce287223909c151c4d2d55234c956e9820d1068c3481a70d58925538e494a3226d1321a57c30b949d28834d8b0b5b5cdaf0000b6c89660b2d73e1ce7eb9b0030475d125c2402000dad40082e220c105ed6b1c51fb1ea6dcd6e63e15826f7a6f4bbc9eb86370d0a2491428a3381274c5d24f14d9adc0e1cb71,
0x40002db225ad1422c3941f73e25dd8de957d22845ca4e9441b0b4522aca0d1069034e9b10d58925538e494a3226d13200016d912d68a6577c42be9736a9839fb76800cd3308eba255765c240209e0006d6a0043d5cb887a141820bdad65921c535b8fd8d697a9b735b98892450b5a0e049d317493c5366b703872dc53bc303,
0x4492a9c724a5191368994c1260d30a1a20d186912dc96f4b825c5f0ef887c336b9b5e00016d912cc163321960459f14bf108e89e0012abb431a1990c8874436b4cdea2dda54b2a61dd88a13931c50e44721382a389a5aaa46992adc522aca0d1068c348633695aa7434e1ab124aa71c9294644da26434a2e5274a20d362c2d,
0x415abc3541b5b9826f8a44922505ca4e9441b0b4e1a7143911c84e0a8e2124aa71c9294644da26465ef874d880005b644b3058cc8658f8b472bd81aca8ff6a59cfd29a94b5cd8474b840032e20e2835292e57eabf1f127a146ba3611b295d4af257ce267223909c151c4d055b8a77860651b4daadc05ca4e9441a6c4e4cc2d,
0x5576d1d13c0bccbf45070b00d18b2057671f85015065e03f7b04c0d28a146c25796e0b714ef0c0ca369b517293a4e4c7143911c84e0a8e2696aa904c2aaa6992add3081a20d1869034e9b10d5be18492a9c724a5191368994b80d74a4230a6b430b51060cc4721f9d2dcf876d736bc0002db225982c65a1177c62a401620ae,
0x42f417908e985cc4060f2e10f507b03ce00196c0b68c1f2e238fc7141a97c49e85f187e74492250a720933930b949d29b14e98ba49e29b34ef0c0ca369b56169c4ce44721382a388492a9c148ab2852ead014eab55c9294644da265f0c96e1bc151c1403767c3950110609a6d7b6b80002db225982c65af8d6ed3089a66d4a,
0x46643ef40d96bc7145fe0b8be4125cf687c4be20356b9c7b620c1ece84a3b49da11ea89239330b4492a9c127aa7dc9294644cb0c5f1c89b3911c84e0a8e20000b6c896116199be3df12c130d4bd697867ea057be2df1a32f4b8be1df0c9b13869c50e44721382a388492a9c724a5191368990000b6c89660b7c73019e3018d,
0x47de16c0b83e45a94d1d5ee0bcc4fe50755f8d19a685763378330402b1c2cb82c415c0ad71faf0c39a1b24059938c7a06944922511b095e5b81c356e29de181946d36a2e5274a20ce4cc2d6962a81a5eaab138aad9862b6f7c7093d53ee494a322651369b33911c84e0a8e257e24c12e032f4d88d89364dae6d780005b644b,
0x5f20bdb13faafda6866f100ac70b2e0b105702b5786362197a2491289b217293a51069b16169c34e2624954e09c556cc315b7be3849ea9f4d99c88e421b231eb4b1540e3f405be44c66d2b54eb92528c89b44c86a4e0a8e20000b6c8963321f7ad14b5ef927a8b87952c8a339330b5c9294644da2655f4afb57e00005b644b,
0x5ad67ec6e6b730e4cc2d5b7893d53ee4944ca6cd6109914cfb50528c1a17c4be51f1ec317c7226ce44721382a3880002db2258458b5cf9570f3d70c6ef9357e2bed5f48924519c9985ad2b54eb92528c89b44c80005b644b1990fbdf28dcd7c9202df22633382a389a56a9d724a5191368990000b6c8963321f7ad15f26b47,
0x434296e4b7bd7df2a99f6a0be25f28f8f618be38e44721382a388e4cc2d449392528c89944dbe580002db225845865832e19b3e5cac60ba58e1fadc8c7e93f41f9d1248944d9893d53ee494a32265862f8e44d9c88e427054713e3d2dc96f4b825c52e6f950000b6c89611605ebe59ed278e3c6a14d0a4a8f42a1dc9ad4d71,
0x51ca83d618a26ce44721382a389f1cdaf6d700005b644b08b0cbcbfc3881c8be65ed278e3c6a14d0a4a8f7cbadbc49ea9f4d9ac213221a14b725bdebef954cfb505f12f947c7b0c5f1c7223909c151c4726616a249c9294644ca26c0002db225845865832e7cc2f24f1a7847b4ae3d086cea54822516de24f54fa6cd610991,
0x4a369b517293a51069b139330b5b5edae0000b6c7e065632d19987c05a22d30cb06603861c6be698648bb3160f81eeebb70cf1e498567903c79e352108a129c824caa40aa2a00268a64883046a77dad071338a1c544d8ab2138aad8514ac6148ab2852ead058406852e0f5f7caa67da82f897ca3e3ce4cc2d449392528c899,
0x4e44721382a388e4cc2d449392528c89944dbe600002db22584586585fe7ce0025f327145b7893d53e9b37af9c9985a892724a265f3483d472be612e096e7ca8685f1299f4c9a645610d417ca3e3d86289b3911c84e0a8e27c725180002db22584586585fe1c43e6d296b9b6b2a1a0f088d84af1c88e427054712dc53bc303,
0x48961161c40e18bf8600088be7971e83e7ce20f5f30b6f127aa7d366f5f7caa67da82f897ca3e3d862f8e3911c84e0a8e239330b5124e494a3226513600016d912c22c32c7ce8f80c58003007b0c8b9683f420a100efe19b0bc849df3653904995491060aa3899c50e2a24f54f8a45594f5f7caa67da82f897ca3e3d862f8e,
0x557e27f2fd81bd1428d746c14e412695d4af1c053a62e9278bbf0e2ad055b8a77860651b4daadc1a58aa0697aaad6109924c98684c6ed2b54ea5bd2e08e34722d1df3a24954e35cd3a22e5274a20d362b6f127aa7d366f5f7caa67da82f897ca3e3d862f8e39330b5124e494a3226d1327143911c84e0a8e26d7b6b80002db,
0x13c3802401e1451d08e80bc25e2133aabda6064f0eb94385f4a986b107f03f40003349f8152cd497a93d85ebcd34]

def c_S6 : List Nat := c_S6_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg6 : ∀ a, EntriesSat a c_B6 → EntriesSat a c_B7 :=
  autoCheckSeg_sound c_B6 13 c_S6 c_B7 (by decide +kernel)

def c_S7_0 : List Nat := [
0x533ed417c4be51f1ec317c71c88e427054711c9985a892724a51913289b0000b6c8961161c40e19f42c353c32264e44721382a3880002db1ca0e28710386300be8031a6215db800ca8009a299220c11a7131362ac84e2ab61452b1852ead014eab55c9294644cb0c5f1c89b3911c84e0a8e20000b6c8961161c40e18220f9f,
0x5862b6f7c7093d53ee494a322651369b33911c84e0a8e26d736bc0002db2258459f4683c001803cb8683a41c1df9a4411d3899c5568ef9d124aa716de24f54fa6cdebef954cfb505f12f947c79c9985a892724a519132c3144d9c89f1c721382a3880002db225845870efa25e49e34f08f9e7d03e7d6de24f54fa6cdebef95,
0x5594a9c724a51913289b17293a51069b16169c50e44721382a3880002db225be91b4839a1c80f3001e3cd1c7bd60c1e5dc2e8000cb9677f47f85e427a12f093be85f44b477cebd7df2a99f7c4b505f28f8f44914e412672617293a53629d317493c53bc30328da20d36ac2d3899c54492a9c12aaa8c4c2aaa148ab2852ead0,
0x56e070d5b8a77860651b4da8b949d28834d8bd35136726616b04d1327146fb28bd3329981f535f9f487223909c151c4daf6d700005b639408ba1d47181c77d33b7424011f44c8b949d28834d8b0b4e287223909c151c400016d8e50710386575be95dba18b0c185ec2f05c73119868c26fa3618be3853a29714889255aaad0,
0x51c4f4d7d2226d132726616b6bdb5c00016da0ec658d3905e0ce1088fa70faafbccc4d3d699ab755762a413b96e5a481165483d542005ae2d32ed97301a100118c9ea8a961b48dd86e09734b8a5b983e6347a98a58520d2b1242b41594a9d54e01fd124894450a3611b2539049954815454004d14c811a95e4af8ba49e29b3,
0x40002db1ca182870c38c413a0d507638a40d3ea5770bcd5b38008b260f14772f4d77c89244ca26d1b08d94af257d3a2b70386adc53bc30328da6d45ca4e9441a6c4e4cc2d6bf3e90e44721382a389b5edae0000b6c72860a1c30e310765af19602f0664fa8078b5c8b26b98001307d1248944e88b949d28834d89c34e42705,
0x51428a34ef0c0ca368834da9c4daaed7d4cda67917ac1338a37d945e9994cc35f8e44721382a3884b4aa56972a99a60aae13baae5a66aba13f2af5e9afa444da264e4cc2d69a2af9a78ad86d7b6b80002db1ca045c70cdbb1c60714714faa5ce3d9df50f544b9a5c52dca8e7a9a2491327266169c35afcfa43911c84e0a8e2,
0x5536d2b31a2a58c884022ed21290a81337d509dda5c25a55caa9954aa977d32248e1ad467a6a26ce4cc2d609a264e28df6517a6653303ea6bf3e90e44721382a3880002db1ca045c70c8751c63eac2721c36f617694fa42e0fc908c3a640f0df90083541a13461a34cd4669331993cca064332218c952c634695aa6c490fa9,
0x5f5ac1344922645ca4e9441a6c585a70e38a1c88e4270547100005b63941c4045df5e5c77d5be95f5ac1344c9c50e44721382a3880002db1ca0e2022e3867d735c5060dcc7d621750aa721382a3880002db1ca182871afad5ce2ed5124726616b5f9f487853912154e4270547100005b63943050e34b5efac5e9aa39ea6248,
0x5336d7e3911c85a8cf4d7d2226ce4cc2d47e3489132f544b9a5c52dcf53382a389b5edae0000b6c71838743a37d0c0081a1990cb5f6200f41e20e9070b4741680210a485a424210907a89244d9c38e2a7223909c151c48fc485348913200016d8e5070e5fc43a0444c14fb05f820b40105c8429216909084241ea3f023afae,
0x51368993930d74a4230a6b430b510677d7aa25cd2e296e390bd4ce0a8e26d780005b681a1990cb066c8347d924c1a4af526ceb6f14c469269934ada7aab754eab7552e2a455c967cb722770013490aaebd608b03dc1588d846c94e4126532046a5792be9d317493c5366b70386adc53bc30328da6d45ca4e9441a6c5afa998,
0x52de369299220c11af544b9a5c52dcf53382a3884fcabd54bbecda8cf4d7d2226d13272661680005b681a1990cb066c0b87da0009ae45a31480a25594ac6386bd35f4889b44c9c9985a369299220c11a77d7aa25cd2e296e390bd4ce0a8e20000b6d0343321960cd838efb31482b29ae4a970012ae4b20277386b519e9afa4,
0x5f6c1bb321367552cd2d32faa89a6441e12a2ad5ed456713803b81be0be6d1aa41124894386b5f8b9e12e7aa25cd2e296e7a9899955a5fd1e009f957aa977d9b519e9afa444da264e4cc2d0b0bed07145c2001970ce267223909c151c411d0000b6c22c38743a182c66432c19b05a865cfb55482ed97680024492250e1a721,
0x5f7021633cb67552c000333a2691e816a0b63edc3766426ceaa58c78d2d1fb34b15445ca54f095071c24e2b3aa4817afb52d1bed0cc6d3355d2a5df6670d6bf3519e9afa444da264e4cc2d093173c25c369299220c11af544b9a5c52dcf531c517080065c33899c88e4270547104740002db08b0e1d0e8dd43058cc8658336,
0x422c38c1c3a1d1ba860b1993ee529ed4b6a5089841a68533bbedccc6d3a699ab3d574a9769b2b29ab0296148168cb60c1f44922511b08d94af257d6e0b714ef0c0ca369b517293a51069b16bea66dafc7223909c151c4d467a6be91136726616a3f1a448996d7b6b80002db1c60e1dba889a3001698b50d396968cc86600b9,
0x4e44721382a3880002db1ca045871838743a3ee9eaa5ae2d30a58520ad05652a5d57a27e2c98009f700f1477bed9f629d117293a536270d6a33d3513689939330b4c1017122818a8334d7e7d226112e037029c824c6ec54004d0da4a64883046bd512e69714b73d4c7145c2001970ce267223909c151c411d6d7b6b80002db,
0x5afcfa43911c84e0a8e20000b6d608b0b30117f10ea1117ddbedccbe66369934cd56aaba20f2a5cbded365650eb84e0d581481624b46c1f0012e601c0fb97aa0da46ec9734b8a5b9ea638a7d81820b84423001afc4b8689244a15001345320468b949d28834d89c34e26d7e6a33d35f4889b44c9c9985a11d0a685c51f877e,
0x552eab913b8ee001e3b41db0ec47605f72121484614d684419c55afc7223909c151c4d467a6be9113689939330b5b5e00016dac40c045fc6dd844dba8fbc10199bdb3aa962fe98d0780663695b4d04fcd3354daaf957aaba54baa704903890078e1c70a3831c1108cb825f317293a51069b138ab519e9a89b44c9c9985a3ea,
0x5a66aba69e2b61becd7e7d21c88e4270547136bdb5c00016d844dbe660b0e28fc108afbe7aa96b8b4cfb300134906ec3704b734a5a40c1f7a98a585202485682b2953889244a35a0a720932a0220c13470d3909c151c4f4d7d2226d132726616b6bc0002db41a871df7afb7306198c78a634699b4d8512d2b55dab1d58ca9d,
0x44fcd3312d2af5574aa554bbef476e89244a35a0a8088304d1c35afc7223909c151c4d467a6be9113689939330b5b5e00016d844dbe688f6bd982df7ea7d0f606fc44221f10c8860d1866232199f1b3a67e21fb4e0c22ac91e70a411428a329c824d3bc30328da20d36ad576bebd3513689939330b53309994cda679a5caa6,
0x506e82d07200210a485a424210907afbf2fc108df7844f313000df763ea7dd1df9a441910b885842ac89246c2365ad0532046a5792beb703869c396e29de181946d36a2e5274a20d3627134cc35f8e44721382a389a8cf4d7d2226d132726616b6bdb5c00016d8e5022c38c1c3bf0151cfa71bb38fcefadcd690307df7cd7f,
0x52e296e386b07c520aca44a22486d2f531242a71e9a89b44c9c9985a5324418235becd7e7d21c88e4270547136bdb5c00016d8e5071038c305071c2263f01c53f0801215c0af056113252118535a185a88338a1c88e427054713f01f5edaf0000b6c7283881c62c11f82d7f699afb5576a9755c89dda48bd65a825b9ad2838,
0x5a64ab70013d512e69714b73d4c490a9c3869c8583e2905653d35f4889b44c9c9985a705471225112400016d8e5071038c305071c2263f07e1b52980420d6cea924cfc43521f982cc223c41e6b0ac012b8f771b0d1f408d829c824d2bcb714ef0c0ca369b517293a53627146bebf01f5ed36563b4e15969705db0009ea8973,
0x52e296e7a9892153870d390b07c520aca382a3891288927a6be9113689939330b5b5edae0000b6c72838c0e38fc5f88bf454c2fe83ea2185ff1988cf8c0210988357ced9d524990487e43520f0fecc2060a2f8174521817a0b9053c260fc26fb018d1425324418235a5aaa469b2b1da70acb5de34cd5762777dea661afc722,
0x4490a9c3869c8583e2905653d35f4889b44c9c9985a705471225112400016d8e50c141c70888e48bf85fe30005adf8abe553123611b295e4afadc16e29de181946d36a2e5274a6c5afc722695aa75a5eaab699aaec4eebb61b494c811ad3d56e8a90b721167d92e606ec54004d03a8b1e35d2908c29106fbd6b40009ea8973,
0x53bc30328da6d4e267154cdb4c5566d38565aef1a66abb13bbef5330d3255bae60004f544b9a5c52dc70d60f8a415948944490dd9ea624854e3d3513689939330b4a8088304d37d9f88d7e7d21c88e4270547136bdb5c00016d8e5022c38c305071c22238b7e32fe97fcbf9601018d1067156bf1c88004f544b9a5c52dcf53,
0x4a369b517293a51069b13899c51afaf4d44da264e4cc2d4cc266dafcfa43911c84e0a8e27e03ebdb5edae0000b6c7283881c6182838efc7697192154e1c512d1008ada5d41a10e51c30bfa6a5803c74a3cd5df983c82a43f32c99f9ea4a966de3f14f067823c0a4302f414a46c94e412695f4e98ba49e29b35b80b949d29b1,
0x52e6369299220c11adaf6d700005b63941c40e30c141110b816bc714fc84983495ea4a966de3f14f1a0095c7bb8d868fa07e3000df86df67e22e60004bbc7aa34cc6ec9734b8a5b9576c1f7a989dc5202896990921f7aaca5632add53889244a23611b25390499500134532046a5792be9d317493c5366b70386adc53bc303,
0x4e0a8e212d2a95a60aae13baae552efc76a33d35f4889b44c9c9985a00016d8e5071038c30504442e05af7e4b5697c65a354b3ea1c7e66a72310b90be5fb5cd0025ae6b8f771bea5868fa0450a7445ca4e94d89c51afc7223909c151c4fc07d7896954a27755c89f957ad3455f2a5df8ed467a6be9113689939330b52dc971,
0x5f50a8e5ce0920760a9b2fab4adafea626fb3f24b80892386b5f8e447217d2bf01f5efc112d2a95a66aba13f2af5b9afca13baae552efc76a33d35f4889b44c9c9985a70547100005b63941c40e30c141117e59649ad2d686d780005b683505ebf2952cd5b3282a397c640f5e997850948540a13f211248a1386b5f8e44721,
0x4ca0ab56ac08ac52c22114836744e05a32d8307c3d4d5b2c4b49151cbe306f3ea1124894450a28ce1ad7d4cc266533699e12d2a95a5caa66982ab84fcabd69a2af92dc3762a002686d2dcd7e509dd572f4d44da264e4cc2d299220c11adf66bfb4cd574d7e7d21c88e4270547100005b63941c60e18c141c5089a23c664fcc,
0x47703db1502b5d52efbd6a33d35f4889b44c9c9985a00016dac14c16835089bf39738f674253f30bec0037e5b735f9427755caa5df8e892389b5f8e44721382a389a8cf4d7d2226d132726616bf01f5efc10000b6c7283881c61829f9af500b9111487e41e3051a10cf865d542b4e9a70402217103da64d36567ab24c8866a,
0x572a1ec0f100017367e039f806da928e8473a3982160e0063235d1b095d4af1c04e1aefc682adc53bc30328da6d56e02e5274a6c5afaf4d44da264e4cc2d4cc2665afcfa43911c84e0a8e24b725bc6ec5404418269b5cdaf0000b6c7103862fe17f8c005af05e05c07143e21f20ccdf9e44f7df989cbecd7e3911c84e0a8e2,
0x4c4a68d227a3611b29b64af257d3a2b70386adc53bc30328da6d45ca4e9441a6c4e28d7d4cc266df809824c1a61130a9704b8bf284ccaad69a2af9a78ad81ed8a815aedf66bf97d4006fce389bebdf823b87e6b4cd574a977deb519e9a89b44c9c9985ad7e7d21c88e4270547136bdb5c00016d8e5071038c2d7a0d5be4fd0,
0x45208a145194e4126d576bebd35136899393266133299b4cf34b954cd3055734cd574d3455f34f15b0df60ca989089cd7e7d21c88e42705471277860651b441a6d585adaf6d700005b63881c60e18c161c50888fc1be638a422bf45a64ab55de09c1772a91472352929ed4b7e787ec3f466e21708d5bd60093478660326a96,
0x47707136bf1c88e427054713519e9afa444da264e4cc2d7e03ebdf82fcd0000b6c7283881c616bd06afd36923e9d83e89244a1c352dc3762a0220c13477d7e51c84e0a8e213f2af552efbd6a33d35f4889b44c9c9985a00016d96bd06a8447e929f444221f0fc874c37e1ec33e1a30cd264f3219989b3a67e69c10fd592c06,
0x5faa1f5333bd49b78a9633194e41262e5274a6c53a62e9278a6cd3bc30328da20d36adf65de34c956e9986bf1c88e4270547134cd576a9755cb5184eef4d7d2226d132726616b6bdb5c00016da0d07e0dd47ea2a58cfc65021f903cc1e5e169c05e8284ac97e88f38520fd27e837d9afe5f5001bf39a66d3055d2ab952efbd,
0x486a41e1fd9840c145f02e885e82e414f098018d1428d929902352beb7017293a536299b696aa91a6cac769c2b2dbecbbc6992add330d7e39134cd576b980013d50490a9c54baae44eed464b8a5b92e670d3909c151c45901ae9484614d687a6be9113689939330b46ec5404418269b5e00016d8e30c045af41a0fc022638b,
0x4e28d7d4cdbf01f5e984144ab19a6cac76fb2e60004f541242a712e296e4b99c34b2035d2908c29ad03762a0220c134fd57ab908dfa8d7e3911c84e0a8e27e22a5d5722776a33d35f4889b44c9c9985afd34c2bf35b5edae0000b6c7283881c616bc2d63e67eb2a617e82180faafe8cf86621098835a96d9d524af9cc8243f,
0x52e296e4b99c34b2035d2908c29106d687eabd5c846fd46bf1c88e427054713f1152eab913bb519e9afa444da264e4cc2d7e9a615f9adaf6d700005b63941c40e30b5e16b7eb9008bb064409b34b8012aa70bb0e5c4b460a2b690d4684a4970c08357f4d256a5a3611b2532046a5792beb705b8a77860651b4da8b949d29b1,
0x5bee33b0a28d2c9fe4f900494385e22ec0c389685f448323d8000c30aa75ec0acc55e7e000f806c88ad2e6a53524d0864348f247444c1bf7eb01bd1248d746c26cca8009a4aea578e02efc38a34156e29de181946d36ab7017293a5362d7d4ccbf01f5e9834c225bd2e0d3a568aed86d253204683941d458f0013d50490a9c,
0x5fa8b980013d51becd38144b4c8490fc4565ab1956ea9c54baae4b202777e98d746ec9734b8a5b91b08d92a00268a6408d4af257ca4230a6b42dc0e1ab714ef0c0ca369b517293a51069b16bea66dafc7223909c151c4d467a6be9113689939330b53089857e6b6bdb5c00016d8e5071038c2d7bf6081e6502f334c0744b8d,
0x5df8713682adc53bc30328da6d56e02e5274a20d362d7d7a6a26d132726616a661332d7e7d225bd2e0fd90ac85911fc9003c21e14f0c7873911c84e0a8e26d736bc0002db1c4045871a60b0e2bf6952eab954e09dc490fca7a9b734e0a8e26a33d35f4889b44c9c9985a00016d96b9fb221969299f5b78a967ebbf55eae423,
0x40002db1ca0e207e0fdb1a595f4a1cd1a06b0be8010d6254880004e07e055ab525a64bcf5de2f583d81ad54c3f3c3f81bf110887c4322183371920cfaa966fb34e0c8842e6bfab248045fb2fa8a415000033bebf49f9cfca1dc34d1a6627713334b957caba55caab554c06f44922851ae8d829c824d2ba95e380a744e1a70e,
0x4be05ea2eebd5c846fd4037a2851b054004d25796e29de181946d36a2e5274a6c5afa97009f052c2a0184697aaada62ab369d2b4576c0022c80d74a4230a6b41c35ea824854e25c52dc9731b494c910608d5de34cd5762777dea661afc7223909c151c4d3255baa5dfb4fad7ec3f65f5ed467a6be9113689939330b5b5edae,
0x55389714b725cde9afa444da264e4cc2d1bb3f64a8088304d36bdb5c00016d8e5038e60b7ee800cb8a5c05313f6c712d2b1242a75538a977ed3eb4240fd87d79c4dafc7223909c151c4d467a6be9113689939330b5fb200016d8e50710fdc5faaf61530d6511507703901f5342195cc966626ceaf9cc9a44520f1054812618,
0x52e635d7ec9484614c2d441bef5ad0fdd6d780005b63940e3b735fbcd250db0724c7e64b6ce99347f64092e89775eae9854c223611b2532046a5792beb705b8a77860651b4da8b949d29b16bea66c25e13d47eb4b5548d2f5558a2558c4237ea3f111fefdc6bf1c897300022c83ef46ba52118535a0e1a721382a389ea8248,
0x5fb252118530b5106d683c03f740065dd204bf7827a7132fd108dfa8fc447fbef5afcfa43911c84e0a8e20abbf71b5e00016d8e5038e16b7efaff43901f53259989b3a64d44935f8e448fd483242df888ff7ee34bd556d3355d89dd7303762a002681d458f0011640e1a721382a389ea824854e3d35f4889b44c9c992e296e,
0x4e26f4d44da264e4c9986bf3e90e44721382a3892dc9714b98dd8a8009a1aebf64a4230a6b430b510613d0a7055d1fa8ff7ee36bdb5c00016d8e5038efe031f8fec36a5d05fe8e3c3eafc5331224825e8fd483242cefed2d55234cd5762775cc0dd8a8009a075163c004590386bd50490a9c7a6a26d1327264b8a5b92e635d,
0x513689939330b40002db1ca0fc0c14fe17ad91147ec21921f9a18c7867d33f36f152cfdf2f6800cbba4097ef2fb5fbad720752ef0bf4b982c7b4ccefa4230012aedea8fd46fb16404eed3a69c0a40512d326960921f88fbd568ab2d594ac655baa8153889246c2364a6408d4af257d6e070d5b8a77860651b4da8b949d29b1,
0x5afc7223909c151c41570b105e5fb8d3455f34e15922907e909dd572fd954bbf81a8cf4d7d2226d13272661680005b63941f83f8987040221710fcc8866a33e3674442d5b5f1bea1f528494509c4dafc7223909c151c48fb47ea3fdfb825a552b4b954c27e55eb4d157cfca69c2b24520fd213baae5fb2a977f03519e9afa4,
0x51c4daf6d700005b6b057f2003c7be3e21f00f787ba62c0018910bec6963c035fdca4a2f7f134f4548d3356e2b6d574a977f01dfc3361577ee228caa4883055277dad071338aa661332d7e3911c84e0a8e26a33d35f4889b44c9c9985adaf6d700005b63947f1aa58cfc66a21f90b8c1e5fb0018f39f9cc137f0b7d8e26714,
0x4a6451b2a013a5ad0c2d4daa6c51c48d946c226d13288304d0235b5edae0000b6dfcaa980fe07ec3d822110f886443066e33399f485ca96632198da70d3413f34cd592abe55eaae8520a97211bf49f7a5fa0afa284a720934e88b949d28834d8b519e9a89939330b5fb2df65179e85862fe344da665330d7e7d21c88e42705,
0x548a9103911cb9b5edae7f2800072a65e41a1125fcc1e369299757ced9d20f2ef0c685f26998a25a64d2b0aa8fa9576ac655baa757305877ad2a5c004e3f55c96404ee1607f228bd0107a16189e74f38912488bf8c6ba3761aa3f65a8c99b4cca661e9ad7e6bebe916e2722386a7796e05213908c0c5ca30a4afa578e4c705,
0x53bcb716d7b6b80007663bf44f04fafea4edbacc3e223010e87f0e60dae6d780016beb655b72de87d6fe9623a9c94b629069b2b2958e913522a440e4472e7f3b6bdb5cfe50000e54cbc1c77f4296da6cc47563bd31c92913522a440e4472e6d7b6b9fca0001ca9978890fe7623a9c94b629069b2b2958ea9755c89dda8c913,
0x452058a2d116ccb5e5583b81dbcedc76d3b629c937a9ba449a21422210c07db11c3f61fa0fc87b14a066e333900885ca962ed3190cc613b69a09f9a66d2e12d2af957aaba5532a9552efe821197e82c0fe66a33f9dbec99c4cda6693309114891c3cf38d6e3d0b0c548a9103911cb92269187f2b6b9b5e0001ca8fc0ccefeb,
0x5fdcc310000e564946047f7a8bd606b027f69e8400124a1ca982dfdcfec7f59c88e5c0001ca8fc1fdaafe7f3aa6128c88143f21f50f888043db5f90fe0001cac9287e06667f63fa86a6d880072dc0e0233060b394d66a9e24f4a7b13ca1fe0f988a846421f3992a61fd268934299f5a76d3a69c2b5159eac96ad0a7052c3ce,
0x4eceff56952035a8ad446a1aa5d57cd34337880d388e497f9b949606b067f90000c083f12243fd1386a62623b4adcc8a9d49cb79960cff26d7b6b9fca0003020fc48901c77f9a989a5624954eaa71fe2de658300007e244b7f934b8c92aa60e3aa5da9ce52581ac19a8e0001f8912c38cff17f7a914e44910397000072aff0,
0x4e5e9396f3394960ca2f581ac09fe89866d736bdfca000925182c7e21c57fb802432c1396558d2c6b83421aa8cd8660ff06d73f95b5e0001cb0e39644af61c30e2071438c689b485a0cd0a68f346e2785af7fb05786b8009007059865c9d00b0855c2b01597f836b9b5e0001cb16c071cb0a5821688b485a62d43485a0c5aa,
0x47e2ff86e23fa93bc34a1a00cd06a600e7fb1bf88e0ff53b815f4b145612ac1644ae055b0ac85602ae76f3b71db4ed89bd4de26e910a0e806a831c1601612ea9894beac472fe800d10e23c10197dc38e6901ed99bc780d7f1dc1924730d3c15034d04fcd3313b8999a5c25a56c2b5d57cabd55d2ae555aaa65529c4ce2870f,
0x5ff6cae0a3855024812c09c0575a2882239029a0ef87284c43070e5efe56d736bc00060b19a1118cc43ec5772ba9604b0557fabdc66433019716b81785ad7fd222988ecee52db4e9a6cad1563b6bdb5cfe5000181071c3340e3bfe588e9c35392988520d2b5652a7552eff76a33fd1bcc9395832619b5edae7f2800249460b,
0x4c16334223198906a3ec40da1015dcaea5812c155feaf742220b104833019716b9ffadcb5483fe983872f000182c6684463310fb15dcaea5812c155feaf71990cc065c5ae19602f1ff87625480039b96ffa1a20db06d65752d422e8e1ec1c3978000c1633422319887d8aee5752c0960aaff57ba1110583321980cb8b5c0b9,
0x5a60d2e12d311d5aeac155eaae9572aae5532a95b3699e4ce266d52ed7e6a32519286e497fcb070e269844c2a618e1a70e3879cbd8267146d7bf95b5cff00004928c1638e19a3ffdb88fea095051426c1520cb0488e540005772ba9604aff5912bdc722ffe5b2a9a8fd8ffc6923225920ffb387307163c70d397b6bdb5c000,
0x52e096f4b71ca5ffab1d58dac793e89f84fb8a4024e1263150a7052c5fd2e99894bc25f32f79709592a045a4972940aad4567aa00006d581d70e29a7041e1fb108da76d3a2078e38bfe40269b27e53e49fc33e997cc786673449a14ca83db4f98f014a0a5b4e6272d258922451222445c22710d87c03aa2a014189f9a66277,
0x5fca00030595406645a22d21698b50d1e2d51971a4238c89e1f34f887c03ec1f547cc7ea3fb1f48aa679f8000bd1990e6c6a595359528d4516316595ccab380a57d2ba95c3933a6c6ecb3a1a80d1c6763702da16c0b465832ba95a0b500022ca2a2c6c23801ae851c2a812409604e03301680cf8574012ffe3849c1d2e6971,
0x557cd3c56c34e159259113baae552ed465650a414e4f4c4c322141d05ee1d6a6f5ffe5d354026151767130a6853c24e7206d73f95b5e000925182c71c111440ac095d4aff57744f07270016640bd18d4d4b5b839b19528d4752b2b86b800e2a68d4c64cd964ef2614e1e72f3809c08e0e7204f7a7953d895d4af257db5cdaf,
0x43d85f354c057446ccab8003a6d3d89e94f2864030ec06310185c87e44a22287f83f61fa0fc9a3ccfc68a3433568cdc42e54b17ecd1a16722727899081470aa0490258138487a24d1488ec3b61db4edc76f2d103ecb147702ad82c137472f1ea0f61336df66bf2519ff0d3a5678a58b5e10c69dab505385b3088b4cd574d34,
0x45385b34428445a68abe69e2b61a70ac954bb5195942905393d3130c5ee1d6a6f5ffea804c2a2ece2614d0a7bf95b5cdaf7f8000249460b1c70445102b025752bfd5dd0036e22779fd412a0a284d82a4122004c004e285d354026151767130a6853c24edae6d7bfc000124a3058e382228815812ba95feaee89e4008cce423,
0x46943401a98cd065c7286d736bc000d066853479a26d1b2d6c01552c67e33510fc85c60f2fd85e42c40006c5999c2e08ef47c044471300472d395487e44a22287ec3f41f933f1a28d0c66e2172a58bf668d0b391393c4c8460b00248e072a37f400824e714397a24dafa9994cdb7d9afc9467fc34e959e2962d78431a76ad4,
0x5fe0000925182c71c111440ac0a0109de6558548e54dae6d7bf940007c03e21f60f9a7d53edac0872300780184ac2903361a5803a00a57012d2a9418e58a4de95853785583b69dbcee055b05826e8edc76c3879cbcafa266556aa5da8caca14829c9e989864428355ffe000925182c71c111440ac095d439380337113bcfea,
0x632c7c03e21f60f9a7d53ed84455ee38c1c50e46012123803002600e14f0a69c506603361aa8d0869635c0074014afa2665568354ae025a552831cb149bd2b0a6f0ab076d3b79dc0ab60b04dd1db8ed870f39796444eeab944283a2008d38564b4d157ca976a32b28520df67fc35f928cf4c4c30f394e4fff5402615176713,
0x4f887d83e69f54fb638c1f72dd87c83e21f044f20144ce16a8618000d4b30bb58844c4451069a14d0c67754b19c48646030b68c49e802f71773d04a1452c27e00049e04ec62ca36d1a88d204281600a4c6a65732ace0470109b1ca93089854cd9c1d3c8fe56d7b6b800060b2a80cc06645a62d4364ccb466747a05c12008f3,
0x4b149bd2b0a6f0ab076d3b79dc0ab60b04dd1db8ed870f39796444eeab954bb51959429053922141d00003058fc066a44932d199c22238c1c3c02c454a9829f88a063c9d86643d01a962f717714289f8c59000b1a89e04ec654a35012e05802932b99567023809c1c44cdae6d7bf940006021f815407d03322d4197232c7c0,
0x552c67832810d481e6095a485c8000114300361ccce8f40b8238c22288c1c5c031caae5980507b044c218106999cd0ad5a33e99dd52c663211987cc1c5f30c505e02ac985449a2911d8d366ac16881f69994cdb7d9a74acf14b16bc218d3355d34e15927291980cd86aa3421a58d7001d0052be899955a0d52b8096954a0c7,
0x5a6aac23948cc066c3551a10d2c6b800e80295f44ccaad06a95c04b4aa50639628ac29bc2ac1db4ede7702ad82c137476e3b61c3ce5e59113baae41d08bb80234e1592d3455f0f3a0185ee1d6a6f5a60aae54bb51959429053937d9ff0d366ac35f928cf4c4c30f18b4488507dbffd3087137f8000249460b1c7044510300d,
0x557cd385648e60e5233019b0d5468434b1ae003a00a57d1332ab41aa57012d2a9418e58a4de95853785583b69dbcee055b05826e8edc76c3879cbcb2227755caa5da8caca14829c9e9898644283a1ffefe56d736bdfe0000925182c71c111807002601300b0a9c0215005d338a26151268eb4760f51afad3a5678a58b5e10c,
0x4eda76c7a629c937a9bc4dd229914889344284441f60d506382c1ffec133899c5130c70f397bfe1fcadae6d7bfc000124a3058e3a01eca965704dce540090c2185c88a68654b04e42626442ea900a01b00c80217b8e267144c2224c75a3ce1ea0f19a6cd582d103edbecd7e4a33fe1a74acf14b16bc218d2e55334c155cd34,
0xaa61fd21fe0fc86fc3d868833e19a4c86662106b67549267e54290d489443f3059888c22003807278866000e80295f4ae0d3869a34cc4ccd2e12d34ed592abe55d2ab554caa56fb26793369994cc34d95a8a976bf35f55943c66ac0f605387706a3251879c2902c51584b445b32ac156cede76e]

def c_S7 : List Nat := c_S7_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg7 : ∀ a, EntriesSat a c_B7 → EntriesSat a c_B8 :=
  autoCheckSeg_sound c_B7 13 c_S7 c_B8 (by decide +kernel)

def c_S8_0 : List Nat := [
0x400470d38780023e03342d52104b5082f05c1698b485ae05e4051530fe90f608603f60001f80fa07c83ee5b72d947d8b7a5afc04dccc735000071c88b01270008bdfd2a985de19884fad3355eaae93302180fd87f80003f01f422accce16b1f22398fc03ee2242db96ca1c5808aa5d58cabd14489f9a8c00041d2104893010,
0x5940fea4eebbf0e4c8b56d73f95b5e0008cb1fa8fec5531691e78ee476602f0b500ba7813c8c05c064006251ba1c000da474a2750e027027f52775df8dae6d7800227879e13f1d98f027783c84058624da429627545e800117639b0fc6b360429c992badae6d780000c07ca3e91f90aa679e3b301785ab0151b30038b40a89,
0x4b4701a6cb3a942280b100402b8fd87e83f396e0fd455b275a7bce4c95e7f2b6bdb5c00019d154066881a4291f00fd47c43e51f48fac7d83fb154cfb65a82d21688b5c0bd80c80201c20c305982b815a58b2b91fa8ab600019d0cd10348323e0209cb5077e05ec060064006251ba1c000f2c79f8c8d66e09129c0c64e02702,
0x5a68a9780e357533099921f80007e03e844da2ad13e83a33385ac7c88ce4692398fc04460e3112203a27d6950a2848aabf8092b19538a9755f34f800089b3f01120394e3480e1fb152000838700023e03342d50cb065c33219816b866d01b003a0890628284150020eee7713b41d94ec696e3871c21fca0008f80cd232c2d2,
0x53b09de10288c04501fc733aa613309994cd266d33c99f6fb08983fc6693811bf898edae6d780007e03e832f199c2d63e43f02dd96f43e2477a41d6d23ee3c80f8203eabd54b89f9a8d01d0000fa11368ab44fa0e8cce16b1f223391a48e63f00fc088c1c680f0871a9ed3854c3580cf8bbc80887f84001fb699aebccd2aba,
0x4f3e27c2790cc0ff07d62a6408c01011308903d0efabd666716d8b368ba3869c39b5cdaf00047c066881a41920e907c85232b112504882c2d7c4f07c200805cc08800049b23e00bc0364c74ea36bdb5c0003c81dfc01027b810801802e03101711e0944dae0000a08efe27c3b5802604000601880c005602a25112658da9db,
0x4b1000206883701720e23f58455a7ee9a4cd2674e084eb80909ad5649704b9a779fcadaf6d70000c0060605d15407143904192148cce3e43e0071c8925af417c4f07d479f13e1dacefa4f23bc82e0660552812994081ed302f32abc744266000182d5fc11333385ac38e4494174091b2cd4a0001800aa038a32d0f900c05a6,
0x47c87c00e391247c45af4179e407c279f13e1e2e050a913f480001748322d320bc6630274693529a9295e4aec09533299a4b7a5c00005fe30018181745501c40e28720832429199c7c87c00e391247c45af417c4f07d479f13e1dac4f477d27813c8ef20b81970cc204c50a17bbd0a04637d1a58d1c6a03552da95e979c581,
0x466027c27902e065f0292848d2c00257a3f201b40045276a51fa061e95e8134096044cc80060abc55c4ad24211f400049439f31b006c02a00f001a042c59810274d33099a275a7884a8aa31302aa92df0274b81c353a87023819bf898e9234ef36bdb5cfe500047c0bfc60030315406683881c50e4103483241d20f90a4667,
0x4b5832c05ec0b0c88402697176154e39712d0000c16af6089999c2d61c7224a09a056a9006e036c0011f019a16a866032c1971df4178aa68153360a128dc46923440dad4a59a8d2c6b89ea2bd16386e034719d80097a2bce5be9fa02000cd05e82d52de9707f2b6b9b5e00030002e8aa038a32d0f9232c1c722496bd06a82f,
0x49284766d300a802c006810b16599a0e95480318ad858d00140b2052d2438727e4e084eb12a2a8c4c0aaa1482b292dc96f4b9c09d2e070d4ea1c08dfc4c76d736bdfca0008f81800aa03342d50e2903483232d0f90f801c722496bd06a82f4139e40efe27c3b513c817102d059a9a8fd655b0000ce866881a3e020910585a4,
0x5b5edae00047c0bfc6003011818aa03342d50e2071438c1c8206906483e3338f90f801c72248f887cc5af41aa0bd04e7901f09e7c4f90318109f800007903bf93c04f70300001250fbe02a00000189dc0043be89e605e11366e96d91748b76d736bc0003342d5206906483a41f214904882c42220d505e82789e02e605c000,
0x57a2b7d6a5b23021410005e82d52be95c00434fc1d2e7e667920c8d8da600040bcfbe01e00340c08fa7464a7a5312962b31578aa605a9d2814266933699d38213ae02429656825c604e9703bea750e0470349196346b858e1a595e818c56c00140b151c9734b79c38e1b02e37f131c520aca1302aa84a8aa34fca7c93bcfe5,
0x533a704275c04a04e9703bea750e069232bc8d70b1c34b2bd0d08ada0c62b6000a058a8e4b9a5bce1c70d8171bf898e2905650981554254551a7e53e69f27f2b6bdb5c0008f817f8c0060230315406685aa1c40e2871839040d20790646671f21f0038e4491f10f98b5e835417a09cf203e13cfc0c9e483761b80ced1a85ae,
0x5d464b164c3fa80709f24fca788e10704275a5bd2e6a8e3869c08dfc9dd7f2b6b9b5e0008f81818aa03342d50e4103481e4191980f8044442216bd06a82f41382f000c7701f51f6cfaa7cd3cf09f6066cd56490cec66cb7d2af82f416a95e00434fc5680d673f003091c46b3a1800094447c3a11d0406002800e00520629de,
0x56f43e22d7a0d505e8273c840d95200e9814928d2980005149278e7c0320171bf8b1a002386a775b5edae00047c0c0055019a16a871465a1f2465838e4492d7a0d505e33019602f000c0b81991e784f800813cc0d400c04d02181009c24c83811bf898edae0001e40f3c27c004c0d061e52769f80059beca7652b28599acc2,
0x4ad856d2bd163800502e491c07ce0670237f275098e99a4cea788e084eb8090a4159422669e2b645409f933834d55862834f98800cd2d3455f89f93e50274b840b151c70d4b9a5bc4c0aaa12a2a8ce1cdaf6d73f940011f02ff1800c046061f815406685aa1f4197871038a1c60e4103481e419199c2d63e43e0071c892b76,
0x533499b4ce9c109d70121482b292e30274b840b151c70d4b9a5bc4c0aaa12a2a8ce1c9d56d736bdfca0008f81800c046062a80cd0b5438a1c60e4103483241f199c7c87c00e391247cc5af41aa0bd04e7911f509f001079e81b92081902b454800320522af23d80008f874039f806c00d03562cc0d20670320630d0869635c,
0x4b1cfe50001800c0460605d0ce8aa03341c50e307206671f21f0038e4491f316bd06a82f1980cb06703ea13e44f017027e05b9f346647ea16e0cda0700013f29428a74d4b17d0c652bed3f06b3710560f2c73f11e88d60004e912d98b603a009a79800c33b81ab24418c34b2b615e4af400262cc0b8e046fe4ee93813e49f9,
0x4e084eb12a2a8e04e97062c9bf86b858e1a595e80049e67f2b6bdb5c0003001808c0c0ba19d154066838a1c60e4103c8323338f90f801c72248f98b5e8354178cb01783383b88fa84f80083bf80181707cd1991f284f703927db3651a80621bb352d29e5ae4afc0a4214d3f004266933699d38213ae02429656825c52e635c,
0x503481e419199c7c87c00e391247c43e62d7a0d505e8273b88fa84f80083bf801a07633653a157d9a40b91ae163869657a1a115b5b5cfe56d78000bfc5501c4206903c83241d20f90a46583e020910588441f116bd06a82f41382f001113c05b89e4ed633781d36e066c3552af96201720e281c39f9d50476000126c05e017,
0x47c91960e39124b5e8354178cc104e32c05e09f227a0b881e3350ebd03881d11d9d4c00023c806802c00681ca798676c910630d086b856c2b69638004c598171c08dfc9f24f9a7e53327042758a415950274b81df6058a8e386a5cd2de260555095154670e6d73f95b5e0008f817f8c0060230315406685aa1c40e28718390,
0x4c0c0ba19d154066838a1c60e40cce3e43e0071c8923e62d7a0d505e3301960ce07d427c89e02e016e7cd1991fa866d03e07a368cb3703c393c09d2e070d00047c0c0055019a16a871483241f19687c91960e39124b5e835417a09c6580bc13e44f607a0c654815b20520023869c9d2a670000047c0c0055019a16a871465a,
0x4ad856d00140b8e0303d4f927cd3f299a38213ac520aca813a5c0efb02c5471c352e696f1302aa84a8aa33872755b5cdaf7f280023e05fe3001808c0c55019a16a871038a1c60e4103481e419199c7c87c00e391247c43e62d7a0d505e8273c88fa84f903f6a59d7d1bb0383a3253e0520084cd266ce084eb4b88000c00602,
0x530a9874c41c34e1c72f4f927cd3f29994cea67889443f4f11c109d6fe56d736bc00060b1f82bd95fc1132a80cd0b543e832f0e2071438c1c80e491368ab44fa06903c832333b7b42d63e446723491cc7c0223410566c2ec4ae93e103205b37fa3340000603b889f45b87ca16ac1013bd03b81bb33607c9e619db24418c342,
0x4aa67db2d1209cb5e82f05bc1099a6cd2652c100676c910630d0869635c2b615b4af458e73f0009d9102e37fa33607e21d4eac0da058a8e815c0904eeabb699a5cd2de66268a404c3fc200334b4d157e22610c0a404c025413f1a20d0867c69534f9a76d3a69c0a2848b012461ab595a2acb5652b19554aa354e4079306984,
0x5b5e00030595406685aa1c6206906483e32e1f007cc7c43e91f60fd47f62a99f6c4fa8272d7a0be088fea0590389b460f40761624aae59b2cb00023e03342d5206906483a41f44f04fa82f05cc10e000cab0630d0869656c2b695e8e4c96f4b825c46a835d6d73f95b5e0003059540b5438c32e1f007cc7c43e91f60fd47f6,
0x44fa9e26a29c109d672f6d73f95b5e000305abf822655019a16a871881a41920f8cce16b3e0111c7cc7db13ea09cb5f04600402ccfd67e93f41f9cfd455b4b7a5c12e29730000ce866881a3e01688b5e0bd82280201667eb3f41f9cfd455b001410e0850273869c393e472680d32312b87042759cbd2de9704b8a5cdfcadae,
0x40c07d23eb1f60aa67db16909f4ee704880d84481e80ec2db166cb2c0008f80cd0b5483a41f2148b5c33219b02e608f000655831868456c2b6800a08a57c1a6099555ed30328103cbcc3a28220d746a89714b825bce1a70e4cd8a6d5aa72680d32312b8e9b137aad851caca14aab4049aa9f1352ac84beaaa129aa8d52eabd,
0x505282b80d8378b107673bc8d44e10fe500047c06685aa4194658aa62d22d702f066433605b969e0940022b6c11c68077638680023e03342d520e907c8523b9209cb5c0bc19916b60925047a1ba5db2c49e26f33500002f459d92099902b40061d0c90e70838227bd2bc701381808006004e3a09d08e4cfe56d7b6b8000550,
0x4aa03342d50e3103481e419199c2d67c02238f98fb627d413c1340045892b6038018d04b38680023e03342d5207906483a41f214a32c5531691dc904e5ae05e4130168a902af9d90ecc3310070cfa09456d001411db970493869c3e0340008f80cd0b5481e41920e907c8528cb154c5a477241396b8178332825801d04c832,
0x50646670b59f0088e3e63ed89f609ee74654a36c0d870838213adfca0002a81f00f887723e681705ab04e80c9dd0ee400805782b815a7ec3f3956e09904638727c93e69f914dab5603472f82432312b8e9b1472b2852aad0126aa7c4a6aa338209bd56c26a559097d554a9755e89f53c4d45275b6bdb5cfe5000182d5fc113,
0x51b87042759c99fca0002a81f00f887ca3e91f60fd47f62a99f6c5bb050401b2b5954cd882732549f8259553b4b8c884022ec0e5e09a2f0824232518a9ef393257d91895c74d89bd56c28e5650a555a024d54f89a956425f555094d546a9755e89f53c4d4538213adb5cfe56d78000c16af657f044caa03342d50e3103481e,
0x4f887ca3e91f60fd47f62a99f6c0bc05d3b90b505ad05301936949469de0002d9a02ae944e88c645d82f475294e166ce6c46902409d69e44ae9c04e047261849479b5cdaf7f28000aa07c03e21f28fa47d83f51fd8aa67db13e01780ba27e16ac148fc600166c1c11fca0000301fa8fe454a3ed8b485b805e02e4145d4ae7e,
0x4004cdc8210dc4684971548c130e1a9f34fcc06991895c38213ace5e9d74fb36b9b5efe5000182caa03342d50e3103c83241d1970f803e63e21f48fb07ea3fb154cfb67723e61fb104e82f19702f20a901680ba8b0a962f40529411d4a0077a19c20e127044f7a57591895c275c14061251e6501c99fcadaf6d70000aa07c0,
0x53c4d4538213adb5cdaf7f28000c16af657f044caa03342d50e3103481e419199c2d67c02238f98fb677282b00201620b305782b8fce55b82a1c393e501a6462570e084eb397bf95b5cdaf000182caa03342d50e3103481e4191970f803e63e21f48fb07ea3fb154cfb67723e61fb104e7664178cba0aaa9008483b0b5a596,
0x505e32f82b800a0845602ada0a51e60b5056c1547445e620799413a0d30759aabc6322ff13294e0a2450904881cc0db0538290e5cbb040232234b954e25929ebc28636ca04eb9c3533672680d1cbe09e30928f4145e767088280a6d5aac8c4ae2575d3626f55b0a39594295568093553e26a559097d554253551aa5d57a27d,
0x4b5c0b982c8358afaa9000133720843421a5a5c4e1b01a6462570e084eb3978000c1655019a16a871865c3e00f98f887d23ec1fa8fec5533ed9f3104e77a3ea20bc65c0bc1980cb0b5f0580014108ac055b415a3cc16a0ad3869cbce084eb000182caa05aa1c6206903c65c3e00f98f887d23ec1fa8fec5533ed96885b2827,
0x4f803e63e21f48fb07ea3fb154cfb67cc16ca09cef47d44178cb817905b548035818c5792b6000a0b30584fcaa44e1a72f7f2b6b9b5e00030595406685aa1c620c907c65c3e00f98f887d23ec1fa8fec5533ed9f3104e77a3ea20bc65c0bc19641699707761bd0d8db465b72ce00023e03342d520c907c8524178cb817832c,
0x4e1105014dab5591895c4ae8bc60ace9b137aad851caca14aab4049aa9f1352ac84beaaa129aa8d52eabd13ea789a8a704275bf95b5edae000182d5ecafe08995406685aa1c6206903c83233385acf804471f31f6cf9905c82120a91e40022ab82b20b470d80d32312b87042759cbc00060b2a80cd0b5438c40d20c907c65c,
0x40c07ca3eb1fa8ff055313e0174f0200216bc17551496980c22ea0b70571d1179881e6506982abc4caf246679d0000c2cd020130898200080b3bf072ea2c1819761e7e54b28c8bd08043235b802940f25043222cddd4a0077a1b4b80c206055393f44b270e4f9a66ce129ef3809c08e0672680d1cbe09e8b5184947a0a2f3b,
0x515689f40d20790646676f685ac7c88ce4692398f8106054516292d235200047c066881a419168904e5a982fadc20a4ea50039c20e0872664625709d70506d7bf940005503e01f10f947d23ec1fa8fec5533ed89f00bc05d16c0b5a0bc0005a040d1b4c31917f8bb0a7051227bb65812207302e2578e0270239336b8000550,
0x60a2f3b828413d91827555db4cccc4703381404d2ba95c3931a20cf8e9b4f7b4ec53629569c0a384de26a12f894c49a1fe10007ed5acad55682b2d594ab65592aa9546a9f334aa5da68abd80e09f5a8a9438209c20e089e2275a7c889443f6d7b6b9fca0003058fc15ecafe08995406685aa1f4197871038a1c60e4072489b,
0x44b2aad5532a95a2ea976a82a7048ed454c29c353367073844068e5efe5000182d5ec11319a16a871881a41920e907c85233385acf823e68cb0b485b027e27a1f6c88f06200115b0fd40c600002e81708272d40cce0c22af00611ece8001b0030ad058203262c8bb09044a4251a2c49ef05d02e4179e8d05c82b0c24a3c8b5,
0x60cc4ea1710005e804e5413814800e8293839c212e2fe50001540f831961690b60a9c5a919c0b700c432f8328008b107e906fa5a8b1435200002e90645a9198c19000e05302913a8002d8c2731d7c5c67073843f940007c18cb0b485b07db2a7c18c00e05302913a8002d8c3af8b8da9706182f8e5cbb040232236344cad2e,
0x5fcadae6d78000c16af608995406685aa1c6206906483e33385acf821ca1f346585a42d813f13d0fb70696aeb5180008ce0e5c1a1b1906541900220cd0643bd1dd12e23526a59c34e1c70880d418dfca0008f81808aa03341c620c8cb87c11f346585a42d813f13d0fb63328338008b107e706f16280000ba4191689a3e32d,
0x554cd2e3221008bb039769f0000c16af6089999c2d67c10e5209a0d80073f21f8c0025212731d7d2b695a1838b8ce0e7087f28000f831961690b60fb454f83595d20c20cf00002e90588272d40cce0d4d2a122bbc205701254e2a5d54cd2e3221008bb03972b60008b1255b070031815f0678312614e1a72f4f927e5336d3e,
0x4c103342d50e48cc51961690b6088cb6e5bb2da56fad1316e018e0de34268a14094d80603838000c103342d50e48cc51962232db96d2b7d689818c5ab06e835b52e0d29854cdc17e0d901a3978000c16af608995406685aa1c6206906483e33385acf821ca1f346585a42d813f0cc89e906d695091c48aef0815c049538a97,
0x53309994cd0000bf85fe3000e1871038a3338f9232c2d22d10f889dc4f02790f806605a616ec1c800252027281f00a400783841bce0e7087f28000c103342d50e48cc47c18cb0b485b04465b72dd96d2b7d6899f685b907100094809ca07d0298000f820603ed01885af07068a08a868454228102600c20078371c21fca000,
0x4c006082a80cd0b543861c40e2872481a40f20c8cce3e43e0a09e32c2d216c11196dcb765bd211109882f1992da56fa4ee27813c87c00b783a338c15855619834514d870745c8000c1055019a16a872481a40f1988f831962232db8664b695be82dc66006216ac1cd2ded49418a3c91c6d484632315a9475e3ae9d711b88db,
0x40c208204f1d40ea24e5029bf95b5cdaf000182017433a2d815406685aa1c920e907c8523311f0504f1961691688b502d82232db96ecb7a5b4adf416c2dc16bb44e0eace583315586aa77d198345046451a2a38005dca09e03c014d9c8007839c1c60df0721a42a44af456d45c9c3533c7073844068430fe500047c0bf85fe,
0x4aa03342d50e4903483241f19896d47c1413c6585a45a22d40b6088cb6e5bb2de905e3325b4adf416c2dc16bc1dc0107eb3f42014fce00100113f8ab034319825cc67800005d0ce866881a3e08180b4433205b290c0b8d1219816be0eca8b4b9a5c12de00268a2a2046430e27f151ca5000d8318004ea5071837a784e0e709,
0x45b04465b72dd96f482f1992da56fa0b616e41e551634200141d8ab102719825cd2e096f68a13954d80600291c1c00060805d0ce86685aa1c920690646623e0a09e32c5a22d411196dc82f1992da56fa0b616ac1e000254229908a8426d1483b409c67b0752728260116061029a7c93f27077f2b6b9b5e00030402e86745b0,
0x60bf01a10c08013e4fe56d736bc0011f02fe17f8c006081f815406685aa1f40e1871038a1c9206903c832333ada8f828271f346585a42d82232db96ecb7a422213105e3325b2ada56fac7864593b89e04f20030f820f400783b9c220f0fe5000182017433a2d815406685aa1c9206906483e3312da8f828278cb0b48b445a8,
0x531070d4f927cd3f29984cd2679a7c70882fc1b203472f7f2b6b9b5e0003058fc15ecafe08995406685aa1f40e1871038a1c60e4913681a40f20c8ccedf16f2b7b56d416b4731f043943e68cb0b485b027e0e3c1ec0004df25d829c11c54f29a88e0426a980fe020d0065293b0acbcebd07983a1c34e1c70f4f9a67841a9e1,
0x4aac57a2b680099c4a8e13b956204eabb19825cd2e096f699b450ca2bbc49407460f4701380255129e94e4a68b745982c415d41b482068c33819a4bcad3c69ab4d074706a56cab0d57f02414b0a404d626012a0a8050627e3441a10cf8d2a69db4e9a7028a1238916024ad6568ab41596aca5632ac9554aa354e2609306984,
0x56d416b3e087287cd1961690b604fc1c51f00cb05b84461f6c1f5e00e8905382219a854f29807cc47020754c07f010605629493b50067615979d78e4a9e17f2b6b9b5e0001f815407d03e43e08f9a32cb5f1f02d947c4b695be8fb85bb07c25280d0000d7c2490200ebcca70380184a4906f8371440a0435c6730d2c68458e,
0x4fbe2e41153581a904ea4f4a9b0e9c052282bd0000ef43189822ce025332991c000029544a68b54554d8c834c18db1a1f30eb870c4269824cc34f8e0e70880d1cbc4e6ab913f2af53e46436972a98c9ed305571989a66aba33834d558468c69e2b61b5cdaf7f28000c16af608995406685aa1c30e3113e81a41920f8cceded,
0x533299a4cda67933edf682fc1b203472f13f2af4c86d2e55341f04009f234634f15b067069aab08cd2d3455f1989a66aba106b6b9b5efe5000182c7e0af608995406685aa1f4197870c38c1c922ad13e81a41920f8ccedf36f6ada82d67c10e50f9a32c2d216c09f838a3e01f10cb088d07e14a133959e00069d11b0d08d2a,
0x53b000066412098d4e1f53eaa60c86d2e5531a31a78ad815a0b68e027023802551fcadae6d780007e05501f41978cac65832d1970cc46640b837cdbe2ded0b58f907cc2de16907147c03e21f70b7088e4f502f8fb20fee00118135c00046c16d0aaa0dac6a830a744e047012ac07f0e6033070fa9f5530d1483ea620e1a998,
0x554aa9783d9c34e5e9f24f9a7e53309994cd266d33c99f6fb112887e20d8361c1ce10fe56d736bc00060b1f82bd95fcb0408995406685aa1f4197870c3881c50e3072489b455a27d03481e419199dbe6ded5b505ad1a48e63e087287cd1961690b604fd0805a8825d3d85404f48a6c52aad4567b4eda7468834208c04504d7,
0x471483232b1960cb465c33119902e0df35b50f980c02d22d109fcaa6b7d1f70f8210400740e206cdfe8ce7f280005bc2d216c09fc5b8552840ab25a7028e33e14e54d8090003822ca6421383f8005b1ad8c83109944b227583f41f151c3b72fc080084668c3382ebccd2bbc331198da78d3569a34cd5b0ac255f2ae9572aad,
0x52bcfe56d736bc00060b57f044caa03342d50fa0cbc3861c40e2872489b419199c2e0df35b505ad1cc7c10e50f9a32c2d213f82e0aa6b7d841b528fc8351000c1991c8518299b5213de238109a9f441a8c74649d10e8c4e2027a5712bc31526000fc6044a262c9bfd19c03111abf95b5cdaf00017f0c000ba2a80fa0cbc386,
0x422655019a16a87d065e1c30e2071439244da0690646670b837cd6d416b4731f043943e68cb0b484fe0b82a9c211a928d2814b52a04e27781225c12ded2a68a0a2848e24555dc04958ca9c54baae9a66bbc49442084742354c1260d308988386a7e53309994cd266d33c99f106b4f8e0f01a397a3211927453a31bfd19c95d,
0x5bec9e13844068e5edae6d7bf9400060b1f82bd95fcb0408995406685aa1f4197870c3881c50e3072489b455a27d03481e419199dbe6ded5b505ad1a48e63e087287cd1961690b6210a8281983528aac3510014198fce8f247202b1a90234841a5792b89824c21c3533099a106c068e5e8c74649d10e8c6ff4670000c16afe,
0x4e1301a39781880dc08c3a99d50eaadae6d7bf9400060b57f044caa03342d50fa0cbc3861c40e2872489b40d20c907c6670b837cd6d416b4731f043948271f346585a42d913fc21d2e0d4a41523c91c88d53aaa324e8c6ff4670000c0038a32d0f9232c2d913f8cb610d08174d42115109d05b81bfd19d080387a7c93e69f9,
0x531070d4cc2679a7c707384417ce5e4e57f2b6b9b5e000305abf82263342d50e4913681a419199c2d68e63e0872904f1962d128d85a82dc1f0c222048df76953450514247122c04958ca9c54baae9a66bbc6a4421842651028094d4eac00d8422a213a0b703a21bfd19c8c74c1261131070f4f927e533099a4cf08353c2d3e,
0x49ca96f4b825ce0c2558198417ce1a72f7f2b6b9b5e000305abf822633444da0690646670b59f043948278cb168946c2d416e16bc658e2e84480059cad8c1ae1638aac77d001338951d06a2ac409c4ef02414b0a404d626012a0cc12e69704b7b4a9a2828a12389155770125682b2958cab25552a8d538a9755d34cd778928,
0x45a91963edb318fad08d6723f9400119616e0b485a85498463069fca0008cb1546116ce57f2800065919619a0cc90885af02e1f0467033005baa4146c2d416e2130fb605f84500059cad8c1ae1638aac77d001409d9c42778120a5852026b1300951a5428a12389155770125682b2958cab25552a8d538a9755d34f8e0e708,
0x45a913c3ea9f34fb67d83e242553a2daf6d70000ecc78784a2dc1b5e00013fc4f0ecd0934273fc00003358f8182870f0924fbbf95b5edae00016a866855042620b61229ea7f2b6bdb5c0002a81fccfa50904fa3f95b5cdaf0000cd0aa05aa422209611e9fa7f2b6bdb5c0002d50cd0aa083542a423967cfe50001f480c42dc,
0x46691f03320fa4c1509c00636bc0004f027713e09e84f284d801dfca00016e0b605a42de16a0b5a1349de6d7b6b800077e3cfc265956daf7f2b6b80007d53e69f6e2787c03ec1e78f890984eeb6bdb5c0003cf1dfe12ecd37f280008887c01f51818cc05ac19b0170ee313c3e50e40fb62d416e425995cdaf6d73f940007c0,
0x400113c3b809f8f0e27c13c0020ef10a3623bf95b5cdaf000181071c3341f4197a144b8f7f800024943861c70e207143922ffc284012ff00000e2070c38e1c90e2872c38c1c84281aa4ff000047c07dc1c633398296b08880b6c27da98ff000047c0ccc6641f818287dd09e6a0bfc000044833247c0c143ee84eadb1fe0000,
0x4a930ac65036bc00027f89e1dca1569d76d7b6b80007723c9c2a93a8daf6d70000f20771854b291fca0008cb1548f807e416a1f800c405c3fc1f62150ca77f280005bc7cd16a0024fb6063853a7c1fcadaf6d70000aa07fa3edc2993bedaf6d70000f40781852b1b5b5edae00044f0f0e0083c81e2cf3e7783be42918d6dae,
0x49dc4f03b99dec0070b559e36bc0009f789e0020f0077185a3261b5e00089e1e7801027d3bf42cd8b2daf00009fe2780088592c8db5c00014109f04f09f68588019b5c00014109f84f427c13c42c18b4daf00013e09dc4f063542bd4f6fe500009e49dc2d42a4c2b98b6daf00044f001077e3c589ee15ac947f2800227827b,
0x5fcadaf6d70000b5455019a21150490be4f5bf95b5edae0001540fe87d585ea74db5edae0001da8f170bc5b336b80002823b81e18ef000585da755b5edae0001e44ee10ba4e836bdb5c0003c31d9e1729d26d7b6b800078a3b5c2e166afe50004658fa47db3e5153616e9e66d7bf95b5c0002a81facf950b6667b6bc0004f8,
0x5fca0002a81f60ff30c64f136bdb5cfe50001540f807e1862a9e9fca0003ed954066a7d53f213b84f25483e6c311946fe50000b785b82d216a29421869e97f2b6bdb5c0002a81fc8fa70c24f9b6b9fcadaf0000cd0b5455040f20fe1829e46d73f95b5e0002a81f10fcb0c04f93f95b5cdaf00015406685aa41da06a17e9f5,
0x4ef82780029dc219a9dc6d7b6b800079d3be4331ac6dae7f28000cb42d42d31fd8fb71963f515307146002a98cc00c47810040f90f940053eb432d3dafe56d7b6b80005503fb9f5a1949f87f2b6bdb5c00019a16a8aa0850418c3259b0fe500046585a47db16e01705a87f23f543213b6daf6d70000f3877d863a7bdb5edae,
0x4c186040892c5513c6062fe17f8c146001c522bcc050d54283fc00003358f818287170d4427bfc00003358f818287130d3428bfc00003358f8182871b0d24ec36bdb5c0003cc1de61a29fb7f2b6bdb5c0002d50cd0aa083442ac3413e2dae6d7bf940005503ed1fee19eb556d700005042783be0014f150ce5a036b8000282,
0x4f9a7db3e21f022787f83f209e61baca57f2800232c7db3e68b500ba7d586e2785fcadae6d78000aa07c13f0436d86cff0000492871cb152fec3698d4dae0001e7cee6282004c3650acff0000182a3e038f19bc3613f2fe56d736bc00055019a16a90a683286ba179fe000030547c071e33986b30c9fe00003f59fec228396,
0x4efe27e3c080121cada46d7b6b800113c3b31dc0f1479e3c81de21c8d907f800023e0335300c38db1afe50004658f827db3ea9f340bb0e26c63f940002dc16f1f040c67db870b625fca00016e01805bc7db3e09f28a9b0e04f63f95b5edae0001540fec7d786fa795fcadaf6d70000aa07ea3e5c379934fe50001f600107d5,
0x471487889e982a1d6db87f28000faa7c02d79dc505e8243e6c4f0f947db05e1f60f890ea6d536bdb5cfe5000154232c7d23f5154cfb605f3eb1d9a1d2da96d7b6b9fca0002a84658fb67d23b38170aa67c13f51f5a1d0da87f28000ece2de3e0818cfb70e76d336b800113c13c9e40f027703be4399b4adae00044f04f8278,
0x4fb07c43f90b70f9405d878b9f1fca0002a84658f807f23eb1f48fb02dc3bc9f6cecc05c3f51f2a1e0e777f280005bc7e03ed1fe85b805f877b9d1fca0000300b78f802dc02e1f34fa8a4b87739cdfca0002a846585b87d83b90174f947cd3ea43b5ce4fe5000154232c2dc2a901885b054e52543b1c9aff00000e38c08335,
0x4aa113c02e9dc8f9a2d43ea89ee1ecee57f280000c02de3e08b705a85483ed81761eaed07f28000aa113c1f69f00f887db3b3adb96ecb7a3ec1e421e8e9b7f28000aa11963e51f48aa47c43f91f00fd47d63ec43cdd1cfe5000154232c7ca3eb1f60fa47f23f50b70ef47c402e9f561e4e847f28000aa11962a91f58fd47d2,
0x4faa3323bd43f1e48fe5000154232c77a3ea8b705a82d23e51f6cfd47f287dbc29fca0002a84658fb67cd3e50b70fb077202ec3e9e10fe50000b785b805f3f51f621f2f077f280022787f83ec0b50f9a7c00041f54fb627e13c09ee1f0f067f28000aa113c3e69f6c4f02dc3ec1f50f8000813f1f28ee427b87bbbe5fca000,
0x488c1c78813d15fca00016f1f000c62dc3e68b52202f437f280005bc2dc1690b594911007a13f940011963e01f540b87d83eb1f485b90ff7a0bf940005508cb0b70ef47cd3ec1f100ba7d587f3cedfca00016f0b70fa405f3ec1f5a1faf257f28000aa03e63edc6589e865c1c618085b87ca3f51520fe427e3e91f10f805a8,
0x575e669328190da78d3569a34c1a5cad85612af955caa64c21c34e5e9984cca66933699e4cfb7d841a0003058fc15fc1131f4197871483241d199dbe6b6a0b5a3487cc2d62a60f80b4c3ec0e2c40e026200334b4d157e27e34419f1a54d3b69c0a2848b01256b2b2d58ca9c0000fc07d089b41d37c5bca16b1f211316be3ec,
0x56d416b4691f043948271f34658b44a3652e29a45a82d616e15307c05af196441448f10254e2a5e20620d69f0000c163f057f044c7d065e1c5226d06483a333b7cdbe2de55b505ad1a47c10e50f985ac54c1f016996be3ec882352859603e25e92f00010d96b09c08e030271028844e603a270faa614fa5e6100103cd18670,
0x41ec0f481396687440021b29799516281103903c386d2a3381940c8629514bb4d44fc27369834b959eac2560aaf5572aae5532a5d5a2d3a34208a8a8000129a884e208662699c224e1c44569f1c1c9ca96f4b825ce0c2558198417ce1a72f000182c7e0afe0898cd0b543e832f0e291368a740d20c907483e333b7cdbe2de5,
0x60360008f818006685aa1c5206907c65a1f2209c5ac54c13f16b86583301970cca21082a479000232c2d92d70cb620e0022ab1f9c1591052ac0cc0e1a72f000182c7e0afe0898cd0b543e832f0e291368a740d20c907483e333b7cdbe2de55b505ad1a47c10e5209c7cd1962d128d94b8a6916a0b585b854c1f016be20ca90,
0x4ecc0008f80cd0b5432c19902f066c5a58862a4105682c3bb1df220e0008f80cd0b5519616c96b86640bc2d6c42d97037a1b19dda08e5b72ce22e80011f019a16a907483e42916b86640b988516260c20e000002e90648272d40cce2130b0010007890800065635841920f5058a010ae459d2ada9a0e0470165c1dccee4727,
0x4118054842c17e0349843869cbe17f0c14cd37d889443f22288360d80003058fc15ecafe582044caa03342d50fa0cbc3861c40e2871839244da2ad13e8a740d20790646676f9ada82d68d24731f043943e68cb0b4a21c0084159d9cef200e886372e21670e387c41c0011f019a16aa32c5a22d40b64b5c33205e4435520764,
0x51a68da3810000c0438c32e0f985a65a819944f0a9b110858204d030d4b4af256e210cac8591c08e020c9058a010e4e00805702b4fd85723f3956ce1c99a4cda3451a68da00047c0c0060219a16a871438c40d20f8cce3e44138f985a65a22d40cc8b5c0bd887c42015c0ad2adc436213107883422210e75546ea3551a8099,
0x47d9112695091c48aeb28124049538a9755d34cccc64232fc0edcaf458e1a50d69ac44a300011d8fbe03200b42c102895f6a5a53d296d4a4c22669a7c8d1469a368e027028881ca1336985000182d5fcb040898e287186670b58f90f821ca1f30b4cb5033205b8cc0b4c5ad3b509f84f9111409b52e16081a40a20612bc95b,
0x400060b57f2c1022638a1c6199c2d63e43e087287cc2d32d40cc816e3302d316b4ed427c88a12f000031523ba06007c01846d1c040002d389e1da99a400213ec44d778d33881aae952ea9c123b4513109984cf0000c163f057f044c6685aa1f4197871439241920e8ccedf35b505ad1a48e63e087287cd19616b16b8b4c54c,
0x48ee81846480e0031114109c44a22070119a4124e5000e4c29c3d33620d383a3451a68da276814400510a8849c34e5e0003058fc15fcb040898cd0b543e832f0e2871839241920e907c852333b7cd6d416b4692398f827e10e5209c7cd1961699688b505ae05e0cc0b48d0a2d34454e8d1116a526113348d18881ca1336985,
0x62784465bd21307c44f388cb5292a68cd3801bfc0006001c519687c82d61981698a9913d88c352d2a88ce3801bfe22095b4698000c0438c32e0f985a63322d4153622ed2a1238915e9d0248092a7152eaae698194081e5e61d134f800060b57f044ccce16b3e0872905d1162928c380024af29980022264821630ad1a9695f,
0x488cb7a1f10021406a1313d13c0aa6c8902fc46c1e859a6a48d952de0002ff0e2107c65816a02dc7c427a2781528fca5af88d0428b5cd491bb25bda282322a09520002814273257d2b432218e8b8da967464a7a53133299b4cf1c1d1a08d346d13b40a20002ff1808c103342d50e207183923339f047cd19616982dc6645a8,
0x5596ac654e1c1c1088d046d13b40a2701381c46222e99b46888353340002ff1800c0460819a16a871038a1c60e4913683e333b7c5bcab6a0b59f04fc244c1f346585a60b71980cc8b505a60e3c4700004d525e0c8c62a54829988c8426d1488d14b533299e4ae8000bfc60819a16a871039241f199d6d519652d8b5016e006,
0x4e1a72f4688835334984000182c7e0afe582044c6685aa1f4197871038a1c60e4903c83241d20f90a46676f9ada82d68d24731f04fc21ca4138f9a32c2d305b8f88fca5a42d109f623a00025792b061c525000c46c5b42c684da060e84741463012c07c0383f0b52a23221814b1a20cf8d2a69db4e0514247122c0495acad0,
0x530a9883869cbd3309994cd266c41ad3e88b23411a28d346d0000c163f057f2c102263342d50fa0cbc3881c50e3072489b40f20c907483e429199dbe6df16f2ada82d68d24731f04fc21ca4138f9a32c2d305bc478abe0b588ab52623495d40c1d0918c9834cca3411b511888b8cf8ada0c62b6266d30a3482bd2a45173116,
0x4bfc6003010cd0b543881c50e3103483241d20f90a46671f21f0504e82f1f301805a60b689e09f0aa43e227816a0b4d11f2af82d622ad4988d20512be95a6a59d1929e94c6a544746ac58e6478edc40e5f8882108cce0baf5de1988cc6d3569a34cd584abe55d2a5e23911888b8d2067c0c654895e8ada56c45ca2dd306984,
0x624200288796292e09661a8c47e21270d00047c0bfc6003010cd0b543881c50e3103483241d20f90a46671f21f0504e82f1f301805a60b689e09f0aa43e227816a224096f6a4c4201860ad2b9156c004d1729680049cc2e36a5a04129ed4a813a66533408446823451a64ed028c2c102881a46d1c0a22f109386a66c0011f0,
0x44f85528922a5d596abe69c34d0cf8baf10c0000cb0de50b5a3483943e3891a5c1a9510806182b815a5722ad8009a2e52d00093985c6d4b4a72530e1a99a4cd80023e06003010cd0b5438a1c6206907483e429199c7c87c141396a06643e6030296c5ac2d803102d8a9827c13f13c624505f4b400023e033440d20c904e5a9,
0x503483241d20f90a46671f21f0504e82f1f10f980c02d305b169a27827c89334a84fc28a123891557f0125632a7152eabe69f000113683a3e08729c691258914481034084468a34d1b44ed028c45e213121386a66c0011f02ff1800c043342d50e2071438c40d20c907483e429199c7c87c1413a0bc7c43e60300b4c16d13c,
0x6210d4906182b4ae455b4ae80090310433a1232518d1264cca6691a08d146d445e2131214cdc09ce1a0008f817f8c0060219a16a871038a1c6206906483a41f2148cce3e43e0a09d05e3e21f301805a60b62d344f224ed4b3a3253da9495f89226691a28d388bc42624299b8139c340011f02ff1800c043342d50e2071438c,
0x4e1a72f89190fd3320003058fc15ecafe582044caa03342d50fa0cbc3861c40e2871839244da2ad13e8a740d20790646676f9ada82d68d24731f043943e68cb44a6231127813a6691a3117884c484e1a99b00047c0bfc6003010cd0b543881c50e3103483241d20f90a46671f21f0504e82f1f10f980c02d305b169a25096f,
0x5ba4df347a44ad9da720894a60d3089854cd266c41b109890c1b0e1a72f89190fd3320003058fc15ecafe582044caa03342d50fa0cbc3861c40e2871839244da2ad13e8a740d20790646676f9ada82d68d24731f043943e6895000a21e58a4b825986a312888f4438e0e9834c2261617f0c186b912841b0db88b442624306c,
0x40003f01f42dac898bc421d11208943e41f744f625aced390266533499b00017f8c006021c40e287186671f10f987c83328cbc4b03f712a334b4d224b0688301970c72631106b67549267885fb7d886a445000182c7e0af657f2c1022655019a16a87d065e1c30e2071438c1c80e491368ab44fa29d03481e419199db74dbe,
0x625e3342af803816b11a7b02041298d7c1ab0d2191ea912c715e91730b089220510308d0387a665334707896442624270d381345c0011f02ff1800c043342d50e2071438c40d207906483a41f2148cce8e61f00f887cc8e31f21f0504e82f41a8b722787e516b1530aa476b13f0b4e25c28810934a9530735398082c41820e,
0x533299a4cda67933eaa5556aae4c86d2e5531c1ce1070983e44b22131218361c34e5e9854c2260c4010bf33834d558420c334b4d157c20b33134cd57468c69e2b6041cbde6982ab952edf63810000c163f057b044caa03342d50fa0cbc3881c50e3103481e419199dbe6df16f687182d68e65b587297887c1417a0d6278447,
0x422655019a16a87188ab40d20c907c6670b587287cc1c53e0c6585b80062231e30ece0081f689f8fce2d22a644c462800d29a1d58ea87530461c240005508cb1e30fce06202f95305b31300069d58ea8753834c1fe25d0b285e0c5462608b86c881442053329929f5530e1f000884a1c50e114435404ca25913ac3061ae998,
0x4cc4d3355d1c2000060b57b044caa03342d50e3115681a41920f8cce16b0e50f9838a7c18cb0b7000c4463c61d9c0103ed13f1f9c5a513284d3d0013c3232a39520464e0026b80008d82da155418e0db13013f2af617f109890c1b0e1a72f000c3883866436972a983ae64f6982ab8e0f0e10f99989a66aba3840000c16af6,
0x555caa6552aa5da7c20e106082e0d067532e18e4c629834c22614e1a72f85fc3061ae99b6fb112958ed36000182c7e0af657f2c1022655019a16a87d065e1c40e287183901c9226d15689f40d20790646676dd36f9ba4df36f6a3d42d713302942689d47523aa8b8a262001871070cc86d2e553075cc9ed305571c1e1c21f3,
0x5c961ca5e4112089513c22344d0628534897445d1a208989900061c50e10e187cc3ae20710942c95310d984a42f042025814f09f050228769544bce04701896c1f0e10707896442476f1212fc445a0d8200211c180d186703349988cc6bde327990c514d3c69ab4d04fcd33139b4c1a5cac556c2b5d584ac155f2af5574ab9,
0x4e9a4ed02889d45367070001541772bd05ea2f2088f1963e08b4e26e73589a34a9a7c27355caa5c0008ab0e3392c394bc8224112888d136874c3a16650de86fc308a3ab341470a6c52a27538381ece9a4ed0288000aa0bb95e82f517911963e08b4ca9844789abace18e28c13e3571aa2d2a69f2af44e6ab954b80011561c6,
0x55a8acf562ab5d57aab9556aa9552eac700015411368ab41d38edc8ee4b71f872a274e89780022014ecd44019c94a610e72a7c38400313887144dce0e70885bc37851c2758610a540005505dcaf417a8bc82239f34faa7e53fc9f9a32c7c189cc400116cdf28294c916c7080001540fcc7d28cb0b480bf1381909521669135,
0x56c8b685be0fae278c036a344e9a70d3b69d19f8d14686336aa5a266ac769b44ac88a43f225113c83a3f52178fa5bec38e2e60eb8be30bf1c5171000060b1f82bd95fcb0408995406685aa1f4197870c3881c50e3072039243a22550f088c456a26d15689f453999e27713939bc3144fa28814fb5404ca25989b0a284fcac9,
0x410c52a84d00060e0cdf3839c200005508cb1f945a87c13ed0b480bc06289f42680ce05d03901c4a064f528880061df0ca84842d99be70838388c445221e40509083e81ff3992a6227869634819d0cde6683459a1cd000001f815407d03e01f10f907cc8e9477a3cd20e90948024111f03ee0b8c4f5c3473000005c56deb5e,
0x51a28d388b9c040005fe30018081743881c50e307c03e21f20f98cb45a819920bccb82d405c16905a654a2a744f0ece0088a02535a90d4b5b93bf2164088053815900675c392c26a0d60a404614c0a9e535276c4fa27070800017f0c045501c30e307c03e62d40cc865865c32b4658fcc7d23f28b50ff27c12d11f685a513f,
0x466482f32e0b501705a41699528a9d13c3c61e60ecf14201840809451403810c085d02e4393003461a30c28c13b89cc525862c45c0005fe30018081745501c40e287183e01f10f907cc65a2d40cc905e65c2aa1f845a87c505c1f64b482d32a4017628257a1a40009a947e84728051ec046f75400008d894f4a70aa9a970b2,
0x4a82533000c504e9a4ed88ba34d1a205189f9c1ce130c286f43161810c600017f0bfc60030102e8aa03861c40e287183e01f10f907cc65a2d40cc905e32c32e195a32c7e63f91fa8fac7e13f28b50ff20b82d21688fb5143858011c07e03d00913449804728a01c080005fe30018081743881c50e307c03e21f20f98cb45a8,
0x471883a41f2148ccc3e01f10f907cc8ef479a41cb50332417a0d46583ee0b805b5bc0b6a5bb2de96dc3ed8a215e86900026b11fa11ca2fa7b028a86222e885880cc0582f025a11d094a495664253929a2c91620af45580006a5c2edd2909384a4508e047011850bb05fe2f418c8c7862a7260068c7463852127c9450a0c53a,
0x40e207b047c240e9a5080329c8000055089e1e40ef82d32a61f48fb7145874c3a16650c8000c3d460908d870c1f216e1f48a1b225920d1786288e14d82070ff1a3cce666e22690c485843486f437e184e283841c1c43e232115084d5f2732386a8e1ba8dd36f480023e05fc2ff1800c043f02a80cd0b543e832f0e1871038a,
0x4e030b2859c25c00113c3bc1dc0f3c0083b3c52408f0342688000f307903cf002629004781013461490b98a34264e050d185e00022787983c81df0f1679f8a380ec9670b000040858d90bb74a424e12870138142a613200089e1e40ef077c3c59e7cecd146874c2e4a2a53b7598bf86303090068c746385222a0acd0e0e709,
0x60cf14585bc31484242b4a7199ccdca290f887f0e7d01684a42c215b149859c2ca2910de86110ec884e282269a3c46d0978a3a8e1ba87023901cc21a30a900047c0c043f02a80cd07d065e1c620c90a46661f00f887c83e6474a3bd20e33232e05c02dadec6f20facf307903be1e2e29446c154000145249e39f00ba1470b9,
0x4f187903be1da8cc67f23f31fa8f8a0083cf89e629ecdf87aa2d629b0ae3839c222710c20001540f191963f91f98fd42792771f6c5a47c116a453811c5358640004e0e0003c64658fe47e63f51f6c5a405e16a017229b09b1550aa40004f827713c18a714c8a4c39215200089e1e40ef078a0041e7a2970c8272a3751a8054,
0x61364953a19d08e8202c00042c219b14f810c2662970b23809c08e06730854c2e0000550474a3bc2da3eb3c61e40ef077c3c5198cfe47e63f51f1401115000093d09ca058029453a18a42b33707f212846c8a644e228b0b716d90849b866700007c48ed0e639f0058e027038549c1ce407308614378000550474a3bc2da3eb,
0x407a03c26893022a10c021810ec86644271410c4ce62058a5431e1a270210e88c04502113982a6228867d33f1a24d0a68633b99e21aea386ea374c0011f02fe17f8c006021f815406685aa1f4197870c3881c50e3106483a41f19987c03e21f20f991d28ef479a41d1e890048223e0b50332417a0d46583ee0b805b62a22bd,
0x513889a44386142b414409ac03dff070d4c2a611306982397800249460b8a9a04801b0b03a6a062134f406a58c8c64432104f8278a905472241a2218f013810bacc4387083849ccc3e21fc38142c8e600003010fc0aa03e81c60f907cc9042d40cc87dc65c0b5ad7d6ca6631f60fac5b877f00401880be7908a942c008e03f,
0x551d08e1db8e8a2125f82f34485a70d3b69d34d9a7ad3c69ab4d1a66278698099da5c397564ab5159eac556e2b61584abe55d2ae555caad553176152ed4e563375147029d14b8a44514d4743621ad0d48696bf44ee1830bf1d70e387145f12e61710c30c1d536a96938e9c64e2a71138690e484a411206902480a2a915089d,
0x618ea4e1180b4cd104ce224000045054852b1cf8d08322858110801a8145991d36134e8118c8c5812209087014e8a730de21d99f1d9021d85d45480030b2870c3661330943811c060f823610287f0e610e2862b87d5307093841c1c84240c20010ad5f273371410b0d186703349988cc6650322190ccd4a968a8c4f5ba6dd0]

def c_S8 : List Nat := c_S8_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg8 : ∀ a, EntriesSat a c_B8 → EntriesSat a c_B9 :=
  autoCheckSeg_sound c_B8 13 c_S8 c_B9 (by decide +kernel)

def c_S9_0 : List Nat := [
0x64946058abc289dce924493249c00060a22419787d638e302455a12aa741da8e84bf05e613c099c72aab9556976152ed4e5630eb07183880078a28be25cc522971149078b3c51e24f10a5a4e32715386901443856828813538ac54e1167206a39cf800124a89e112c0102791c7c55613c99e4cbac1d60000030547c0cc7154,
0x401027813dc56a2b10b286cbb2213309411b07f03e21c134619a4cc464354b1a25a76d3c69a34cda5cad456c2af9574aa654bab1853a28a536a96a2ac2303fbc54e2ae7024a3351d32a996000492a2787713ce912ccca3eb8acbaa21cb0b08aa9c0800124a89e112c71e7813b39dfc4f827e004456029a5f0522a725110000,
0x5ada8ef47c35d5af627d8ada5c6014685411239952cd48334c0683fd0f8863323218a3b51d08e5475838c1c4003c75649f00042bc9287408561cfc0567158ab9c04e067078459fe22a8721390454e16400092544f0efa3f01f71958cb83341f40e187185fc2ff1800c043381f00f887c8d606b235e07dad6d477a401aead7b,
0x5a74acf14b986030a5e6133aab42885f813c2ae552eac61452969a8e8870ad000249513c3be8fc08963ee32b197071e3e01f10f907da27c13f00222b867d10faa5a1bc66982007fa12ae7e8628ed47423951d60e3071000f1d5bfa9d907158ab9c1e1167f88aa1c84e41153000492a2787712fe17f8c006026b03591af03ed,
0x4bf027855c8568bcc2675568511a70ac9148b075a68abe54bb51cbb0d4e5630a294b41352f8a718b989c52e2221d38678b3c51e24f110ba000492a2787913be8fc08963ee32b197071e3e01f10f907da27e8aec2c22b515538122711509014821e20f1278a3c5c358e427208a997113865cc4e297c538c5d86a704d5a68abe,
0x62c09468ab800249513c3c889f88960098b0bfe5e98e4800018122784481c745822baa9843621ad0d486945445793229948acc278e427208a9b5fa18f0ba000492a2787913be8fc0ccc3ee1c7c57c9350b2016800227877d13fc57a1303b51d08eb0718388007ade87284e2243813003d0b002093262b87158a9c55ce0515b,
0x4e067073869c3ce427208af000249513c3b89df46685aa1c317f0bfc6003010f81ac0d7832b02f1af683441280204f027c8b1426076a3a11d60e3071000f5bd0e509c4487026007a1600420209324e2b1533811e20f1278a3c597113865cc4e297c538c5d86a704d4bcc2675568510bf027855caa5d58c28a52d351d10e15a,
0x452228a2f89730b8915f43621ad0d48693c59e28f1278860ea96938c9c54e1a4051548a844ea27110e15a0a204d62c0d474a335f8e2b1538abc22ce1a70f3909c8217515e000492a2787913be8fc0ccd1632b280081785906a435c2034c8c1da8e2001e3ab24f800215e4943a042b0e7e02b85a42c21627158a9c55ce02702,
0x518c034383c22ce409994ce800227877133391100103881c817f866c3e21f535e065c5a42d61f6cf9454c13ec590aca00205e1641a90d7080d1d391a10951da8e8472a3ac1c60e2001e3ab7f542d1d9074101a458a2ab16185f08803ec68033417e0bccd3869989e04ceac955d2ae555a5d854bb539016ac670f2be9ba8a38,
0x552ed4e563111452e43f148912853a43514517c4b985c430c24cd25f0d686c1e2cf147893c430754daa5a4e3271538690948122751388870c2851026b15584ec5822c2d474a32510e2b1538ab9c04e047038459c34e1c70f3909c8217515e4cfc58c00124a89e1e44efa3f0225c595a9295d82034fc756cd47f542d1d90742,
0x475649f00042bc92874039f80ae16116485b8d1c67635c0070d3467233819b9644aea5832b40008ec458d2ae039015800858f2c75637091864c23e1830bf11588cc44220910007d43b21c53421a20cf86703349988c9e6436ce99e0bccd3869db4e9a6cd3569a34cda602676972b255a8acf562ab0957caba5572ab554c5d8,
0x61340790339464a0709659b45986062ec4aeb4fce0f0f985b422ce1072000044f0ee26603ed9818fb039019b1f007d477f1691de45b84443e516b22d0abd54b89f2024d440001e1888b16788001e0a085198288bd060695d383c3e4e11090845800232c7db3ec1dfc5a477916e1fa8fa45538b343a87423951d60e3071000f,
0x4cce00813e17f0fb66063ec0cd0b543861c80cd86707c03e20fbcefe5a213dc5b613407802c14649de00016f1f60f882d216e33159622d802ec5b09eac9502e80000c07d83e595385b316b84d441d04470800046586702d21968b705ac5ae8b54269044828885a5cce10721473000232c3342d50ce05a432d16e02f0b5b169,
0x45a455202e0b522df0c33f1949000316c2a68ba46063264ae9c1ce110c6845c25c0011963ed9f60f8877f3b58b705a42d82a9c5ba1867e329200062d916b2a68ba46063264afa5762d0d3f8b4c59cfcee7e84a3520916ea823b32321cb0b48561cfd188033011805ce0e7084cc267618d08b39024b926709700044f0ee227e,
0x4aa47cb2a711122e6d2a1532f09a8cd4356f45c5aa092e00002e8cce44a3f20fbc888d276a0ab2c1788265a2071a2e4d2a1398969572aa554bb4f800044a222209838c4460e545c40024f027601600a516f383c3021160008cb1f6cfb07c03e20b705a455202e45c0a490c38541c2218d0c5845800232c7db3ec1f00fc82dc,
0x4cce44a3011818c12afe0898e307203366f89f907de7873d093d10482dc1690b60aa405d3e5c5d1a54d3e135894c48a8c35592a8d5391720d49604aa90610011fa82320db05795a1a9634e19c8df86c096d69f9c34e427208af266d33a93149980022787713be999c8946023030e307203363f20fbcf0e7a127a20905b82d8,
0x4bb040f2011940c88d9d34534c1a5cd3b5572a995a8a9714d4049a890c609a8510894a6d1c417113870c01c6173138a8878459c8000113c3ce8fc0cce0083ed9824fb038f13c91162ead9d3281a29a60d3b5572b5152e29a80935122e640f2f30e84a142f77a042680db0ec17593d8e1108b390431d16a00089e1dc4efa3f0,
0x45b855202e9f29760bb45e8111e2f0d9d33698c5ab30686a32b022ecd5000046587e06672250cd0b5433619c36e9bb67e42d111110485a42d402e038d1770042c6da48bb485f89dc4fcd2a139c18557aab98b8aa5da7d08b3869c38e420008cb11286685aa19b0ce0b444444121690b500b80e3111839517686e8e8472a5e6,
0x617e24869545e1b3a67869f34d848a8c35682b1d564aaa54e45dcad03394b6a5ada7f1748b845b933b0c08459c8126600089e1dc4efa3f03339128c047db3031824fb0afe0898cd0b5438c1c80cd8670dba6edb785be27c03e20fbcefe5a23b59e1cf424f422220905b82d216c45e61e225f1350a5616d08b0004658fb07c4,
0x5a54d3e12f895048a8c35552a8d538000225111104a7d30e3c5f945854b3a88290e1308b0004658ff079f02e95205af17d66a1d7a1160008cb1f6cf022dd8be42b94f88d08630000aa07d83e01f104f24ee169c5eca9600151614689d87543a982940f20543839c2618d08b0004658fb07c03cf8b662f4d3455f99a44fc200,
0x400113c3c89df47e066722500204f8d783ed9818c1238f19b0ce07de77f2d14609b3a67c32034e1a5aac95512a5c5202546a34601aa043f60e80007e06672250e3cfc8444412a11569eb6f0e34605b3a66d318b00e0d0d3e6950fa538642f4e245fc0003f0333912871e4440e3111889118054baae5a86273000071887717f,
0x47e066722500204f8d783ed9818c1238f19b0ce07de77f8c1b674cf864069c34b5596aa48c0888437508f8bcc5f22f7175168429498cea625691da05e73e02000d802d0b08b69c04e050ba863c5787503aa0a2227113a90148224247d242f4e210d54b444a53690fd83b0c01c6173138b08b8bd425c7105c4443a70c758720,
0x400113c3be80204f877e8c340bc93c73e0171c0400113c3be8020efc2798c2c5ece7d0b08563230e047078459c8000113c13f00204f87db3ec1f00f882d38c2253da96d4a40f234401111780d1da0eca7634b725a12cd1828bd425ce1c721390457933499b1d48ea875889c481a4107105c4443a70d26093100044f0f2277d,
0x4004d2e2b6aa9a2e2a97563b4d949221169f8dd86851694111f9ce1a99d6fb250da8d01a3909c8000113c1f8199c89460616e11106685aa1c80cd8670de16f691245a455216a9e34f987f36e30cb631000d40b205ce1308b8561d3ce408b500044f04f62dc2a901745aa4f58c3800096c49485680e80570b08c29c04e0515e,
0x552f1898459c34e1c7216a3000232c27e32d05c08946002220cd0b5438a19b0ce08922d62a61f4c6585a45a4ad787c85a62d7344da22d396833499a5a3328c515640047e9057165217e00813f2f3d57b08b3869c38e420008cb05c06685aa19b0ce089232c2d22d256bc5a668334986641c58c4b4e959e68614b3674b60644,
0x47570c61d6422ce7f0ac3a045f0e4047600b933408c48400fc59e128ea8872c2d21630ba8c342c22bc702000182a2787913be8fc0cce44a00409f1af06093ed89e071f18c808168e17e0025e1c22ce1a72100046586685aa224b419a5aa9005b02f23171080852ed8adcb9471c00094d50c12b4098049c2488bf2aa953ea9c,
0x415f18a1b40d7c65a37519c8d052e696c69fa48d2341ec0d6a8dda91188201176072a53f28213f063a2f21773d0097a815165c26e30e74f04bc26a20117d45ac5c203516e64645ea13a38c1c411163064352e61710c310d686c296938a9c3484a40d20289d44e221c30a1353819c1ce107214cc266933a99f6fb425c7503a9,
0x4eda76c53926f13748ec474a21418e0b08c6b519286f4d8c6459e128ea823b43962f90ac39f805e1690b0858c54e2ae7023839c20e1e72185d457933099b8b1c59612f1861d40eaa18c3ac8459c8000124a89e1e44efa3f000409f1af06093ed89e231d0a284e454e2ae99c4cf80024951f03338e3866918d3f525b6316b98,
0x5abe7708b7461218117a2d1156d518a8752a9dbcedc76d3b626e910a0fb06a831c160d464a1a50a31af4d8abc22ce1e721390425ce7c00092544f04fc66722500204f877f3ec1f6c4f276b16e0e3a31f1876a5c2685dd17d48e13f22e0d481a145b991917a2b80cd86611710072b286687701481584ab055b8694248ede76e,
0x46685aa1f40fb88923ea3ea373973f19186e8e8472a5e62ec103c8046503223674c66d2b54d892217e27e69834b957aaae5532a5d58ed365248698422df686343021167206a300022783f03338020c127d83ed89e4ece78d57b2bf82263342d53784f807c42248fae32034b86215f468426618215c155a51e8b8aa5c01d170,
0x4e1c7214cdb7da18d0c08459c81a8c00089e09f87e06670041808c127d83ed89e49e8afe0898cd0b543e81c60cd86703ee3e01f108922d802e8fa8b485a869fb41c6587cd8c937c975ed32696075c342ab554f1950c6627012736761af0c132834ac54028369a34c1536ad7560aaf955ca9754e2665becd4600015407e0667,
0x5af06093edc6500100e005aaed8b1055f00129a84e026012745f956caaa54faa5d57a27e85f956211670d3871c85a8c0008cb11286685aa19b0ce08884492d2342da3ed076968cb0fa681a8c9844cb6ad4b001435debca6a69a09c1a5e26012a2afd56caab5552a8d52eabd13f42fcab02488c8903cbcc2ee1d093f21ba70d,
0x460851e45ac5c1a8d16e8c245ea13a38c1c4460c86a5cc2e245d61ad0d852d271538690948222a113a89c443851026b18f25e8b2e1362bb16845f09304c675311b48ed02f39f0100054016009463a2a67013819c20e430ba863c57933299d4cfb7da2c716584b8ea87571868630eb2116720000492a2787913be8fc001027c,
0x557caba5572a5d5382484ccb7d9a8c0002a80fc0cce7da19a16a87d0dd43b391250371956f92ebda64d2c0e1868556aa9e32418cc4e024e6cec35e1826446958a80506d3469834b9536ad7560aaf955caa654baa704911932820bc9e8040217697609fa3958c945a86d032e1a98df06689734b6a5ada7f190030426a20117d,
0x40105753b5c19068870d38700023e033419b0ce105883219602f0b531982b302f400501b2b41d9ced433838680023e03342d50cd904832c05e16b8b4f1970070cd466633200016c0b547c42d116b0b48d0b8cb37c975ed3269607cc34c1a155aaa78cced5b31989c049cd9d86bc304cc6d2b1500a0da68d336982a6d5aeac1,
0x5ba84458ce2f58fce00005d1958b444491f08cb63360022c740886b91998cc29a8e1a70e3908951546260555430449ca9f86b89c156ca9755e89fa17ed468459c8000113c32b0020fb43342d50cd86705a2224a0687c28352d6169065919a007465ce1e0008f80cd0b543362d12090b585a419602f0b505ae8cc95cc19a002,
0x489281a41220b10648351f09690b451a02b0b24066289c44e80023e038f40f210106a5a58cfb4cd57666313ab675a5467869f34d848a8c3563aa7233a43552d00007e06672251f6871edd43f2111089119e8c035400003f0333912871e7e4222112038d19d6ce998cd14d3369daae95a8a9714d4049a880003ce8fc0ccedf1,
0x5a5824e1242b59596ac75632ad9554aa35502a7d5387218459c821749984ccb7d913889d45410d54b444a53690fd83ad4600044f0f223f03338020efe7da1c78cd8670dd43f0112438f1a1004038017c0bd2c415980045b719c8d4c6f8a6a8cd466ce1a70e390c25e1af08b390000227877132b0020efe7da19a16a866c338,
0x555ca978d0b51a33d19c86043147183882119128b985c42fc435a1b0a6d4e2a70d15089d44e221c2b47218459c81332df61da8000c1513c3c89e747e06672250020efe6093ed0e3e3445586448ca634119f54c09dc3fc20055d99a445a21d699b4d224668833e198d57e20d6ce89f949267885fb4eda70d3614489c04c0254,
0x63482772c8aae46b8a970072b286a67701481628ab676f3b71db4ed8a724dea6e910a0e8058351a31af4d8d146522a71573879c84e410c78b1c59630c00092544f0f2277d1f800204f8d78304c68c3ccdf232f2ebda64d2c0f987b156aa9e333b56c4e024e6cec35e1830bf3318a80506d3413f34cda60ad7560aaf957aaba,
0x40b005286ec2546b834b2c895f4684277133431a18057055caab46aa33619845c552e00e56535192869421a99dc0520f4d2ac1628ac255b3b79db8eda76c53926f53789ba44e22141d00d506382c0e047078459c3ce42720000181227877113f112801027c3bf8cd634b0a1869c24a31a7943c49e0a2a600092547c0cce5ff,
0x60445b612a2a8c4c0aaa860893953f0d71382ad952eabd13f42fda8cc1c390c22ce4000089e1958010334224a0687c20b98d3803c7571a32f89e2cf147884e3221e31b1a58c31c562a715785d457a2cb1a48b19c84e4000092544f0f2277d1f800204f91a67a00ba45dc2f723b13bc9f850a872800402f0b427813b21610b1,
0x52ba95c69fc6663500028cc29aa3367073869c3a12ec1c390c31a11672000044f0ee265632c1980bfc27a2781dfc88878d3bc9e646683881c80cd86706063ec1f6cf802dc224a0910588321f10fa87c28352d202e0b451a900402f5730bb62b30dd46d03390000ce8ee278d3cc8cd066c338224a0906580b72d6c6a022710a,
0x5a6427069789804a8d2c1272afd58eab755b2aad554aa35502a7d52eabd80809fa17e9984cca675becc1c390a40921243552d0eacbe29c6443c3161167206a300022787711f8199cbfc00813d13c0efe4443c69de4f323341f40e3c66c3383ec1f6cf802dc224a06a354e6c1a3b524ae68e7067b2446771682a6b2305e8326,
0x47d0de53f0112438a3e21f20f8108b1ad3b595aa0c20bf0043492356b1d58d9c34e1c721390000227827d19a0cd86702dc40da09d06a81f05c209235881f40c406e0347684b73070e4272000044f04fa33419b0ce05b8330197168e356c898d4c69e33e27755db4cd778a980ff0800cd2211106b6754926787af2ebda68d36,
0x62787911f8199c8945fe00409f46683e81c78cd86707d83ed9f00f884498d78ced0451646a4a5792bad3f4cca67518c7428b3c250756fea76445f2168034390000227877133397f801027d1c40e4066c3386bc1f6c7c432e6881690b5832d1f546b95301fe0fd887444266933e3674cfcd385648a41a68abe0001e447e0667,
0x6358b1d58dc23e35abbc5ef2ebda64d2c55aaa784e024e86bc30454028369a34cc4eed3056bab0557caba55caaba2e2a9754e0922354d464a19c34e1c70f4cc2665bec8c67f5459e128ec825e00f89182b726700008f42b03808b561367433819d04e84c1c390a4092125f14e3221c87ec1d8be42d00690ba862c22ce40000,
0x5554aa354e467635f0c01c60e223443ac0078eacbe25cc2e2435a1b078b3c51e2138c9c54e1a21e31b09c38ac54e2ae707845a67e3487213903faa2cf094764121000047a158426ce867033a09d0a174701010000249513c3c89e747e066722500204fa3348d83674cd265e0fe079a35c00805b958a32c36e1b595a0b511ab,
0x4eda76c53926f53789ba474a27110a0e806a831c1611b08b3c295fd509485a3b20e828c501a4698e2671438ac54e2ae7078459c3e1750c74cc45963491633909c8000124a89e1e44efa3f000446ca14017e0bf800072c7911c70e187183881c51fad6291b164641212b90f3129897c4d428e14ab4a9a7c245461ab41594ab2,
0x4e42720000181227844a3b91e788883358d998bc33cc2b8501e613030d5308114087e69533f3674cc423d0f635221b51b186f4100e9c8d085342546b834b2c895f4684d3869eb4cc4ee26673f15c1592adc55d2ae555a35519b0cc22e2a970072b29a8c9431a99dc14842907a69560b145612adc3521a70d2849438cede76e,
0x636a1c370f9921ab6d9d3221008bb0b7a38ac54e2aed2e55300024943f033397f8ee43e857b044cbf8600301112438a81b1f10f907c07cc8da42606aa3361980d7069600e2c895f5c3634013b8998ae0ab9556c5c552eaca6a3250cee02907a69560b145612ad9dbcedc76d3b629c937a9bc4dd227110a0e806a831c16070f,
0x55aeb1d85f89f957b0c1141ab06116c1c3869c851a80008cb09f8cce4f419a0e30c0433619c37b48921c54120cc05aa54e0b6c6dc0db0ec84d0bc05dc07b27e1474002f468539c1ce1108b00046580127723ed8b70f9a7d802f0b5236d09a03c0205e8d04e28d149916c8b438443161160008cb1dc85b87c03e69f60f8805f,
0x5574bde6992ad44e10d71502b5dbecd305572ebda58a9e1274304506ac14ccb4d157d0bf13f2af583908b3c59e28f1088709ac63613899f8a9c690e42720000492a27827e1f8199c0127723cf13d06687db16e1124f801c54120cc0fb07c48dc25c5044d4b0042c7a122296567b4e9b7868645f1c39336d3255a89c21ae2a0,
0x4f801c68dd387c36264831db56db3a644201176072800f1c61c562a71576972a9975e99969a2af800124a1f8199cbfc7721f42bd82265fc3001809ac84490e2a06d1a43e41f01f1637200f1d08e50bcc5d82079008ca06446cec6dc5f050b82701b236d1b584c1c562ae14448243621ac44530c0615a5caa68da2ef1330d33,
0x449d0d7860c2fc54028369a09f9a66d306972b5d582abe55eaae955caa68b8aa5ce2a70d4cc2665bed1a44a69f7d83909c4cfc54c26a7883c51e2cb989c52f8a71910e43f60ec63636716725900d89c404c243807a2ae7218be12a40650b002081089927024a1b51a18b08b390000249513c3c889f87e06672250024fb6449,
0x53351a40a2240d21c7883c51e2e1b10d68a997c538c8878c6a50c4e0ab60ff19a5a68abf13f42fc490a9c60e1c8618b08b13baaeda66bbc4cc34c956e0009254658cce27c3bd13c86684493e0071c2d63e41f09f66376e1f0f41920cbcd5b6ce99108045d81ca003c7591b88dcac6e11f1ad5de2f7975ed326962ad553c270,
0x5286254551898155429056542fc490a9c860893953f0d71382ad98387218459c804eeabb699aef1330d3255b800227866233389f0ee44f219a2bd822638a1c9180066c338224871c2d63e41f60f8466082f303c6f20522660042abc1c00df6981620ca0002207962a3365e61aac1152dc3a068a003c7587158ab9c34e1d154,
0x638102a07a1608b36c1c00047c0efa33441820f86580bc19802e637e5586448ca40011f019a20690808352d1c6f80045688d40ce401d1988cba9aa33670d3871c3d8380008f81dc4cac78d3cc8cd066c338224a0910588321f09690b5c5a28dec0a401102e884896954ed2e322466c8049714b71761a283944c09c34e1c99a,
0x45e895d8db34fd6f43942ec1008c88d2e87eaa9c68e35012d15ccb03109067c0a80107158ab9c1ce1070e4cec69026a8874849e20f1478b86c435a31b1531302aa84e0ab64b8a5cc0051bf860893953f08b60e09ad56470d3909c8000124a89e1df4cce0093b91de48883343ed8b708921c70b58fa8fb032c2d782f066032e,
0x616e3761b80d1c6765ae5e895cd6fa8e7085040019a0bd05ac7000051bf386c57933499b481a410f1478b1302aa84d6ab214b2b4218224e54fb07044c684222986110e1858c69c85a74ad1863422ce409704b8800249513c3be999c01227c3b91de49e44f42220cd0fb62dc224871c2d63e41f51f606585af05e0cc2382e6c,
0x491a022249809898003c268811529494b4a69f7d83909c4cf85112049093c41e28f170d886b454cb989c521aa96887ec1d222986110e1858c6c6ce2ce4b201b138809848700f45962ae7218b1c5f095203285801062bc0422649c0a3647206a3000249513c3c89df47e07db2249f023843252a5b52e1908d54692344148d4a,
0x401e3a02f3103cca0d30557899a04e8e58e0a5cd2e0a6a8dec66e37d1bb8cf89dd576d335de399c40066911334f1a68684891ab6557e211106b67454027e52499e21af0bf69d34d8512d3213809804a8d2c12709215a2ac75632add56caaa551aa8153ea9c8dd4314e2b08b3869c3a2a90ba4cc266533499b4ce2675bed1a4,
0x552eaa669834b8ca06446a31008bb039448d24a000113c331199c4f87722790cd15ec1131c50e48c0033619c1124c0edce1f08cc02d71c432834c1b3aaaf3198999a5657954e800a2ec56706982f8e1ac1c390a50da8c0008cb0fc0cce44a2220cd066c338224b73968a5a22d216a10480bc198c70da92c924ae8e84718d3f,
0x52de96e68a24a034308b60e1c84e40435225250da8c4022ec0e5000113c3310fc0cce44a13e1dc89e444419a2bd822638a1c9226d15660019b0ce1bcaded2249820c0edce1f0c718490a9b85faa5e274ac7695b4e1a76d3a69b18cccfc68a34319e1a8c0002a80cd0b5489b455b785be2de56f6912568a16d8e2899955f1bc,
0x43921b70db0a0e24a68433e435ccae64b31fc30617ed3a69c09c1a62d2f6968938490ad1565aad9566aab5522a7d538a9755334b8c8912331c9c1e116c1c390b51a1c27080004658ee23f032c1d986683e844db6f9bcaded3ed8b708927c16e2b745b9adc61f005ae38eaa354b895154d1c33f4b4ba3886446cec7152e2970,
0x4f170d886b454cb889c3217a7107ea9c521aa968894a6d21fb07488a618443861631b1b38b392c806c4e2026121c03d1658ab9c862c717c25480ca1600418af01089927028d91c8000124a89e1e44efa3f03ed9126390b32874c3200030f5182423616e1df10f86e04541cc5362a60d1867010034f1a6a66956cab0da682a0,
0x4fb64480b6c725a58baf54f387c49c1d3860992213e283697356d582aa685faa5e274ac70d434e1a76d3a69b4714cfc68a34319e0cdad9d8e3c71881e40220490547f65e62ec1778bd65d21d00e507343a61c8003c7111c26a31c5611715485d26663484720091234044493013252cfbec1c84e267c26a144481a438f1078a,
0x4e2b1538ab84d4f1078a3c5973138a88783418c47d29c30004928aa03f03339128bfc7722220e3c89016b0e3472a2730c51440a7c4fa265564ab3d5a8ac556baaf555abc154b89d980719d8c02b1da70d3b69d34d8cfc68a34319e0cdb08b217a71086aa5a22529b487ec1d222986110e18500046587e06672251dc888838f,
0x44de26a12f894c49a24769509155aaad05652ad9564aaa551aa7d5391ca69f41a0c62d9d8e4c7222f8707384422e3488b1239004891a02225480c87d29c38c6c6ce2ce4b201b138809848700f42c008315e0211324e051b28b2c55ce427208b1800249513c3c89df47e07db8e59760804394322003da5c38c553430152f19d,
0x44be253126891c4ea67c542b4a9a70d36122b4f95a0acb5652b1d56cab25552a8d53ea9c8344728c62707384422ce1b1544cc266533499b4ce37da348c1c48129687d29c321fb07631a92f84ec54ce4299f000492a32c3f033391284f47663b91e789e044419a1f6889016b8e6414e0bb015878431a1fb0f38600a6c52a28e,
0x466c3386f0b7c5bcaded3ed11242db1ce56d8a8d52ec038c02b1da6c678336b67639842f4e210d54b518d390c33e11600092546587e066722509e8ecc7723cf13c08883343ed112239a5686480cdda92b1d860882617e67010034d4cd21f5561b4d0cc50154ae8a0a038d33847c3f61e70c073f431557622114a8a384de26a,
0x554c7158a9c55c00124a33397f8ee4af6582044cbf86003011f682d61c58e780386b83741b70db06d65912d816a00047622c695701c80ac0042c6d63cb1d847c24618229014b0a0c4eeac9567ab055730bf8b8aa5e274ac769c34eda74d3633f1a28d0c6788459c34e1c70f60e1c85286d460004658f2244a2220cd11368ab,
0x4e1c0008f81dc4efa6563c69e6466833619c1f6889282441620c106483e41a9688b483e18e944083e60001f80fa1136df16f29f6888c44c0b5871d0743e45afc7443e6a7d3312ef000066232b1960cb465c32f19902e079e1f437ccfb416b4730f887c83e65be8fb91d31d00078ed47285f82ec108c80466332234cda5caba,
0x4c310d686c1e2cf1478860ea9b54b49c74e3271510e1850ad04d631b09c60e46ce2ce94a27113449804b224391c8fbe04c02280f006c01e00942c0084041264c6ca3491656fb267d33899b4cd26653311638ab9c0a11670d3874550e427208a9c2ea2bc00092544f0f2277d1f8474c17d1bf2b38008b1c35c53546f633670d,
0x40003f10e50e3e3a91991ae46a0b1c0028cc29a9a48d17103a9f63a519f8df09dd576d338e80800d18670334b4f1a6ad3456cab0d57e2261068a8050627e34229261af0c185fb4e9a6c28913809ac4c025412709215a2ac75632ad9564aaa551aa7d538a978e7c48ccb86396cec739a8d1cd8e5911487e44a21a913c83a3f5,
0x5a5cc2b2b82ae9572aad55342822e2a97771ab28ee0a421481628ac25582adc3521a70d2849438cede76e3b69db14e49bd4de26e910a0e806a831c16118d8ea35192869428d228bdfe8e526f33fc960cb035811c4ce291538abc22ce1e721390000249513c1f8c75557ca9769a2a74cded2b101a9893889c36f33949606b06,
0x46aa3301ae003a00a5912be89dc4cc57055caab62e2a97565351928c9434a11dc05211602c51584ab055b3b79db8eda76c53926f53789ba44e22141d00d506382c0e02702383c22ce1e7213900000c0913c3b89df066b1d62ea84dc006ca92fbc25472c3b61a58d0866c3551980d7001d0050e3b5fcb2257d324b4cc4ee266,
0x4f1078a3c597113865cc4e297c538c88721fb07631abaf6962a7849d0c1141ab05332d3455f2f79becd305572ef1a64ab5138435c540ad760e1c863ad1d38eac2ea2af08b3902661a66aba000492a278791333912438a7735e4c75c00049624700b00510fe8d2c2c80030d927813b2132ca946d81600a509884a8d2c684336,
0x4894a6d21fb07488a618443861631b0bf13f2af575ed2c54f093a182283560a665a68abe5ef37da3aad305572ef1a64ab5138435c540ad760e1c861167204cc34cd574a976a3000249513c19a199c8921c63b99f063b03a06e21799fd50992078eac716386328003db3a38833f4315a711ad5648a3ce2b1a484e267e2a6144,
0x4b5033b2b4423c5211d7057956465f1d885f89f957aa976a33070e431d68e9c7561751578459c8000124a89e1e44cce4490e31f6cee60b92d79e784f877a303c7655301d60d4427dab71c56de3674ca040f2f30e81b88fea84c8eac7163860078e20e2b1578d2427133f1530a21e20f1478b2e2270cb989c52f8a71886aa5a,
0x4b610910d88a5a322a985678759a7509f31db56cd0c2b06de367615847a32842c000040f62b46e8bcd0bc77e39fa1263a01c58e18e027024cdc27133f1530a22410f165c44e1973138a44530c221c30b18d4a3092175ed2c54f093a182283560a665a68abe5ef37d9a60aae5de34c956a27086b8a815ae998699aae92e2370,
0x538c44a5369114c308870c2c6344910bf13f2af63b03702d40cecad108f148475d52ed4660e1c861167208eb474e3ab0ba8ab800249513c3c8999c8921c63ed9dcc1725af3cf09f0ef51db84c0e8472a5e62ec103c80465032234b954cd30557000227866757b2bf82261c53ed9f00f3c6093e21f602d71da87e0d1c6ec575,
0x55ecafe0898e28c00d646bc37c5bda4490e29f6c6607c005c96bcfd47ca3cf09f0ef66098ee075a32309f20797987430fb59b14e99190501760c652ba95c8798d4068e3782c18dd8aea5b486496c212229c14b2b5159ed3b69d356cd146866cec76875838c007c764e2a7078d2427133f15309a8510f1078a3c5973138a5f1,
0x48921c63ed9dcc1725af3cf09f23ba000865b589e7e09118494e0a3c8b5828acd8a74c8c8280bb063295d4ae43ce16e3501a38de0b063762ba96d21925b08488a7052cad4567b4eda7468a34336763b43ac1c61c04e0470785d26697bcd3255a89c21ae2a056bb070e4308b39037d9a60aae4b800022783f03c89e70668667,
0x63bb09785d000249513c3c8999c8921c63ed9dcc1725af3cf4779b8838b1c3003e3b91db38ac54e1991a409a85112067883c51e2cb889c32e62714be29c622529b488a618443861631ab1b8b8a50d28494685f89f957a70d8ec0dc0b5033b2b4423c5211d754bb5198387218459c823ad1d38eac2ea2ae00092544f0f22667,
0x438c7db3b982e4b5f1e18750e8472a5e62ec103c8046503220002278771333abd95fc11346da0bd1c67db4121f001785af3e51824f887d80b5c781a96cc84afc5a1a7e1e632f36f1b3a7014cda67616400089e0fc0ee26671c60e40c043362222398fb67733e016a0b587ca1991dfc0106063ec0b605a42dc0b5477dfd4ec8,
0x415e5591978ced2e69714b81c54e027024cd266e34909c4cf84d42889034822424f1078a3c5c3621ad1532e62714be29c6443c635a5caa61332ab57bcd3255a89c21ae2a056bb7d9a60aae58dc5c52869424a342fc4fcabd386c7611745688478a423aea976a33070e4308b390475a3a71d585d455c00124a89e1e44cce449,
0x62ae00092544f0f226672248718fb67732d202e63c694c6a4b5290310ac4aba559042c8c84d20a220e8224188020ed67073841c38e4272000044f066865832d17f871038a3000cd86703e21f21f6c65c3303e016901785ae2d316a63c400075335919a8b2f3af23723bedbc8f046122f51af1d60e3001f0b21d5c3661331de,
0x400119619a0cd86704490e32090b480b82d716a23c80083b11da001d1e21b70db23c25a845d1c38e1e99a8d2240920678a86c435a31b1535d7b4b153c24e4ccb4d157cbde6992ad44e10d71502b5dbecd305572c76182283560ac6e11e2908ebc5c52869424a342fc4fcabd54bb51983908b3869c84e411d88eb474e3ab0ba,
0x55b6baf6962a7849cd3455f2c76182283560ac6e2e29434a1251a17e27e55eaa5da8cc1c8459c34e4272000044f066865832d17f871038a3000cd86704490e30f90fb68243e016901705ae8f2957015901400432252cd0618bb1c384ccaad13baae563b0c1141ab056371714a1a50928d0bf13f2af552ed4660e422ce1a721,
0x6175157000492a278791333912438c7db3b9c79e2ec9714b747963c69994cd46912049033c543621ad18d8a9a5092869465ef34c956a27086b8a815aedf66982aba11e2908ebaa5da8cc1c390c22ce411d88eb474e3ab0ba8ab800249513c3c8999c8921c63ed9dccb491e608c96fc0111e269225a92d11e438709dd5722a4,
0x107a0020b3cd246479da4ecc9653869c398380008f80cd066c33841aa0fc1705a58f40021a485683b4a59466f1e658dac7611e2908eb9c34e1d0d886b46362a71714a1a50928c27755cc2fc4fcabd8608a0d582a976a3422d838721390475a3a71d5]

def c_S9 : List Nat := c_S9_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg9 : ∀ a, EntriesSat a c_B9 → EntriesSat a c_B10 :=
  autoCheckSeg_sound c_B9 13 c_S9 c_B10 (by decide +kernel)

def c_S10_0 : List Nat := [
0x50448318f125c52d47073841c811c600089e0cd0cb065a2ff0e2071460019b0ce07c43e405e1f6cf883301969690b531ec2ae1d89a480ac00447aa3d2bb48f41c34e1c0008f80cd066c338413a0bd06a83b41fa06c1711eb2bf9dae0c20d438680023e082741782e06671ea00115c8aa80c5057000017482740d82e06631e9,
0x467082f05e1f6cee47c43e69f00fb0824688169865a5a42d40b723e0eff79fbcb21330bc7f50eac71638638117113865cc4e297c538c88785580022787913ce0e3cee46078f7c3b05e02ee845800232c77216e0b6149406265cc7b800251d28113c00f605f02b80000c07db3e21f345a71ed2782cd00ae74d84d4385051107,
0x401027c4123440b4c5a41970cc86611f26a4a531958d4a73f1d78eba8dc46dc7c23d87018459c811c600089e1dc466865832d17f871038a3000cd867082f1f10f901787db3b91f10f9a7c03ec00204f8824688169866032d2d247c61dc50f000c3aa1f433b00746d62d27088459c3d8391ed3839d88e4272000044f0ee2334,
0x5a60aae5de34c956a27086b8a815ae998699aae91751eb85fb07211628356089f957a27755c899955aa978b8a50da8c9424a3435a1b118d8a9c75a3a71d585d455ce42720000492a278791333912438c7db8f9aa423e2c1c3909c8000113c3b88cd0cb065a2ff0e2071460019b0ce105e3e21f202f0fb67723e21f34f807d8,
0x63ad1d38eac2ea2ae721390250928cd46000492a278791333912438d1f405bc7c8ac4b1b8cb2c7603436b1b70db0ad05a8847c6b635f1ba8628eb071000f8f7c7b63691b9855c79ce2a7073869c3e19899a8d2427133e135481240cf1078a3c597113865cc4e297c538c88721fb07575ed2c54f093a18299969a2af97bcdf6,
0x528600089e19887e033432b0fa072433619c11250343e41f10fa87cc3ee3ed20d4b445a430400207d91f56e24265fd43a01d58e2c70c00f1da97e0bcc423207998cca11cf6cec73a3e6d336982ae955ca9738ac69026a1440ad1e20f1478b86c435a2a65c44e1973138a5f14e310d54b444a53690fd83a44530c221c30b18d,
0x488a6184438615a74ad133834d55862838608800cd2d3455f89fa37d19f13baaeda666628e8c2fc490a9c60e422d290943106a925bec43f60e91294db09c4cfc54db3a67869b2b1c86aa5a1272a7c512ac68fa46363ad1d38eac2ea2ae721390000249513c3c8999c8927733ed18223ed19a4b9c66da28a98386b070e42720,
0x401c34a1a40d70af458e8cc0009a48d17103c7d44ccaaf6983228ca04ba2078000bccf3f01e8e81e010b06e23bf18ad09985e3faa1263ab1c58e1801e7153809c08e1a70e387c5521989988d2051121c7883c51e2e1b10d62e2270cb989c52f8a7184a8aa31302aaa1ae27055b448da8cd2c550266443a67c69c2b2c44c684,
0x63351a78d0c2c8e027023819c1ce110ba60e04d4288d9d33c34d958e43552d433c7185cc4e28eb0be29c68628e20b889c3845908cbf03b5443856a330a6a8cf893953e2545519c3a3371be144ab18490a9c4cc1c344e0ab61302aa8e4272000044f07e07913be0cd0cce38f19b0ce08921c73b99f6906a6091f089f00111f7,
0x4ef83343338e3c66c338224871cee67da41a98247c227c8fc802016a0e006f9580b1200019d0cd066c33840f20c86580b98fc014a2024ec000c3f87425e62079941a60aaf13315e86950b55ba42c072a01a15697608f247a2010000c88efc6973a8554e3458778968ae6834884833d4d00be05e8d68acc58e19ca5cc005099,
0x4d0844530c221c30ad3a5688800cd2d3455f89f9b3a67869b2b1c86aa5a8c6c2fc490a9c8fa3070e431d68e9c7561751578459c8000124a89e1e44cce4493b99f6a3f4f3f8fb9c0a19835a8cc8d72330c1c2c7000a3f027055b29aa3371be1242a7133070d8cf893953e28956309515462605551c38e4272000044f07e0791,
0x4e070cc00044f0ee277c13ec7edfd4ec88fc8d4cb100e053402f817a56619cc6646b858e00147e2330a6a8cdaa603fd0c51c447da33f1be13baaeda666628e89c34e1c99884e267e1b10d68a9971138644a536a50d29024e54f895154626055509c156c2895630835492df6891b519a58aa04cc8874cf843f60eb4e1596226,
0x55fc11319b3581ac8d78224871c2d67db2d116906580bc2d402dcf3c77a304c7f96fa0bd05a80001744490e382f1a2232f8fec66469434b2bd099955ed30328103cbcc3a160e09515460008f80cd0cceafe0898cd88921c70b59688b4832c05e16a016e77a3049f523f82da26ac26c00074324b1204e8474102580b0038701,
0x61c30ff0009c1e1fa7080004658fb62dc3ea9f48fac7d802e4801e8109a1758be85ee06d02e93d8a1450927aa2d4e1108b00046585b877a3ea8b48f9605d8ff8404b4d01b8fe8db86731991a14424ada25a553b4b8c884022ec0e561311fc1d60e3071070d85d3070e4272012a2a8c4e0ab61482b2800113c3c88cd0cceaf6,
0x5576d335de2661a64ab71272a7c512ac686b436231b15312a2a8e3ad1d38eac2ea2ae26055547d0e1c72139042c800124a89e1e44cce4493b98f840100039012ca61f70b617d0bde3fe50a9002cd21fa3551a80d1c6ec5882c095cd7300e006d833ce0e708845800232c44941620c10647db05b95205b877a2d79f54667201,
0x426a144481241121c7883c51e2cb889c32e62714be29c64a1250d28c26b5590a595a11236a334b154099933e10fd83ad385659a20894a6d69dab5844c684222986110e18569d2b44ce0d355618a0e18268c69e2b645410d760e422db3a67869b2b1c86aa5a8fd068525119800147e04e0ab6535466e37c24854e1c3633e277,
0x627827c33017f871e4441f51f6c01000516e16b04f3204858009c04c00014109f04fc9f0901c3ee233073870c3f06ec34719b16b8ae655f85b042819a0b519d80219232011a595e84ccaaf698470cca040f2f30e81a2800f8ff426e16a4db8be1d0215804d85a42c216201a1580ab48f247a38a9c08e067088aa47ed3371a4,
0x449ca9f144ab1a1ad0d88c6c54c4a8aa38eb474e3ab0ba8ab89815551f43871c84e4000092544f0f226672249dcc7c2008903426ce8073f381800227800827913d04f72058bd45ba3083ac1c60e21a7e00f524137893c47639f013005c01638ac55d2127883c51e2e1b0721390454cb889c32e62714be29c6443c2c800124a,
0x486aa5a8c6c75a3a70ba8ab9c84e411d58fd000249513c3c8999c8927731f0c81c1c000805f16223fa5661a98ce493d20401742c240a2bd15e45f092eea6000480a16470138147ed33b1a44a10874cf8d9d33c34d958e43552d10fd83ad38565c7e80051f81382ad94d519b8df092153870d8cf89dd576d335de2661a64ab7,
0x61751578459c8000124a89e1e44cce4493b9c8223fc49300780a470d0b078001280930d979f936a40c0028cc47e14d519b8cfc6f84eeabb699aef0e2a7023869c3a1991fb4cc469026a1443c41e28f170d886b454cb889c32e62714be29c6443892153824e54f895154626055509c156cd3255b8a2558cd9d33c34d958f1f4,
0x43e8a98903c7e8e2a707384469213899f8a99e20f1478b2e2270c41aa496fb448da8cd2c5502664d1044a536b4ed5ac21d33e10fd83ad385658898d0844530c221c30ad3a56899c1a6aac3141c30449ca9f34634f15b22a086b89c156c200334b4d157e27e6ce99e1a6cac721aa96a31b0bf1242a723e8c1c390c75a3a71d5,
0x490804d00fc2c241720a9049c04e050ba85580022787913ce09f0ee476690600008f246d00d00480000063b89d9801027990591e4034000858ba9a168701381000227877113e0020f0120a77fbcfc0002823ce09f04fc766004c8256650e986400061ea386182003e11b0e0870c1f07110c286fc37a18a22a119087d4d81fe,
0x49eab303aa81762e10819079c221160008cb1d9cf807c43ec1e004fe7db1690b724210c33f194900024e928f0b9461295d3839c200011963b39f00f007db1690b70aa720f85801280924da906c83215670285d00022787913ce09f0ee520e8582c7d95920a3809c0a15600089e1dc44f87723b3802241af2c856936e1ca000,
0x45d295d4ae4204e100008cb1958bfc3861c417f06703e01f11f104f027a13f93b89e076b16e0b48b4405d16c485613405402981480002de16e0b4946f214291bd1c0f708b0004658ece7c03e21f60fb42d3909a571034c8c9081c1ce4000089e1d9cf807c43ec1e004fe2dc3edc8490067615979d7a1160008cb00245bb211,
0x619f08b0004658f807813ed0b485b921886181f00002de1690b714a12176a44218ea721500093b242901a909c3be19f21290891dce8a74400cc2c009404979f9368e047073841c8618b08b390000227879c19a09f0cac65a2ff0e1871038a2fe18006703e01f10f90ece7c03e21f6001321641425be134f6002c238c9ded48,
0x4bf12131da84d42b443f60ec3021170b290548587585f14e30e30b989c51c4003c70c78b38a971110e9c349824bd25d09d904483933f0d68a99e28f10903481240631b1a43909c813349988eb455e1991fb8e9c75617400092544f0f226673b39f6a43308c7a000346143071830c14a3f21700093b24290ef3839c20e130c5,
0x400049e23c80b80340000031dc401077e13cc86c00047923b006802d16e85845ea2db0973809c0983917c905406a3090b23909c8000113c3b88cd04f86671c30e40bf833619c0fbcc0c7c03e21f600107db2a99dfe434d9d32219f9a5cd385532b2552e28c809351080519e2ec456072a07a28114700c87615979d7a430423,
0x5186aa354e000089044a3e5871e43ed2a69f097c48b012461aaa953921d201176072ae6c27e0bc85dc135443a2d00000601f81e44cce38f2241824fc844a02e8b54a9454f90f3674c8867e69734e154cac954b8a31a8919d21fb0740003f03c8999c71e4483f21129b8c1c690e80008d6ea80099c0400113c3b380204f721c,
0x612f21b8aac2c24384ec90a45f230921990542ca42d0c68600eb07183880078e18e2a7013811c1ce1108b4cc266a348144480a4092069093c41e28f170d886b17113865cc4e297c538c88721fb07631b1d68aba4b925e93084ec82241d1fb85d43323a71d58a99c84e4099f000492a2787913339d9e440d2a69f094c48b012,
0x4e2b08b60e46902887883c51e2cb989c52f8a71886aa5a22529b487ec1d222986110e1858c6c75a2af09d904483a3f70ba866474e3ab1533909c8133f16784a488000124a89e1e44cce1c62254885b3a65033f34c1a70aae564aa5c518d448cec87c81e5e61d0942966c2f71753d0243c74f84d45f460851e45a45c22f521a,
0x54b444530c221c30b18d8eb455e13b20890747ee1750cc8e9c7562a6721390267e44000092544f0f226670e3488db890991d00eac71600013e1dcdac8d783b335d4c0f22285fc4e8354d3869db4e9a6c63333f1a28d0c6786ce994081ed2b2f32a6c7402476e2431613227d6980eac716abd557003d52e38c6a2c30230119d,
0x4ec40e41a20ce467033700415d4ad08ba58ec7ad63d0c158dc2fe12308f10487d43b21c510008ac442670331193cc866693423581b3a5e633c34d5a68d33698099da5cd3a69b2b0957caba5572ab554cacf562aa5c52e28a6a3c884e2b08b3869c38e1ec1c8d204d4288c1d3c41e28f170d886b17113865cc4e297c538c435,
0x6417167904c24e12922090410d4be25cc3c59e28f10a5a4e3271510e1448c6c690e2b1533809c08e067218459c823ad15790747ee1750cc8e9c75400124a89e1e44ccf22687943fe16d08b0004658f947c43e01f48fac7d83f90b70ef47d5912c81457a2bc00044f001027b63448923c03ac1c60e2001f2221ae0cecb2200e,
0x4f1478b2e2270cb989c52f8a718bb0d4e09a97984ceaad0a217e04f0ab954bab18514a5a6a3a21c2b51604a335fa44d157000492a2787913b3489c01e3a1911179881e6506982abc4cb22585a800092f22473f0a544de26a12f891c49ad9d69519e243ed3e69b0a2848a8c35682b1d58cab65592aa953ea9c9119d00e7f0b0,
0x470d2272fc17984f026755caab4bb0a976a72b185145f12e61710f1678a3c49e214b49c64e2a70d10e15a0a204d62c0d474a335fa44d20e8fdc3323a70ba38ac54e2ae7028ea800249513c3c8c8a00004db24bc26244804d1da8e547423ac1c60e2216000f905c88a41309338ac54ce0270290747ee1750cc8e9c754f10789,
0x488a61844386140005501f81d9cfc844a3339f3071e4446e3071a45b1608aaa51a2ae00092544f0010279225c8b21b30340000a08f2077313e00264562ae52711f400046c9149cfa16121c8591c04e0470300044f0ee076713e1df001122a8a60aa00004f8277314e45315890542ca1b309984c0ed472a3a11d60e3071000f,
0x455e70315711f605e73e91542a64507016bea675becd7e91642c24390b2381475400124a89e1d9cc127d53e21f00fb027c0041f6e45cdf25d7b4c9a581c30d3068556aa9e324356e38a27012736761af0c185f991054028369a09f9a60d2e56bab0557cabd5572a9952ed468cea665bec89c44ea2a086aa5a22529b487ec1d,
0x5a6cd2f12f89162fc8c3568ab1d56cab2555aaa953ea9c916902488a40221ac068bbc6182ec45d61aca5a481a2751388870c284d631e39b7360bc9e8074f84d01b45ee50928522d22e04ec8b7485072b17c86ec54ce0e7083869c38e4297e4bfc30218d0c78bdc22e2f50978c31c808ec0162538b1097c2cc01e13385ab09b,
0x64605100381d8565e75e90c48b894e2c484d8abc55c49123ec5ee05e73e858480e45521c85948ace02702381c22ce410a9914000249513c3b39824faa7733e21f00fb027c91796040040da8854425a94c8a12d0d392e696d4b625ad54f20469708a21af0c185f9910d08270135898049c248106b675a54a49326b57da7cd3a,
0x6153228000492a2787673049f54ee72352e6271510e0006b28e3e4685c44e1a21e31a38860b00024951f03b39824cce7c191980386aa7702c5156d4aa76f3b71db4ed89bd4dd221416118d9188eb0e1e00092547c0c12279277199cfb32322f8a71910e0006bc8e3e46200024391f08d602000e00500000063b81d9cee627d,
0x4f2444591bc2546b8ca92c88d084ee57055c8cd86ab17154b803959432e3b80a40b145612ac156cede76e3b69db14e49bd4de26e910a0e806382c231b2336bf351928c9434a145822af08b3879c84e41235000492a2787673049f5471d23654626ea31b2341c648be4672326bf48b0e7d0b090e42ca4572303809c08e42720,
0x5a74d3613809804a8d2c1272afd5acad1563aad9554aa35502a7d52eabd80809fa17f1956a3467884701a2fc484c76a70d3871c842b489c44ea2a11543ac918c3007192348628e20b889c3845a661332df621aa968894a6d222986110e18500046587e07903b3982471e33619c1110cce44a3ed48e159aa97149c049a88000,
0x510e1854a1a521a8c00089e0fc0f207673b90e3c66c3383ec1f10f806673ed9f31b8c4490e3c8ea12aca98459c8000113c3ea9dc8fb07c43e01f6cf9b23953420cd06483490c0d6a33235c2c7000a3311f8535467e33627780faaecce0200699b4f1a6a6693319a20d08ad95618835b3a2a0141a924cf10d75d7c305a68d3b,
0x63f0a6a8cdc67e37c27755db4cccc501f1004408ce066987a34f1a6ad343441a10cf912356cab0d57e20d6ce8a8050627e52499e21af0c185fb4eda74d3869b0a244e026012a34b049c24856b2b45596ac75632ad9554aa35502a7d53870d3871c8513889d45422aa18b08b3902661332df621aa968894a6d21fb07488a618,
0x62786093ea9dc95ecb04089a26cfb07c43e0112e478d2e55399104b2d9d6954725a7c24591d230d53922d20117616f523991c1c562af1d591425f52fc97f4c004d61b10d6390c54c7592311c417113868878600e324692368459c8246f0aa91a800249513c3b39824faa66722548ee32ee1b1a115b44b4aa76971910005198,
0x44fcd3055eaab952ed468c0354113889d45410d54b444a53690fd83a44530c221c30a0002a80fc0ece7d4333912871edce3f2111038d23e91db5fa4783881c60eb0b89234918a9693868870ad04d646d23500044f0ecf24a3049f5647a3b591c97e16f42782ec2ae5a9ca975630a29a8e7158a9c55d2fa97e4bfa60000124a,
0x45dd09a27e20a4002f46815036c9d858190a46d469d17c759ac7c6b51991a595e8b1c002548c6623f0a6a8cdc06a3da7013811c1ce1070d3871c84e410b985580022787903b39808fa865632e1f006685aa1c60cd86707d83e21dc8fb63e6224a07904882c41820c905e8351f09690f9b23f8c88699ab71c5124367617e650,
0x5186ad6568ab2d58eac655b2ac9554aa35502a7d53923e91c48de1547158abc8a12fa97e4bfa6013309994cda671bed1d5862c8cc26a89c44ea2a12090d886b1c862a643552d11294da43f60e8eb246240f2f3051074323d222986110e1858600e3246908b390000249513c3b39824cce44a1c79dca4810b08c3a065a962f0,
0x616121c85948aa4567029184902153228380800249513c3b39824cce44a1c791124825d82012dea47523f8cfc07c4ee2003382aeccd2d3c69ab4cda68ad9561998957e2a0141c4084fd0d7860c2fc4cc28913809ac4c02541270921a54265557b4c21e82263281a20d0867c8918835b3aa4933c34f9a76d3a69c34d9a58245,
0x62fa6503420c11b3a51e33c45c1a7cd3a69b09162dc8c3568ab1d56cab25552a8d53ea9c8be48fa4707083869c3a3aa97e4cea2761b10d68a990d54b440f2f3051074323d222986110e18586343022f50978c311d802d01a8bdc8cc7192341d648c611689c3909c8094e2c425f0b300784ce16ac26c55e70315711f605e73e,
0x631b1608ab9c3ce42720000492a2787673ea199c71d2432fc108c76b19c8bac90618f0b0915487216522b918490075844a918a9b510e15a3809c0a3ab0a9914000249513c3b39824cce44a1c7c90816b02a2af960400502764515604cc27013589804a824e124357da548221328cd069c32e4b9a5b12d6aaf9024269a60228,
0x4f109c34439c562a71570004928ece6081c7c91952eaad563099c5145e652d221c2891606a3a519afd2441d0c8f62ae00092544f0ece609922aa5d55aac61338a29a8e5e6921296910e1449218e8647a00092544f0ece609333c9104cc57d5568d2d52e00e5650cb8ee02902ac156cede76e3b69db14e49ba4428354160d46,
0x6129247000492a27838e92442c24390b253a436646109584c48e46b85911a109dcae0ab919b0d562e2a970072b2865c7701481628ac25582adb058ede76e3b69db14e49bd4de26e910a0e806382c231b2436bf351928c9434a1458248d2458ab9c04e0508b3879c84e410a9914000249513c3b3c91c70c00f2e21e2cf14789,
0x400048e23e00a00390fe85800049e1021276016213321486ec7b612b09886039fa18c35c1a10cd86603551a5803a00a5912be89dc4cc57055caab62e2a975651dc052058a2b09560ab676f3b71db4ed8a724dea6f1374885074035418e0b08c6b5f9a8c9464a1c5822ae7013839c2211670f3909c82152e94849c8a0e05167,
0x64723951c6120801e2b40000eae13647c7f51d0ce8474100e1c562a71573809c0e152e94849c91e4507023c41e24f1478b918c8d249000092544f0faa7c03edb5b4fb027d9252a603f81bf10f8884cd264333e3674cfcd385648dbc5205a96972a99a68abe0000fc0f0c3e8224999dbca1c505c8f887c83e02d7aae908b249,
0x4e4000092544f08947d546da38d1de3e42d79f006607db3f505ae49d2227f50e5075600089e1d99af0d646bab5b4c0f24d035c850a204ec0000b78faa7c016e018e498d3f1d00be891e00023e8ae455ed4a0368bdca1250a380a5c12e600089e1dc00104441c50e40c0033632d1980faa3e42d78cc05b83ea6ba89f00bb24b,
0x611724c38442dc0000068cb09f801038a30035e1ac865a3ea8f90b4c7c01980b70fb67ea3e51fc8fec7d23eb09f0c1324f92580064950f91d6003e49a5d82f307f080440f3349910ca07158ab9c1e152e94849c8a0e0516784a04d4288887481a424f107893c51e2e1b07218a9c8c64692486bea675afd24c73f491e116708,
0x40dad7c2848ad800248989c000228aefc872461a1330bc1d58e2c01f24f38ac54e2ae701383c2a5d290939141c092067883c49e28f1723191a4922498e7e923c22ce110b7390000249513c32d1f551c68e61f21698f803303ed9fa8f947e63f91fd8fa47d613e4940000d6286581b4613052284947a1e50f387fc3e47183ac,
0x4f1723191a35f486aa5a22529b487ec1d222986110e1856972a991751eb85f89f957a27755c899955b1714a1c59e12924786b43622a67215d7b4b153c24e8608a0d58299969a2af97bcdf68eab4c155cbbc6992ad44e10d71502b5d13a89c924422ce409986bf2519a66aba54bb5192e000092544f08927d50e316bda0d251,
0x5574a976a3000249513c2248718f832529128e3075848e007800075647c7f500a00392501a80d1c6f05831bb15d4b690c92d842446d229c14b168d5a8acf6ac34eda74d363451a18cf0d9d9270cec6e05682d4423e49235c2c883fc1c800873f02bc15c0ad1982f0ce2b1573809c34e1d0a974a424e4507024541e20f1278a,
0x400124a89e1124faa1c6303c94dc3e1a8324356e38ad9d3221008bb0394007c7607107158a9c55c26a8a83c41e24f1478b2e2270c86aa5a22529b487ec1d222986110e1856972a9a17e27e55eaebda58a9e1274304506ac14ccb4d157cbde6fb4755a60aae5de34c956a27086b8a815ae89d44e49221167204cc35f928cd33,
0x47291b48dc920856920515b12261600005b93bf21c8fea84cc2f075638b3809c1e152e94849c8a0e04135443a2a0f107893c51e2e4632346972a9a17e27e55eaebda58a9e1274304506ac14ccb4d157cbde6fb4755a60aae5de34c956a27086b8a815ae89d44e4921330d7e4a334cd574a976a34931cfd247845c948e10720,
0x5d0400127402880a309a414441d04400805782b815a7013839c38e4324c73f1c2218d08b39000022787660040cd071460019b0ce0cb47d51f21f00fb07c42d72a464ac00e1968cb06560002d81d98b545ae2d21689a0f255197c9464a400092544f08927d50e316be4a8e1f0f41920cbcd5b6cec6d4c8800120143d8bb0ca9,
0x61af0bf1500a0c4fc27769809995aeac155eaae555caad8b8aa5ce2b1578459c3dd290939141c0a2cf094923a27113a9033c41e24f1478b86c4358e427208a9c8c64692484a1b519afadf66bf251a3aa00092544f08927d50e349600107683b29d8ce1c0008f80cd066c338196168e4ae00077e358864c2fa4102578a9650a,
0x44fcd9d33c34d958e43585f892153908b00046587e079019a16a87d065e1c40e2871839244d97f8c0060219c35808926676f8b79438eb762d7168865b25a2df1d8822d0d092bb2264aa5581951c3c0011f02a81d986685aa19b0ce10348402d7341e4b3255195495cab20ac92b49507183ac007c94e4a4bde6992ad44e11eb,
0x6490721390000249513c2249f54b5c0bc1980cca4b800805782b815a00019d0cd066c3381962a464b638888e43161343521a8800a03e557414441d0448318331f9e3368e647202b0e1070d390a52133020d524b7da246d466962a8133268869dab59a78ad9150435c4e0ab611319c1a6aac3141c30449ca9f10019a5a68abf,
0x554099934434ed5acd3c56c8a821ae67069aab0c5070c110019a5a68abf13f42fc00470d8fc093953e70e8cc4968653259144ab18490a9c923c22cd08d9d33c34d958e435222986030ad3a56890fd83a44a536b5f928c5c44e1a21cf1678a3c4a96921c904481a4091548a844ec8a23aa27055b098155525886b43622a689c,
0x40031b587f0e54bb040232234b954e25a824b32213648e3a180a2160032160928c94835a2c709dd576d335de407e4990c51c40e3075800f15f0eae04249c84c80021c90bb1b20d14b345738cca0c81e80cd886406ce2b1573809c0ce0e708854c251d2909338104d4f1123191a26604a8aa36992adc41aa496fb448da8cd2c,
0x55862838608800cd2d3455f89fa17e002386c7e049ca9f38746624b432992c8a2558c24854e491e1166846ce99e1a6cac721a9114c3018569d2b4487ec1d22529b5afc9462e2270d10e78b3c51e254b490e482240d2048aa45422764511d51382ad84c0aaa86b43622a689c9241c84e4000092544f08921c72d702f066725d,
0x42263342d50fa0cbc3926bc35908926673ea871c2d63e41f12dd96f45ae05e02dc6645ad16e1df0f3c27c3e0497977901f699c31557638813b803cb1c38b1ad42f202d0e41be0d163325b52b99da42260cf38ac55e1530933c448d1330254551b4c956e20d524b7da246d466962a8133268869dab59a78ad9150435cce0d35,
0x64be00187b46d59523952ec1008c88d2e553896a09248215a481456d0b0244c39a02c35a2c709dd576d331c60eb1778d1480f87fa4990c53839c20e430a94a1a661a64ab769e2b645410d71382ad8ce0d355618a0e18224e54f8800cd2d3455f89fa17e24854e422ce4000077e1c05d2909338100022786621f81e40eccaf6,
0x55650bf860c35c41aa496fb448da8cd2c5502664d10d3b56b47e24b432992c8a2558c24854e491e1166846ce99e1a6cac721a9114c3018569d2b4487ec1d22529b5afc9462e2270d10e78b3c51e254b490e482240d2048aa45422764511d51382ad849ca9f92c435a1b115344e4920e1c721390000249513c2249f54b5c0bc,
0x4512ac63423674cf0d3656390d54b51d5222b5f928c6184438616490d3a568c96000124a89e1124faa5ae93034b954e64412d100a0925d8911493401e38892f179881e6506983fa955e37c1a98d384cc5b52c41605067027089037c1b519992e44324bb1978cc0008e2b157386c55026a1443c448c6468254551898155426b,
0x64c4aa712d34b8ada64470d900a1f45d86e23faa13324d1d00eac71708b390000227876657b044cb54d786b21124cce1c70b59688b485a62d402dc5b87db3e51f61aea05d303c984ab725f92dc9686532598459c3a45124744e22751508aa481240d20890e3c49e28f170d886b1c84e411532e2270c894a6d21fb074490a9c,
0x5a78ad9150435c4e0ab6106a925bec67069aab0c5070c11272a7e116d9d33c34d958e43552d22aa3aa96f1242a724b096e86b4360e427208a9a2751392484b9c981d29093923c8a0e049986bf251800124a89e1124faa32c3e00cc64c6d2e55399104b44022b6976068439509aa21c00038f224999c38e16b2d782dcc127cc,
0x46e035519d903cb6a5a62c4159a386112080837c17c7158ab9c1e2cf09409a8510f107893c51e2e4632341482b292e097100129a84a8aa31302aa8e1b1f83874931cfc7080d0c6684eeabb699aef1a64ab780fc315150200334b4d157e27e85fc48da8cd2c55010fd83a99934411294dad3b56b1a1088a6184438615a74ad1,
0x449ca9f92c435a1b115344e4920e1c721390000249513c2249f546587c0932c086161099925426072d0dd860431a4c438c1d6422ce40e94849c91e450702918c8d1b3a67869b2b1e4b043552d4921afc9468eac98000124a89e1124faa0b73e01f6cc13264810c2c213324a84c0e5a1bb2628600e3001f261000c3e4bcc37d,
0x51508aa481a438f107893c51e2e4632344cc34c956e20d524b7da246d466962a8087ec1d4cc9a1088a6184438615a74ad134411294dad3b56b34f15b22a086b99c1a6aac3141c30440066969a2afc4fcd9d33c34d958e43552d35f928d1d585f892153889d845a5b92e634c00129a92df26012a2a8c4c0aaa386c7e04e0ab6,
0x508884c5b505ac7cc5af1962a401780b73e09820f023323e69f6e4cf0f91b80d54b4c588080837c0002de4192110b5e0b716e017c66326600403501a457b8de120856920516a13300010d18584339d130e48c33faa1330bc1d58e2c01f264931c6684eeabb699aef203e1fe8629c562ae7018aa42a5d29093923c8a0e04135,
0x55a268c69e2b645410d71382ad840066969a2afc4fcd9d33c34d958e43552d35f928d1d585f892153925844ea27249108b39025bd2e3260000492a2784493ea8cb24d121484544719c7266000c38a1c317c3839c221829704b8c36e1160008cb0cd0b543881c50e3072489b2ff1800c04338226199dbe2de53ea871d03c832,
0x475638b0078e224ca002535496e3f07158ab9c04e1a70e8aa42a5d29093923c8a0e0413545422a92049034822438f107893c51e2e1b10d6390c54e4632342e2270d290d576bea66133644f4e391294da24e54f895154626055534c956e2905650a595a020d524b7da246d466962a8087ec1d4cc8898d0844530c221c30ad3a,
0x44e0d2c12709215acad1563aad9540a9f54e496211670d3909c8245089c44ea2a1154d464cc2665bed1d521aa968894a6d21fb07488ad7e4a3186110e185924000249513c2249f564d2abb13bb4ccb1d1d01ae499c68456d884896954ed2e3221008bb03942410ad240a2d42660001e010d18584339d130e48c33faa1330bc,
0x61830e1862c22ce100008cb0cd0b543881c50e3072489b2ff1800c04338226199dbe2de52d782dc38e81e42221316d416b1f31820658a903ed95205b83323f08cc24d45951b1000a03e5573f3c66c1d80ac93425ba4c020033819a5a78d3569a1a20d0912356cab0d57e20d6ce8a8050627e52499e21af0c185fb4eda74d36,
0x632c7d42d782dd0488324221dc85b87cd0310cc64d90ed1aa8cec0025882b349981be0be935438618a707384422c00119619a16a871038a1c60e491365fe300180867044c333b7c5bca7d42d782dc38e81e41220c908884c5b505ac7cc6081962a40ee47db2a40b706647cd3f0c9ac00308a87ac8519c711c383a5c12e28b9,
0x30ed1aa8cec0025882b349981be0be3839c22116000]

def c_S10 : List Nat := c_S10_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg10 : ∀ a, EntriesSat a c_B10 → EntriesSat a c_B11 :=
  autoCheckSeg_sound c_B10 13 c_S10 c_B11 (by decide +kernel)

def c_S11_0 : List Nat := [
0x5546aa054faa7152eaad13315e91727158ab9c04e0e7088459c34e1d09474a424e48f22838104d428889c44ea2a12049034822438f107893c51e2e1b10d63909c822a723191a250d290d466bea661332df68ea90d54b444a53690fd83a4456bf2518c308870c2c9212dc96f4b825c52e634b934800249513c22496bc16f26d,
0x59190db9358d08adb10912d2a9da5d17c32242b0000f008cd100a1610ce74489dcbb0dc48c33faa1330bc92daaee49a3a01d58e2e336d33007aa60cc43a10fe4408bcc6690eb876481e22669a193cca0684891aafdb3a27e5bf2924cf10bf69834e852c29069b09c04c0d2d12a34b049c248557ab455a0aca563aad9554aa4,
0x4b543e832f0cd8670449333b785be2de56f696bc16c852937c69c00501f822c31611670d3871c84e409984b700022783f03c800206683e832f1124cce5af05b206920e16b1f20f896ecb7a4778fb96d27c093747b89f88d5036c321ac4f2385bc3dc6ec3701a38cd86765ae5e895ccabf1fd085040019a0b500449b09d9214,
0x646323492435f928d2696972a99a60aae000492a2784490e285ae4e0a6a3f38008ab033093719c0474d3569a1a30d10684891ab0d57e20d6ce8a0c4fca4933c430617ed3c69db4e9a6c26012a34b049c24856cab595a2ac75552a8d540a9f54e2a5d5ae2a08459c34e1c7213903519332df64b725bc00113c1f81e40010334,
0x4e1d1eb85f8a0d58227e55e89dd572266556aa5e2e2ab6138435e4df26d222986110e18521fb074894a6d21aa969afc8aa4543a52126702914475513b08b4a1a51a2cf094923b51a1ad0d88a9a272490721390000249513c22496bcc0f271007c9347425e62ec103c8046503221c562a715792384d42888873c41e24f1478b,
0x49d84cc89c48500010d18a2c2c219ce898724619fd509985e0eac7167013839c221521354819e20f1278a3c5c8c6468d7d4b839f815c3692d1b561a6c67885b8d1caeb09114b2b3da746866cec9c06b85910720cecad108f924aebda58a9e1274305332d3455f2ef1a66aba4cc2f79a60aae6fb34c956a0ff92d956465f252,
0x5572aae556c94a2e2a9755b09c21af26f9369c562ae707384422ce1ce94849c8a0e0516784a491c26a14444e22751508aa3c41e24f1478b86c4358e427208a9c8c64689436a32661332df68ea90d54b444a53690fd83a4456bf2518c308870c2c9224d200092544f08925af93913f23691ee24123540da2b46a548145a8001,
0x5fd50990eb06bc3cd191828b23213e40f4aea570bcd0f387c8e847183ac007c9c46a03472c18dd8aeb0c92d8424453829656a2b3da76d3a32f18edab668a34336764e033b1b815a0b5108f9248d7175e59169603fc1c8a9e92d8938ab31eb124430617ebbc5ef34c8506d3413f34cc4eed301330cbdcfcab5560aaf957aaba,
0x5a6c2708f599f8d1468633c39fa1af0bf6cec94854028313f09dda6026612d49c1182ad7560aaf5572aae556aa94e0308b3869c38e1f0a984a3a521272479141c0913889d481a410f1478b86c4358e427208a9b5f5336df68ea90d54b444a53690fd83a4456bf2518c308870c2c9224e400092544f08921c5939c3ea368dc4,
0x400113c3310fc0f2076657f044c6685aa1f4197872433619c1124cce7d42d7071c2d63e41f12dd96f432c1991f824e8818872b592132000873405a17634e1a28d6a2d400e2c8a0a220e7620720020b0610a1ba0dccaeab1e847c324b5e5b08488d9c1f2bde6de0a405382962d19689a64ac956a2b3dab0ab545d34e1a76d3a,
0x613200080b42ec68a5730668d6a03658e8e189dc81eabb2f334ce3f83a15de0685a2901f0ff1c06152e948499c0a2cf0944a1a519330d3255bb4f15b22a086b99c1a6aac3141c30440066969a2afc4fd0bf0011c363f024e54f803a21919712a2a8c653259144ab1a1171982adc96ce1c24854e09c156c2605551c3ce42720,
0x55a2ac75632ad9554aa35502a7d538a97939c9ca4d244521f912886adf64cca661afcd464a425192867158abc22ce1a70e8aa4755d29093923c8a0e0414444e22751508aa480a40920690448729694dac1d3c41e24f1478b86c4358e427208a9c8c64686180c29711386887924000249513c224c9d6160028019408491c4a3,
0x5564e7e84589bd56c25f5551c20e4000089e1e40eccaf6089b5e1ac86673e0071c88e7ca0b5981e4ed02788e0999a90aaf8561cfda610b0744993dfd509985e075d2503ab1c5b45001e388862c9d232f19892e8008ab725b8fc496844c688342448c41ad9d194a924cf1259860b4eda74d3614489c04c02546960938490ad6,
0x4b5327932234b8804aa72ec096472a135443800071e6670e3911c2d66093e649e000310127e1c1ce100008cb1f005b805e16a32e0f9b277000c4049f8259553b4b8c884022ec0bc072848215a48145a84cc00043461610158673a262971867f542661783ab1c59c04e0ee948499c0a1e62955680a395950c0126aa7e1fa26a,
0x61ad23191a00024f670174a424e4507024cd90d54b443f60e9114c308870c2c92126309d4cfc54ce43275862b9fa48f08b390000249513c3339f0038f27c858004808404123693100002823c81d984fc00593dbd18fca0008cb1f60a9c7cd16cc9e94d47e700115d4aaa9694b40d1065800005d0ce866833619c206d04882c,
0x471e448333871038d27d82713f24ee2f02410ad1a9727a93cc9e001f27658f424611f0bf115888440068433e257e1fa6696cec3cc52a28e13789a84be24d69a19e243ed2a80e34f9a74d3869b0a2848a8c3568ab41596aca563ab1956cab25552a7d5387158ab9c20e1a70e8eac59e12813544e22752087883c49e28f170d8,
0x471038c1d6003e49a5f82f317604f02676a74554e2b1538ab84d428815a3c41e24f1478b918c8d0b889c344380024f670174a424e450702556aae64fb27e93ac9222cf094923c75400124a89e199c89727f69534f8514247122c9f1186ac654e459e12924752d49224ea00092544f0cce1c793f4601a8ed4554b80007e0444,
0x426b24874a424e48f2283811c04e2b1538ab800249513c940b6763931ca2410ad240a2b6244c2c1d1314b7f542661783ab1c5803c7190c013ac67630127f55cc9f64fc7158a9c55e1167208eac59e1287883c49e28f1723191a49224ea00093d9c05d29093923c8a0e0400092544f0ccf280026936e1610989250ed4742395,
0x49f91708f6c93076a3a12fc17984f02671caaae555a5d854bb539a8e7253931c1ce1072d00044f55ecafe582044caa06093ec1f10f801c6225ca0809a4db85842624943b51d08e5471038c1d6003e49a5f82f309e04ceab9556976152ed4e5630a2a2aad476bf4a0000127b2e248d246278b3c51e24f10a5a4e1a21c2b4144,
0x48045d89168e54e6a47037f43025043882e2270c7192341d648c51348870ad051026a00089e8e3cc121c63338fc0f9928467bc26a2d4d488be8c10a3d17080d47b4e4a7264659bfd2a27003839c2218d17a2701bf8e1a72100044f4aa03341c317f232c7d83e21f0067065641782f07c08243ed9f36506f4017b8bb8a150dc,
0x557aaba55caab955b17154bb51a508df68ce90fd3329986bf4a09aa072739a931c26a1440ad227113a8a8480b074f110c0862a26a1ac7218a9ca147105c44e1a21c7192341d648c4e5b2462381bfa5032868ab800249438f0e34a1da8d1d47fa0000c0838f1f8ca1a43121339291c09506fe00044f632c7d83e21f00fb5285,
0x4759231396aa7153eaa35552ad958cd3255ba66133620d524b7da2468c36962a8087ec1d4cc8898d08d9d33c10d54b4d365639114c308870c2b4e95a200089e8e3cc006023048ce07e01c732d199c893288847ca0e35abbc5ef2ebda64d2c55aaa7917427012747ae1af0c185f8a80506d3413f34cc4eed301332b5d582abe,
0x4a1426617bb3de23109a47445f5a9630417714789f91708f6c9880049708cc40b23f11bd8cdc67e37c27755db4cd778a980ff0800cd2d3455f89fa17e28913809804a824e1241c94e4c7273941cc08fe4bf2682338dfe954380051113889d454240d208707384431a2f44e037f431513470d3871c8650a3882e2270c719234,
0x552ed46724ca2a2af2890004928aa03359458a41cc4a727fcab2a2af28194480024941c794543cc52a28e135097e43ed2a94435f9afad3e1450915186ad05652b19564aaa54e4a1e50d0d63908e207183ac396971248d2349189e2cf14a5a4e1a26910f1538ab9c98e6a47037f4a0400124a1c7ca2481e6502f334c0742aaf,
0x4e72e499454a262ae0009254a365168938c680023e038e925199e518f401770c7e1b84fc2a245c217af471ae0d2c6843552c895f401c12c4038cfcb9cee33961628ae10eb850290937a885074035418ec1686a434e1a50928719dbcedc76d3b61c522a67253931ca0e5447037f1c3ce731714a1a518e6b2811332ab44eeab9,
0x2ff99494a4652b2960004a5dc932919494a500001c694b23ea52600019aca54e73290000112652870b94800006752934c5ca3c000605949245e51c0001c7ca44e4528d00047c25207129468000c1928f388ca340003969474a31afc946]

def c_S11 : List Nat := c_S11_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg11 : ∀ a, EntriesSat a c_B11 → False :=
  autoCheckLast_sound c_B11 13 c_S11 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg11 a (seg10 a (seg9 a (seg8 a (seg7 a (seg6 a (seg5 a (seg4 a (seg3 a (seg2 a (seg1 a (seg0 a ha)))))))))))

end Packed

namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [3, 4]⟩,
  ⟨.and, [1, 6]⟩,
  ⟨.and, [3, 4]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.and, [2, 9]⟩,
  ⟨.and, [1, 5]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.or, [0, 12]⟩], 13⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882640270158506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [witness, FanInTwo]
  · decide
  · decide +kernel

end Witness


section Endgame
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem cofactorRow : ∀ r : Fin 32, rowFun 5 Core.g r.val = Augment.g r.val := by decide +kernel

theorem endLower : ∀ t, HasCircuitSize 6 Core.f t → 8 ≤ t := by
  rintro t ⟨C,hc,hs,he⟩
  by_contra! hh
  have hs7 : C.size ≤ 7 := by omega
  have h := valid_ofCirc 6 7 (rowFun 6 Core.f) (· < 64) C hc hs7 (fun r _ => he _)
  obtain ⟨N,hN,hpad⟩ := Core.existsPad h
  obtain ⟨M,hM,hn,hpadM⟩ := Core.exists_nf_with_pad N hN hpad
  obtain ⟨W,hW,hnW,hlW⟩ := exists_nf2 ⟨_,Core.valid_trim hM hn hpadM⟩
  obtain ⟨d,hd,hop,hu⟩ := Core.force_reader (b := false) hW hnW H4.unsat
  have hU : Augment.UniqueOR W := by
    constructor
    · intro j hj hr
      change Core.readsPin false W j at hr
      rw [(hu j hj).mp hr]
      exact hop
    · intro j hj i hi hjr hir
      change Core.readsPin false W j at hjr
      change Core.readsPin false W i at hir
      exact ((hu j hj).mp hjr).trans ((hu i hi).mp hir).symm
  have hFull : Augment.Full W :=
    ⟨hW.op_lt,hW.not_eq,hW.s1_le,hW.s2_le,hW.so_le,hW.w_eq,
      fun r hr => (hW.out_eq r hr).trans (cofactorRow ⟨r,hr⟩)⟩
  exact Packed.unsat (Augment.aug_sat hFull hnW hlW hU Packed.rows (by decide))
end Endgame

end PEqualNP.Outside.V_meta_70886__k8

theorem PEqualNP.Outside.V_meta_70886__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x : Fin 6 → Bool => (18369882640270158506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x : Fin 6 → Bool => (18369882640270158506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70886__k8.Witness.upper, PEqualNP.Outside.V_meta_70886__k8.endLower⟩
