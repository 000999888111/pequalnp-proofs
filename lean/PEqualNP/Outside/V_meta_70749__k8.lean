import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70749__k8.Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f (x : Fin 5 → Bool) : Bool := (2047999 : ℕ).testBit (tableIndex x)

def pin (_b : Bool) : ℕ := 0
def prow (b : Bool) (r : ℕ) : ℕ := 2*r + (if b then 1 else 0)
def pf (b : Bool) (x : Fin 4 → Bool) : Bool :=
  (if b then (895 : ℕ) else 1919).testBit (tableIndex x)
def ps (b : Bool) (j k : ℕ) : ℕ := if k = pin b then 4 + j else if k < pin b then k else k-1

def pinMod (b : Bool) (M : Model) : Model where
  op := M.op
  s1 j := ps b j (M.s1 j)
  s2 j := ps b j (M.s2 j)
  so := ps b 7 M.so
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

lemma pin_no_reads_valid (b : Bool) {M : Model}
    (hm : Valid 5 7 (fun r => rowFun 5 f r) (fun r => ∃ t < 16, prow b t = r) M)
    (hrd : ∀ j < 7, M.s1 j ≠ pin b ∧ M.s2 j ≠ pin b) (hout : M.so ≠ pin b) :
    Valid 4 7 (rowFun 4 (pf b)) (· < 16) (pinMod b M) where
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
    rw [show (pinMod b M).so = ps b 7 M.so by rfl, pin_sv b hr, if_neg hout]
    have he : ∀ (c : Bool) (r : Fin 16), rowFun 5 f (prow c r.val) = rowFun 4 (pf c) r.val := by decide +kernel
    exact (hm.out_eq _ ⟨r,hr,rfl⟩).trans (he b ⟨r,hr⟩)


def PR (b : Bool) (r : ℕ) : Prop := ∃ t < 16, prow b t = r
abbrev PV (b : Bool) (M : Model) := Valid 5 7 (rowFun 5 f) (PR b) M

def readsPin (b : Bool) (M : Model) (j : ℕ) : Prop := M.s1 j = pin b ∨ M.s2 j = pin b

lemma pr_bit {b : Bool} {r : ℕ} (hr : PR b r) : r.testBit (pin b) = b := by
  obtain ⟨t, ht, rfl⟩ := hr
  exact pin_pbit b ⟨t,ht⟩

lemma pin_triv {b : Bool} {M : Model} (hv : PV b M) {j : ℕ} (hj : j < 7)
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
    ∃ M, PV b M ∧ NF 5 7 M ∧ M.pad 5 0 ∧ M.pad 5 1 ∧
      (∀ j < 7, ¬readsPin b M j) := by
  classical
  have hex : ∃ m, ∃ M, PV b M ∧ meas2 5 7 M = m := ⟨_, N, hN, rfl⟩
  obtain ⟨M, hM, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', PV b M' → meas2 5 7 M' < meas2 5 7 M → False := by
    intro M' hv hlt
    exact Nat.find_min hex (hm ▸ hlt) ⟨M', hv, rfl⟩
  have hn := nf_of_min2 hM hmin
  have hp1 : M.pad 5 1 := by
    by_contra hh
    have hpn : ∀ j, 1 ≤ j → j < 7 → ¬ M.pad 5 j := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj h6 hp
        rcases Nat.eq_zero_or_pos j with e|e
        · subst j; exact hh hp
        · exact ih e (by omega) (hn.pre j h6 hp)
    have hlt : muf 7 (ind 5 N) < muf 7 (ind 5 M) := by
      unfold muf
      apply Finset.sum_lt_sum
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        by_cases hz : j = 0
        · subst j; simp [ind, h0]
        · rw [show ind 5 M j = 1 by simp [ind, hpn j (by omega) hj']]
          by_cases h : N.pad 5 j <;> simp [ind, h]
      · exact ⟨1, by decide, by simp [ind, h1, hh]⟩
    have hle : lexB 5 7 ^ 7 * muf 7 (ind 5 N) + lexB 5 7 ^ 7 ≤ lexB 5 7 ^ 7 * muf 7 (ind 5 M) := by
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
  have hr : ∀ b : Bool, ∃ t : Fin 16, rowFun 5 f (prow b t.val) ≠ b := by decide +kernel
  obtain ⟨t, ht⟩ := hr b
  have hv := h.out_eq (prow b t.val) ⟨t.val,t.isLt,rfl⟩
  simp only [he,Model.sv,if_pos (pin_lt b),pin_pbit b t] at hv
  exact ht hv.symm

lemma two_pads_contra {b : Bool} {N : Model} (hN : PV b N) (h0 : N.pad 5 0) (h1 : N.pad 5 1)
    (hU : ∀ M, Valid 4 5 (rowFun 4 (pf b)) (· < 16) M → False) : False := by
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
  have hread (i j : ℕ) (hi : i < 2) (hj : j < 5) :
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
    simp only [Model.sv, if_neg (by omega : ¬4+i < 4), if_pos (by omega : 4+i < 4+7), Nat.add_sub_cancel_left] at hv
    rw [pad_w hV (by omega : i < 7) (padj i hi) r.isLt] at hv
    contradiction
  have ht : Valid 4 5 (rowFun 4 (pf b)) (· < 16) (trim2 W) := {
    op_lt j hj := hV.op_lt (j+2) (by omega)
    not_eq j hj ho := by simp only [trim2]; rw [hV.not_eq (j+2) (by omega) ho]
    s1_le j hj := trim2_bnd (hV.s1_le (j+2) (by omega))
    s2_le j hj := trim2_bnd (hV.s2_le (j+2) (by omega))
    so_le := trim2_bnd (j := 5) hV.so_le
    w_eq j hj r hr := by
      change W.w (j+2) r = gfun (W.op (j+2))
        ((trim2 W).sv 4 j (trim2Idx (W.s1 (j+2))) r) ((trim2 W).sv 4 j (trim2Idx (W.s2 (j+2))) r)
      rw [trim2_sv (hread 0 j (by decide) hj).1 (hread 1 j (by decide) hj).1,
        trim2_sv (hread 0 j (by decide) hj).2 (hread 1 j (by decide) hj).2]
      exact hV.w_eq (j+2) (by omega) r hr
    out_eq r hr := by
      change (trim2 W).sv 4 5 (trim2Idx W.so) r = rowFun 4 (pf b) r
      rw [trim2_sv (hout 0 (by decide)) (hout 1 (by decide))]
      exact hV.out_eq r hr }
  exact hU _ ht


lemma pin_reader_exists (b : Bool) {M : Model} (h : Valid 5 7 (rowFun 5 f) (· < 32) M) :
    ∃ d < 7, readsPin b M d := by
  by_contra hnone
  have hr : ∀ d < 7, ¬ readsPin b M d := fun d hd hd' => hnone ⟨d,hd,hd'⟩
  have hso : M.so ≠ pin b := f0so ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
    fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
    fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩
  let p : ℕ := 20
  let q : ℕ := 21
  have hbits : ∀ k : Fin 5, k.val ≠ pin b → p.testBit k.val = q.testBit k.val := by
    change ∀ k : Fin 5, k.val ≠ pin b → (20 : ℕ).testBit k.val =
      (21 : ℕ).testBit k.val
    cases b <;> decide +kernel
  have hdiff : rowFun 5 f p ≠ rowFun 5 f q := by cases b <;> decide +kernel
  have sv_eq (j k : ℕ) (hk : k ≠ pin b)
      (ih : ∀ i < j, M.w i p = M.w i q) : M.sv 5 j k p = M.sv 5 j k q := by
    unfold Model.sv
    split
    · exact hbits ⟨k,by assumption⟩ hk
    · split
      · exact ih (k-5) (by omega)
      · rfl
  have hp : p < 32 := by decide
  have hq : q < 32 := by decide
  have hw : ∀ j < 7, M.w j p = M.w j q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hne := not_or.mp (hr j hj)
      rw [h.w_eq j hj p hp, h.w_eq j hj q hq,
        sv_eq j _ hne.1 (fun i hi => ih i hi (by omega)), sv_eq j _ hne.2 (fun i hi => ih i hi (by omega))]
  exact hdiff ((h.out_eq p hp).symm.trans ((sv_eq 7 _ hso hw).trans (h.out_eq q hq)))

lemma pv_of {b : Bool} {M : Model} (h : Valid 5 7 (rowFun 5 f) (· < 32) M) : PV b M :=
  ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
    fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
    fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩


lemma move_pin {b : Bool} {M : Model} (h : PV b M) {j : ℕ} (hj : j < 7)
    (hr : readsPin b M j) : ∃ t, PV b (mv 5 7 M j t) := by
  obtain ⟨t, ht, he⟩ := pin_triv h hj hr
  exact ⟨t,valid_mv h hj ht (fun _ => he)⟩

lemma two_readers_bad {b : Bool} {M : Model} (h : PV b M) {i j : ℕ} (hij : i < j) (hj : j < 7)
    (hi : readsPin b M i) (hr : readsPin b M j)
    (hu : ∀ M, Valid 4 5 (rowFun 4 (pf b)) (· < 16) M → False) : False := by
  obtain ⟨t, ht⟩ := move_pin h (by omega) hi
  have hz : rd 5 i t j (pin b) = pin b := by
    have hp := pin_lt b
    simp [rd, phi, hp, show pin b ≠ 5+i by omega]
  have hr' : readsPin b (mv 5 7 M i t) j := by
    rcases hr with hr|hr
    · left; simp [mv, show j ≠ 0 by omega, show ¬j ≤ i by omega, hr,hz]
    · right; simp [mv, show j ≠ 0 by omega, show ¬j ≤ i by omega, hr,hz]
  obtain ⟨u, hu'⟩ := move_pin ht hj hr'
  exact two_pads_contra hu' pad_mv0
    ((pad_mv_shift ht (i := 0) (by omega) hj).mpr pad_mv0) hu

lemma pad_bad {b : Bool} {M : Model} (h : Valid 5 7 (rowFun 5 f) (· < 32) M) (hn : NF 5 7 M)
    (hu : ∀ M, Valid 4 5 (rowFun 4 (pf b)) (· < 16) M → False) : ∀ j < 7, ¬ M.pad 5 j := by
  have down : ∀ j < 7, M.pad 5 j → M.pad 5 0 := by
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

lemma consuming_const {b : Bool} {M : Model} (H : PV b M) {i j : ℕ} (hi : i < j) (hj : j < 7)
    {v : Bool} (hv : ∀ r, PR b r → M.w i r = v) (hr : M.s1 j = 5+i ∨ M.s2 j = 5+i)
    (hu : ∀ M, Valid 4 5 (rowFun 4 (pf b)) (· < 16) M → False) : False := by
  let t : ℕ := if v then 1 else 0
  have ht : TgtOk 5 i t := by cases v <;> simp [t,TgtOk]
  have heq : ∀ r, PR b r → M.w i r = tval 5 M i t r := by
    intro r h
    cases v <;> simpa [t,tval] using hv r h
  have hN := valid_mv H (by omega : i < 7) ht (fun _ => heq)
  have hx : (∀ r, PR b r → (mv 5 7 M i t).sv 5 j ((mv 5 7 M i t).s1 j) r = v) ∨
      (∀ r, PR b r → (mv 5 7 M i t).sv 5 j ((mv 5 7 M i t).s2 j) r = v) := by
    have key (k : ℕ) (hk : k = 5+i) (r : ℕ) (h : PR b r) :
        (mv 5 7 M i t).sv 5 j (rd 5 i t j k) r = v := by
      rw [sv_rd ht hi (fun _ => heq r h), hk]
      simpa [Model.sv, show ¬ 5+i < 5 by omega, show 5+i < 5+j by omega] using hv r h
    rcases hr with hr|hr
    · exact .inl fun r h => by simpa only [mv,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬j ≤ i)] using key _ hr r h
    · exact .inr fun r h => by simpa only [mv,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬j ≤ i)] using key _ hr r h
  have hex : ∃ u, TgtOk 5 j u ∧ ∀ r, PR b r → (mv 5 7 M i t).w j r = tval 5 (mv 5 7 M i t) j u r := by
    cases v
    · exact false_src hN hj hx
    · exact true_src hN hj hx
  obtain ⟨u, hu',hue⟩ := hex
  have hN' := valid_mv hN hj hu' (fun _ => hue)
  exact two_pads_contra hN' pad_mv0 ((pad_mv_shift hN (i := 0) (by omega) hj).mpr pad_mv0) hu

lemma pin_wrong_const {b : Bool} {M : Model} (h : PV b M) {d : ℕ} (hd : d < 7)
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

lemma force_reader {b : Bool} {M : Model} (h : Valid 5 7 (rowFun 5 f) (· < 32) M)
    (hn : NF 5 7 M) (hu : ∀ M, Valid 4 5 (rowFun 4 (pf b)) (· < 16) M → False) :
    ∃ d < 7, M.op d = (if b then 0 else 1) ∧
      ∀ j < 7, readsPin b M j ↔ j = d := by
  have hnp : ∀ j < 7, ¬ M.pad 5 j := pad_bad h hn hu
  obtain ⟨d,hd,hr⟩ := pin_reader_exists b h
  have hP : PV b M := pv_of h
  have hop : M.op d = (if b then 0 else 1) := by
    by_contra hh
    obtain ⟨v,hv⟩ := pin_wrong_const hP hd hr hh
    by_cases hd' : d+1 < 7
    · obtain ⟨j,hij,hj,hrj⟩ := hn.used d hd' (hnp d hd)
      exact consuming_const hP hij hj hv hrj hu
    · have eq : d = 6 := by omega
      subst d
      have hout : M.so = 11 := (hn.out (by decide)).resolve_right (hnp 6 (by decide))
      have he : ∀ (b v : Bool), ∃ r : Fin 16, rowFun 5 f (prow b r.val) ≠ v := by decide +kernel
      obtain ⟨x,hx⟩ := he b v
      have R : PR b (prow b x.val) := ⟨x.val,x.isLt,rfl⟩
      have hval := hP.out_eq _ R
      rw [hout] at hval
      change M.w 6 (prow b x.val)  = rowFun 5 f (prow b x.val) at hval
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

lemma lower_both
    (h0 : ∀ M, Valid 4 5 (rowFun 4 (pf false)) (· < 16) M → False)
    (h1 : ∀ M, Valid 4 5 (rowFun 4 (pf true)) (· < 16) M → False) :
    ∀ t, HasCircuitSize 5 f t → 8 ≤ t := by
  rintro t ⟨C,hc,hs,he⟩
  by_contra! hsmall
  have hv := valid_ofCirc 5 7 (rowFun 5 f) (· < 32) C hc (by omega : C.size ≤ 7) (fun r _ => he _)
  obtain ⟨M,hM,hn,_⟩ := exists_nf2 ⟨_,hv⟩
  obtain ⟨i,hi,hop0,hr0⟩ := force_reader hM hn h0
  obtain ⟨j,hj,hop1,hr1⟩ := force_reader hM hn h1
  have hri := (hr0 i hi).mpr rfl
  have hij : i = j := (hr1 i hi).mp (by simpa only [readsPin,pin] using hri)
  change M.op i = 1 at hop0
  change M.op j = 0 at hop1
  rw [hij,hop1] at hop0
  contradiction

end PEqualNP.Outside.V_meta_70749__k8.Core

namespace PEqualNP.Outside.V_meta_70749__k8.AntiMajTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f (b : Bool) (x : Fin 4 → Bool) : Bool := (if b then (895 : ℕ) else 1919).testBit (tableIndex x)

def pin (_b : Bool) : ℕ := 0
def prow (_b : Bool) (r : ℕ) : ℕ := 2*r+1
def pf (_b : Bool) (x : Fin 3 → Bool) : Bool :=
  (23 : ℕ).testBit (tableIndex x)
def ps (b : Bool) (j k : ℕ) : ℕ := if k = pin b then 3 + j else if k < pin b then k else k-1

def pinMod (b : Bool) (M : Model) : Model where
  op := M.op
  s1 j := ps b j (M.s1 j)
  s2 j := ps b j (M.s2 j)
  so := ps b 5 M.so
  w j r := M.w j (prow b r)

lemma pin_lt (b : Bool) : pin b < 4 := by cases b <;> decide
lemma prow_lt (b : Bool) (r : Fin 8) : prow b r.val < 16 := by
  revert b r; decide +kernel
lemma pin_pbit (b : Bool) (r : Fin 8) : (prow b r.val).testBit (pin b) = true := by
  revert b r; decide +kernel
lemma pin_bit (b : Bool) (r : Fin 8) (k : Fin 4) (hn : k.val ≠ pin b) :
    (prow b r.val).testBit k.val = r.val.testBit (if k.val < pin b then k.val else k.val-1) := by
  revert b r k; decide +kernel
lemma pin_bnd (b : Bool) {j k : ℕ} (h : k ≤ 4+j) : ps b j k ≤ 3+j := by
  have := pin_lt b
  unfold ps
  split_ifs <;> omega

lemma pin_sv (b : Bool) {M : Model} {j k r : ℕ} (hr : r < 8) :
    (pinMod b M).sv 3 j (ps b j k) r =
      (if k = pin b then false else M.sv 4 j k (prow b r)) := by
  have hp := pin_lt b
  by_cases he : k = pin b
  · simp [ps, Model.sv, he]
  by_cases hl : k < 4
  · have hh : (if k < pin b then k else k-1) < 3 := by split_ifs <;> omega
    simp only [Model.sv, ps, if_neg he, if_pos hl, if_pos hh]
    exact (pin_bit b ⟨r,hr⟩ ⟨k,hl⟩ he).symm
  · have hg : ¬ k < pin b := by omega
    have h1 : ¬ k-1 < 3 := by omega
    have h2 : k-1-3 = k-4 := by omega
    have h3 : k-1 < 3+j ↔ k < 4+j := by omega
    simp [Model.sv, ps, if_neg he, if_neg hl, if_neg hg, if_neg h1, h2,h3,pinMod]

lemma pin_no_reads_valid (b : Bool) {M : Model}
    (hm : Valid 4 5 (fun r => rowFun 4 (f b) r) (fun r => ∃ t < 8, prow b t = r) M)
    (hrd : ∀ j < 5, M.s1 j ≠ pin b ∧ M.s2 j ≠ pin b) (hout : M.so ≠ pin b) :
    Valid 3 5 (rowFun 3 (pf b)) (· < 8) (pinMod b M) where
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
    rw [show (pinMod b M).so = ps b 5 M.so by rfl, pin_sv b hr, if_neg hout]
    have he : ∀ (c : Bool) (r : Fin 8), rowFun 4 (f c) (prow c r.val) = rowFun 3 (pf c) r.val := by decide +kernel
    exact (hm.out_eq _ ⟨r,hr,rfl⟩).trans (he b ⟨r,hr⟩)


def PR (b : Bool) (r : ℕ) : Prop := ∃ t < 8, prow b t = r
abbrev PV (b : Bool) (M : Model) := Valid 4 5 (rowFun 4 (f b)) (PR b) M

def readsPin (b : Bool) (M : Model) (j : ℕ) : Prop := M.s1 j = pin b ∨ M.s2 j = pin b

lemma less_with_pad {b : Bool} {M N : Model} (hN : PV b N)
    (hpad : N.pad 4 0) (hnone : ∀ j < 5, ¬ M.pad 4 j) :
    meas2 4 5 N < meas2 4 5 M := by
  have hu : muf 5 (ind 4 N) < muf 5 (ind 4 M) := by
    unfold muf
    apply Finset.sum_lt_sum
    · intro j hj
      have hlt := Finset.mem_range.mp hj
      rw [show ind 4 M j = 1 by simp [ind, hnone j hlt]]
      by_cases h : N.pad 4 j <;> simp [ind, h]
    · exact ⟨0, by decide, by simp [ind, hpad, hnone 0 (by decide)]⟩
  have hm : muf 5 (ind 4 N) + 1 ≤ muf 5 (ind 4 M) := by omega
  have hb := lexWord_lt_pow hN
  unfold meas2
  calc
    _ < lexB 4 5 ^ 5 * muf 5 (ind 4 N) + lexB 4 5 ^ 5 := Nat.add_lt_add_left hb _
    _ = lexB 4 5 ^ 5 * (muf 5 (ind 4 N) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ lexB 4 5 ^ 5 * muf 5 (ind 4 M) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := Nat.le_add_right _ _

lemma pin_reader_exists (b : Bool) {M : Model} (h : Valid 4 5 (rowFun 4 (f b)) (· < 16) M) :
    ∃ d < 5, readsPin b M d := by
  by_contra hnone
  have hr : ∀ d < 5, ¬ readsPin b M d := fun d hd hd' => hnone ⟨d,hd,hd'⟩
  have hso : M.so ≠ pin b := by
    intro he
    have hx := h.out_eq (prow b 7) (prow_lt b ⟨7,by decide⟩)
    rw [he] at hx
    have hx0 : rowFun 4 (f b) (prow b 7) = false := by cases b <;> decide +kernel
    have hh := pin_pbit b ⟨7,by decide⟩
    simp [Model.sv,pin_lt,hh,hx0] at hx
  let p : ℕ := 6
  let q : ℕ := 7
  have hbits : ∀ k : Fin 4, k.val ≠ pin b → p.testBit k.val = q.testBit k.val := by
    change ∀ k : Fin 4, k.val ≠ pin b → (6 : ℕ).testBit k.val =
      (7 : ℕ).testBit k.val
    cases b <;> decide +kernel
  have hdiff : rowFun 4 (f b) p ≠ rowFun 4 (f b) q := by cases b <;> decide +kernel
  have sv_eq (j k : ℕ) (hk : k ≠ pin b)
      (ih : ∀ i < j, M.w i p = M.w i q) : M.sv 4 j k p = M.sv 4 j k q := by
    unfold Model.sv
    split
    · exact hbits ⟨k,by assumption⟩ hk
    · split
      · exact ih (k-4) (by omega)
      · rfl
  have hp : p < 16 := by decide
  have hq : q < 16 := by decide
  have hw : ∀ j < 5, M.w j p = M.w j q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hne := not_or.mp (hr j hj)
      rw [h.w_eq j hj p hp, h.w_eq j hj q hq,
        sv_eq j _ hne.1 (fun i hi => ih i hi (by omega)), sv_eq j _ hne.2 (fun i hi => ih i hi (by omega))]
  exact hdiff ((h.out_eq p hp).symm.trans ((sv_eq 5 _ hso hw).trans (h.out_eq q hq)))

lemma pv_of {b : Bool} {M : Model} (h : Valid 4 5 (rowFun 4 (f b)) (· < 16) M) : PV b M :=
  ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
    fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
    fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩


lemma normalize_pin {b : Bool} {M : Model} (h : Valid 4 5 (rowFun 4 (f b)) (· < 16) M) :
    ∃ N, PV b N ∧ NF 4 5 N ∧ N.pad 4 0 ∧ ∀ j < 5, ¬ readsPin b N j := by
  obtain ⟨d,hd,hr⟩ := pin_reader_exists b h
  have hv : PV b M := pv_of h
  have triv {W : Model} (hW : PV b W) {j : ℕ} (hj : j < 5) (hrj : readsPin b W j) :
      ∃ t, PV b (mv 4 5 W j t) := by
    have hs (r : ℕ) (he : PR b r) : W.sv 4 j (pin b) r = true := by
      obtain ⟨z,hz,rfl⟩ := he
      simpa [Model.sv,pin_lt] using pin_pbit b ⟨z,hz⟩
    have hs' : (∀ r, PR b r → W.sv 4 j (W.s1 j) r = true) ∨
        (∀ r, PR b r → W.sv 4 j (W.s2 j) r = true) := by
      rcases hrj with ha|ha
      · exact .inl fun r h => ha ▸ hs r h
      · exact .inr fun r h => ha ▸ hs r h
    obtain ⟨t,ht,he⟩ := true_src hW hj hs'
    exact ⟨t,valid_mv hW hj ht (fun _ => he)⟩
  obtain ⟨t,ht⟩ := triv hv hd hr
  have h0 : (mv 4 5 M d t).pad 4 0 := pad_mv0
  classical
  let N := mv 4 5 M d t
  have hex : ∃ z, ∃ W, PV b W ∧ meas2 4 5 W = z := ⟨_,N,ht,rfl⟩
  obtain ⟨W,hW,he⟩ := Nat.find_spec hex
  have hmin : ∀ W', PV b W' → meas2 4 5 W' < meas2 4 5 W → False := by
    intro W' hw hlt
    exact Nat.find_min hex (he ▸ hlt) ⟨W',hw,rfl⟩
  have hn := nf_of_min2 hW hmin
  have hdown : ∀ j < 5, W.pad 4 j → W.pad 4 0 := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih => exact fun hj hp => ih (by omega) (hn.pre j hj hp)
  have hpad : W.pad 4 0 := by
    by_contra hh
    exact hmin N ht (less_with_pad ht h0 (fun j hj hp => hh (hdown j hj hp)))
  refine ⟨W,hW,hn,hpad,?_⟩
  intro j hj hrj
  obtain ⟨u,hu⟩ := triv hW hj hrj
  have hnp : ¬ W.pad 4 j := by
    intro hw
    have hp := pin_lt b
    rcases hrj with hh|hh
    · have hh' := hw.2.1.symm.trans hh; omega
    · have hh' := hw.2.2.symm.trans hh; omega
  exact hmin _ hu (meas2_mv hW hu hj (.inl hnp))

def trimIdx (k : ℕ) := if k < 3 then k else k-1

def trim (M : Model) : Model where
  op j := M.op (j+1)
  s1 j := trimIdx (M.s1 (j+1))
  s2 j := trimIdx (M.s2 (j+1))
  so := trimIdx M.so
  w j := M.w (j+1)

lemma trimIdx_le {k j : ℕ} (h : k ≤ 3+(j+1)) : trimIdx k ≤ 3+j := by
  unfold trimIdx
  split <;> omega

lemma sv_trim {M : Model} {j k r : ℕ} (h : k ≠ 3) :
    (trim M).sv 3 j (trimIdx k) r = M.sv 3 (j+1) k r := by
  by_cases h0 : k < 3
  · simp [Model.sv, trimIdx, h0]
  · have h1 : ¬ k-1 < 3 := by omega
    have h2 : k-1 < 3+j ↔ k < 3+(j+1) := by omega
    simp only [Model.sv, trimIdx, if_neg h0, if_neg h1, h2]
    split
    · simp only [trim]
      congr 2
      omega
    · rfl

lemma transfer {b : Bool} {M : Model} (h : Valid 4 5 (rowFun 4 (f b)) (· < 16) M) :
    ∃ W, Valid 3 4 (rowFun 3 (pf b)) (· < 8) W := by
  obtain ⟨V,hV,hn,hpad,hrd⟩ := normalize_pin (b := b) h
  have hso : V.so ≠ pin b := by
    intro he
    have hh := hV.out_eq (prow b 7) ⟨7,by decide,rfl⟩
    rw [he] at hh
    have hfalse : rowFun 4 (f b) (prow b 7) = false := by cases b <;> decide +kernel
    have htrue := pin_pbit b ⟨7,by decide⟩
    simp [Model.sv,pin_lt,hfalse,htrue] at hh
  let W := pinMod b V
  have hv := pin_no_reads_valid b hV (fun j hj => not_or.mp (hrd j hj)) hso
  have hpin := pin_lt b
  have hpidx : ps b 0 4 = 3 := by unfold ps; split_ifs <;> omega
  have hp : W.pad 3 0 := by
    refine ⟨hpad.1,?_,?_⟩
    · change ps b 0 (V.s1 0) = 3
      rw [hpad.2.1]; exact hpidx
    · change ps b 0 (V.s2 0) = 3
      rw [hpad.2.2]; exact hpidx
  have hs (j : ℕ) (hj : j < 4) : W.s1 (j+1) ≠ 3 ∧ W.s2 (j+1) ≠ 3 := by
    have hh := hn.noPadRd (j+1) (by omega) 0 (by omega) hpad
    have hr := not_or.mp (hrd (j+1) (by omega))
    have key (k : ℕ) (h1 : k ≠ 4 + 0) (h2 : k ≠ pin b) : ps b (j+1) k ≠ 3 := by
      unfold ps
      split_ifs <;> omega
    exact ⟨key _ hh.1 hr.1,key _ hh.2 hr.2⟩
  have hnout : W.so ≠ 3 := by
    intro he
    have hh := hv.out_eq 7 (by decide)
    rw [he] at hh
    have hfalse : rowFun 3 (pf b) 7 = false := by cases b <;> decide +kernel
    have htrue : W.w 0 7 = true := pad_w hv (by decide) hp (by decide)
    change W.w 0 7 = rowFun 3 (pf b) 7 at hh
    rw [htrue,hfalse] at hh
    contradiction
  refine ⟨trim W,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j hj => hv.op_lt (j+1) (by omega)
  · intro j hj he; simp only [trim]; rw [hv.not_eq (j+1) (by omega) he]
  · exact fun j hj => trimIdx_le (hv.s1_le (j+1) (by omega))
  · exact fun j hj => trimIdx_le (hv.s2_le (j+1) (by omega))
  · exact trimIdx_le (j := 4) hv.so_le
  · intro j hj r hr
    change W.w (j+1) r = gfun (W.op (j+1))
      ((trim W).sv 3 j (trimIdx (W.s1 (j+1))) r) ((trim W).sv 3 j (trimIdx (W.s2 (j+1))) r)
    rw [sv_trim (hs j hj).1, sv_trim (hs j hj).2]
    exact hv.w_eq (j+1) (by omega) r hr
  · intro r hr
    change (trim W).sv 3 4 (trimIdx W.so) r = rowFun 3 (pf b) r
    rw [sv_trim hnout]
    exact hv.out_eq r hr

lemma face_no_model (b : Bool)
    (hu : ¬ FormulaSat (enc2 3 4 (rowFun 3 (pf b)) (List.range 8)))
    (M : Model) (hm : Valid 4 5 (rowFun 4 (f b)) (· < 16) M) : False := by
  obtain ⟨W,hW⟩ := transfer hm
  have h : Valid 3 4 (rowFun 3 (pf b)) (· ∈ List.range 8) W :=
    ⟨hW.op_lt,hW.not_eq,hW.s1_le,hW.s2_le,hW.so_le,
      fun j hj r hr => hW.w_eq j hj r (List.mem_range.mp hr),
      fun r hr => hW.out_eq r (List.mem_range.mp hr)⟩
  obtain ⟨V,hV,hn,hl⟩ := exists_nf2 ⟨_,h⟩
  exact hu ⟨val 3 4 V,enc2_sat (fun _ hr => List.mem_range.mp hr) hV hn hl⟩

end PEqualNP.Outside.V_meta_70749__k8.AntiMajTransfer

namespace PEqualNP.Outside.V_meta_70749__k8.LowerAntiMaj
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def fn (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)


def rows : List ℕ := [0,1,2,3,4,5,6,7]


def F : List (List ℕ) := enc2 3 4 (rowFun 3 fn) rows

def c_Kw_0 : List Nat := [
92825219934610156736239435197197900140156324183551869343832451704969795077676435202974586224165153803073532070047070317144670174803539347281420081716290577281179825361662272665345213365454429849680313988833623529206876826858017300820767008675578493626566590337429355113000735387285477022020151146658454835201,
89887356945444883184319942301701996066355634176555238132305102039666906570641975802535187668607677107672198687484807868213078592653101421235220554243222796846521412011005149206983366754867381924284175780511714212361706582591737289259914504786134794761159336733387438446675938265471907082491659779897466955844,
97700690557547886542606018674634742717461482739392452512241725428713111031455052047052765763447071769760424156394530376451549345075362878001107734769073631890858927127701060662630364016389584891314501792045697732024485360972488558196603023053880058224534331966716065948053188615305590238769919772005767577727,
89884659067242138003967001577197545356632078362245961435025360371443589730180685637123368624154846551310697778763084992390175973221659748706925835754918802507379821181855228400309842749409155560704523530119235882844987970308544931330546998374669890010807682795507021257775645563897532145895379519865037887488,
89884656743116424076312132082067812420227752931930041925356093012354382725238245385006279816578847373686266802753126578311543973812009358788707527208095978197322400740300137733145789124825295865294573465602624932812305495302644386597864113899904143852078492161998729922387307225520124221763562221911045832927,
103183024647523635004011057497115171879623796211738872324891555417486377605747869415994811420848503169861634158226754429851583862612665067255876719887830214085905747179667979421386784123574426475891090031040276861910744854469533689677623768747221317138521033042673179279978050028315039085620695811485090705661,
106131495571000206064663700486292465262805456541525619202752290327867682837045944792014908188174022494525234895008250039501503675338746411953889496857294991762224578090998695864244574367304574040718468662845082325619729877856435764889134490080564973431440653023157030033410044660324582998451444727636537477424,
108063554631203762599721844102499569391110768700789174754767498310120058722132023467527870319889695682974226840808981234747813943874998710655778956238052312827291327059746740569332051380392273227527696459523246952510737023276883479223028178823425618882675674627591309459526978746131302847813161533664354080768,
109985820115531453038588424186958282280918430666311815084044023289460921807226613463850823267612730208437229012454305351144486169074523549660318161592486777519836404963416764605047782532189014049938749163028880569489318509346486058423602267300895644272313339055717327533147473150466919648833581849709767557120,
112399709924061082175542902416392609839080970355726624248798106054802990504800310015225482117471742630772187071189460262412523801735247475760784635876495184138792654691995919170133129264009557729403125270803007114042961807400347778025354651623355093853861240597644757571404297156508956859523042952734653178315,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319965316711083289485455890839720566125097255783456311252295929157348885313402800844430113535995050708578052076594346433041904449167879946310875533733457692727810,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407216616320682623745915833172779319773513098438245407404856719626962147548788978795337090929392045357434695609879054885823526666437981771304418839122402525964198798181061164531712,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
2494800386918399764570465891296048207584314075544321926878184053046514864836205082231197456865794626361678058555240619054965547485491992075923964747856039275400007091188857095646922151805453733978316695930679904991663513068901087986111069085560055196883901133594695052052948119037930012409856]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
89897992025685734600028589463854103868844051413942731300747680603249859195890115761998345995095493606718456140055657623915346153658574134279526625996806343428672639599335859468119938558854654330993506739026043131529820775230965650180163877499834023305233191481224929437483155598716882430500188127590800194073,
89911684870396571539269682605790447131735266889747791717018009901345025629211775954920183642885174484652969719565962226608647755036940396634039330381563586686451778034147610811915847831986560449379901553472469069146200696553299362007348012680310218185799857048165914115882760486022981589114127120214100300314,
112548310900304315875568160982390264399305853597044041120929782159281503684453894710792271955491164233830472057574260351113251754360314722692579457134295249051238155126924394704432630899988993147453008223370849096402623959032290369281517668331094780427841463573800560793120629053187779125879697010096635882021,
117195315736906668240927978415898152857422872448202555022685192239876816504825023465927633345254898587772470450086110925992137236262784994037068591396757729484706877721592097855607770058230820511035488928938896921189625447153119593167249125538753901251621697566054292384033333704706211841580949223623181216019,
107881506292374865515573769760397523486468355480435039512102072299014032554822901357635933610269183734890021931350006134952743001370523026673133132527657018846843524470172677651044726465921839437751122997354538475873351156107299111799127504314143410703992534542714468260341323358157850734652427316516201060906,
89892891448321116119494083744210057312983446096165055368096034336129742114390722604837510657248824725014602272293155085599071857726285955764240749759442594888514037513596991303761056503668874978892235035755967323405503777710306701021900252173751323677263380770190015448462832244698119144653192058636572341020,
94539231485460496424376166906865125681475885633584398759951451133503769578731320281350467377788995188993227508142032866560128860119839270241019877018507460674191518318914011867965895421567696125416449573445190296485338622020014581179884471273665441534245287442973266512360919477025750423730700091731336743103,
91293583736145217331403086222171216236666838231686337479422657056558832469407790590826041520445995277034026999688293489739675621692452960510125659012031222820880932597049958042944211867106436184605559746662977037533808595247493804927287366381877638902599696703102145977874255295512951661008796721384972874513,
128993573010888364500026912760304100308266253555412938149629193131657837809245003179193756409478709434560562509328849237157216071615252365035012954678807645734240113014706606512350307053323177274889336138171609177294979584178263389010709826364859297189304474724846927657912047041395201349703459659759910660307,
112050939513080614295321736197092747376117015161786940964963991707247330222231570523344241301338876518275517665944804962336000110120862303195617597869014188582673322286339267035654532666242564784465657069463062382477110379901445742997872622054352970065012286149582798898558512859243216012352064588099444523183,
108242282698482777334430038940541322148468975001111773232837118501911821711184503653940550210098926800127218429438698064900363505114675341932207858170412010962271114320183415580993915759241056630205348541183197053846156341748462291545757398338888034437830636286282542456379387560266959878770154328294195054877,
93188206129050230723226368990459214431335593078778819640528169129372257121598238266573339788439717895061423044563076867360313616153424128058518076807798099950097477183011056588985277625654863479775147441425632277459471870846705760109101050208937270960934562130741062822443421900865774494790225849071121619401,
89895633369892178845640117333158069142556978242766699656371659290156794553711368466847370907633687035122110638373817490918003841194249726699565104511915405834580082364986430886158985208145934105974394952114359451609429728760148386706572005824874175738025464728294514593370029830711548097643728608822453373313,
106528811059153446923361967082279075463328010642503676420163832568161488038107498834289495273338445484680983259751327212737682232303639038508886105879982246321260039557192077418873283906042136717524632508027361473717723308790030399714252197016713670072310175719711773479003604828789921417864460016987790977580,
102317929095892525315097312825136513136471491910507592184150416377400868035961944330456610794921216931675177590504792296556715515486287714459242641384223584993582425232737583320721056384987796952024524359939965528320713476814235024906943191824301628376592411923351306944749582839238835083596412264751936825822,
110915670596615530462375394464172113647208399124062802512643166691341788175203239968788727094336808150806785525970288908151020390802717520590312805566203319882231846680158814068611093773631200814422664983446198249886493887040176756049959477888769598356958069622567746512285003894895491530099255893958304287681,
100912687619014020293306258179457258374543100243941207462198290200841441109539552999638966707451132054870658435828812159683596775185086210731433723056899975933463687828934396799202546078751859680219394745551754101292396806238732818789337537735477200724686157687724486159975330129656560606293568329408077522986,
142253957159750632507726892648790548541823558191240414905436997788595308400825122994555685785623107709400171693074574977877252474603209600073202931480082946794207758996277793827781019474431948233650307531319668754505862740867061571865161564829522883749747217151766707777985287314581199046426551846950863882763,
123428683799380665556079201035956837114523456415071613098336522506601960756937272221875169621520149516152639473466442236206459431189056628242774954749923764366580491048634547703792639075894022249311271760412821583905145211678232698187875837499226484220983634929692761640029608413854103874016288582198182173123,
116844118075812253628431353100381461415756102436852827023243442191095575734436951499419741442149790168718628694601282516185567728891041669610244419290520090415171844319240591696292672642840450849130573411296678845069724780452480364547819897095971667065562043273753397450107918922340873912098083452048469162232,
110871722210657488670775460109471021331967427360671309305596744319244286382212747364234212719792872181541949783338395713862027346125191410991583329125408240751430350756699161997144206819011672043596339286391773135840491432379643700004571656141663284910266477330708475942178348443172269912466716103367280781851,
94505972337897947055148998977301522220998819086508050021492496712753784030253004404759287582690475138011237489765335253811571731426456986966832694840162030866184594046687245329720749283703132142295219683835581268837175556820221295133267548903327010790479224820444577795948639758176819621234953523014710348157,
114073992556691215051044734773865440263419970390095007514001022390035670401732642354004471080341541465205647211303342628000061495547586018888058063752168935059626933928035122350380556994922685123398523878277506676002294733981546567922463241624834468991887475817470383195116660104500189615156297136752999047446,
102129728525034655635775805411372116392638180884926699880481027253573268375869411987315234988001096195954370926360838420869961101962435769915508499847116125785495923442826259917128721138555199955683904243760600644352513096622089998977312578303937792313326774150278359434979399543407486182916832756367830899006,
93664318409840702065901073118006374438282082884283942723468308119773189418202086804511731926910684477707751767849626747676716342157413695731570524278074703304263185676025321811623295247650255867360140725463463769999301450196300708851606075692074011065784679393785463616108663298401967407952072539592931324428,
114907281749600222457967636965857252854928029246134592637690939383194022905366462681150706017105400767646871163593678361472829080781906810832533320625174198732053485073571234442652602119788079367185387467791582469691596700634169307521423152305438412024441299334570441389181155607515269572316155070342028781813,
101489846735440329794630250598222265228014278481590306444029302247602462859448100283030753511044684566204315757212262471854726008380030615710342936508835788126171336052822402130648819764242525991207677360768122795901054572495430502936983266003694033361577132467814214458328844202104260196118770184068510374165,
114123665625027572211452695442255141330883431925006587567790185724137712588473528019477296766496945962034344528394366154338851326451325892288070123639579233999447276832735880036167578966717160255871589288382310737150621149588825853612583422855647017988254680746848216883782222334104056326532104871127791733254,
113993113234629365640855408997901654262084095622108075102118072733650275317576333611540802013966101197182319220861885820946142819427600959610811174953960701593215703236110974297284205890148690462940755125981444859433901836626614887466709158464838085084489024055209093700063843798979612647622743555785358119506,
102220250735675492698541940859795483619250685897652799774526951474089468357983985660760564279639900117917967878510688008118225835010545160670899976136063099307221900026001970209904342826498004511152243508830922785619602270023802301633308438801100985062471636679864880815208245073652342035192077251641508694645,
90287827575362028621130374857497215416459416913179170102140772220591072606980005933226046946126582969259903424792756247470020155509434170113419594016014130925572852456966551717525676932300200229446150686695573570248595077805263630448407232280485450355778423556398961840679737574487915250553414867370713331852,
112456780269684322718576708222417092857975548899105990205083991865898177432594325629665662085661412750512322825393321348199720860254768625658875162424201981801681036887698968798625422631633692080347970412877211930133488250251295842730379839814665428086439985261055325805144773326712540762926981430158656731518,
90060212746014065510797957665957272634007169725520408566501888211900344461752933627346902782363373238123763575326612110838870177232554528974361654642221841482539789104441758036757406118790394439219404960487862632953202561831711638125225996089015101921777875062974789483515289871549947351981616050488273975913,
109045828441627773721687666980948851741914656940016074988642105919630542576116686491005195186568414763109444786517604656139563111067573531132157117775787582612294647744843035850869639843270379212951924019778926747158807821133672457092011762397321609086969321053655023864880255497208627552156973670631908323593,
99246384584853148642148782394692901252760037190209073536160826489530266587471610976907561456675337689157765288992961265362087621735494663978279847623893419002373734244030531752234602211273924517602974085798292802402256553213222857320408350329938431365050530133314835366943217157514114089113970896531278899379,
98982002739929674508593639285788117635890108799668369042855929948919859449200976881604632539210896991041557636790940909360305089272093042541597722976568818808538170414540104680087174535228447516417858775191148778230018651507391452584269908866172200705392739123899206744584548965733339899796874773843589625918,
121937062053685151425803295612045802398785984308011613529286541287669939200331365651697792981088859294312650514958344484949864317660506472186569373545692499638426296570631604416516470236570876016120538893471593055276833363094057087479280944201251289886120797771977418223498154042490466946292081310339893907457,
104948553500987367145567486259997563333455038403848198775123639735989389978925444989931638153557581405402700897708349522853686556540733186270811189340353079848064321873601410278360928004924013718678055435065298801270823968792664499646910550107184178223732513990729895096286939349932040530643971685296237191733,
100463326272658448568047857641598319060103346993802732552530753966370677184406580853915963866464838651988546348105294209446948598483242190156789656556538035600669276462877901386399634364597468219025935364206456041576405326043605272017020098974399324551135532054953606329870182682485739619093955135413512325629,
102403843020430792747059533272206127319437191118373385690253439953507957218327077200924342938825514897461851463054794314795996969625987147059745997992682187144330551041798807856938514982708452878855726351212651009561371345549003619438543017734448976125250706273294581158167773336179764761801348876962892322883,
102492376440789190994568249652247521793639095308166902078562125653334739061803512218707881970937382331067497147708774005750613406923936676500040565050994509423310484606441569429073895314030111143128809164779274099242486213783230070796779324103831732247493714840800759665718058447525025665088683759536163047554,
94588152780599795778979405357095500416285836478811275721609809961130581461545515829334124283303271844096818947895269536665057415573946024244572575932358317967885445730562777045816699335041192518421190120632991454734235122164995703931747342765408345866177215921132839814826492765730258480642060418491497015841,
129435759573380224009747007349215514894977849906564305777837506803079782774960470143274118338461207676971146959603254620752982707385749125287289731663023281759691311369971286984571332093034949399810484712555966233603078546326785038658635405252556767126737710371551008705835410471847767716974823272733203308544,
113993156105437339883483581681029719180679785687605994256615869736435158153914743862023725438297555308060741620217021675315314373556061620621467098715055900223720384160485459532426976961101348228674285275652470909126236025185050355049111942880425535550286643489228643463276035859143976503588227207940941793846,
91785304581597459308816639423206554452305017089028421598329294765451534528546385610020456548380362639427840114824358777898358957904763668512025339346391149243926167518181773208811146905869038555295843530169381493868370896284404216100278946925846434627882060666450933199408080879281198053668689487712125786741,
117284637636456902993820162478659765938048744815225020631899921931243160511883686856771597152513187865298100651054793318540147351152867609532654046106926072872941040407513998663868019688673130119409573135839827166121775036784020188341685427181276932857973196331754086838938526597729747956406138916880875862349,
106650448756651075296860559660495911447857554093279734879692838407042228700095021922243759326384091186011478739317307113021710809988159286455380446864468634271331824325983662368938632777284539068676666674273277088244503319981744880662648534232401643141868950623144572548072359277137901739871661083476693690581,
146732416599159468287993670406314780928984407085315413706887835680327620170957333443122470224811626025240774314183771976379801753258039788169917024460576026118087442956066219821781280771111629280019671393989947102300279163346100206575102975330873263947487293693731555493994890095223704550873483831388493582526,
90293549598945722410957817098169093546991555543217952220414115400111645660597778593353280200129631965910005875263729485313715459165339163195642984963988493733441942641007162681332790108757097725888697806661833238693015727248801291008847350491392325153187002085559618736213440960637827619653222076501839458861,
90197903057889475663943548672272963039212289705104892909440956446557490876572161511476658175765309542356995470439740841493354710189971875158658957142292426554653097289710039590472723496161104937202564320671120544878436718824479012393895170055539682609656876637756529320620126885801808052876382107654800015467,
118368656534395992645694353945026980690570544393732835402950711843594006613589033388973140966349077937228088570051064343983783582336111432884466651893799719630574455438823210472180731654462134889390827112528843930468895826473867920634867027372856838471580672236815644307383089927179816379690780933389054910746,
91515664694427356207385120369629666201302070494615175762377716145061434895717795901980962475065702905394422400525096435462581314795331750178686967631619132807641468431062132923531566941510430574706154461054905817596194562512363489973892983895266699908608372128894314553026348266807907024996823534624154278414,
102403843020430787741313243910993757622043702308607258713264085411118777786026064754500088415035908745866382080535694624493397551414062224798881099038616403676095572353887818553314208075728359004437517509828132166604398115643473688748421088126791086369485110868926927408333630473388578539157532279978778188409,
109420283145381425163375898188390881395284784293868198488254449868984999829673805225623364489292798276681478360254205380054953055003131464841190771430562218969812736748272556860191302447589879491533730450111757535862516264589586154572048569724075830880889476834343152433531660217000772324390494061218331408955,
91392336776369789914894875172097241128191577985961013703180812518373158522274738772791359424318680873958144035080612037548728032774129315350274860607931168023939882743318571680509943436593946056439706371728774077566869126636091782429763183900141965960923140221579188684837494507458820240922689849027237640427,
115738258323673182630286393936281728248510808505695225909741294699561562801260074736885050382538517152728295406042088894970232027985980752597699356509279395075768612300551263381586719296398419480035361884197656671594214270534132855346444278525326284941473023730206958356151496327990139583370192445814786332879,
128949725434121564205214998115645478784399188569016902816464516557328090320779027052967725709916925354245823027671964486862315331763434958580714271762952837630752935391734688246726037360722123901852251319973289874697841001897863739632669223362510231415011693472070748724652498691576663976314557387059210893429,
93099570990039538713154926356357854497193764985715451764492244686854622585665549950703145341527635316867168243346800023187160080512405018679818665625693869972227028311963186918688562618891262402503728312832538186478459481302168391621462170405298448616614163393841140801766609982141473870120332775223579175261,
106959832196066884079159978919523158736557648553203864531189889088137791381666499161077855823815164393894252183790013226714857186442880958116926583964331715211542579807545831149394448657474875897867464787507794595601537930236021986232455221022941943602163304370271433878013074276733963676207627428917735504624,
97433652793345597226503026047626411216095647835039468385311485447106809051077639353564452170043162236048369644370460527493854621398033969679982794168702242053575322458880187383324756205540012752609528459095366134149683011990865374260144018512689481549051804911550215103943816097234337025070952051875674606355,
109078789898861592261781013906008228695110563447930822267975524882488439935811623810931150550932158775713236215062195621628482417890825432046177012957719466271239598424865086534522156461994364511707608730560895711997640777134282088041651543200357873446063015038559093956998517347165649724456271194503470829576,
93230811055965112049818631887835225610864717555549912472573232708451625135299575716931808500631762585406623300766095654244861760012911009059577299610410394164732036843977215531245167768804904480629966125497292162754044592883648635770613933259755377121905196398347996703288793037413046970368120961456225356125,
94680108916854763504083781582104216235121054752741187587402893669836074523728892059079873017976822144644691956074880265849184913972663151463584656818147056937538660525340578880422322313123962259833860291411492282240990783500344036888131398754526733704558874994287512005720647300943146753974001864327152484355,
102492376367528302348672796017396721051045657301718343465950096137812046912010166112547586181171863976149978262649601070717365936594277540094697157057816040363826583701717492258713567367846554657903206901792547247737825605836405295126164782688131369751021167065574108635807125762410898753890142056987940307487,
96436140554284260266028269788682713208723873241403713615774023012882380950385443924588088488471194706086932314268614819363256744486969837201520693809566335603072706907675325628533907178108742740817448267973029590989544261928913805292094029599150905344481050005795147435826401267455050577374598993751344044586,
115345211346478026789629804327196010409690424157935901874913167141210173394974832538881655569185653329998658622613870974643502343706865864348367718057953414720905019545993765194782079439447990831937209079362289171335297016286086755682024469478465753868223760133899026720987070783016060088072723236760442268207,
90028111603952750475300310943372526207514828133774864333111320768615679147875245791640716808360098726396080500649812456947802627070919368038203728900380201148648189157397527216392489473215079557923674318832084013135148251849429025065969838652762488862645192213136207692262488857312230558981443289865541571187,
114252782738308133377766366284136935733161325211945480531110532589009321841098107968984977826920052819459249677175163290243717965951575055090106475178923707724987649967610697180819537759944809974598276976158494866242908474354147605487831397245015455834129809986536783782566619960112147522331247582507631917160,
146732411221223724421000516601165773666698302090225045278294528784688359495125622053460366712205331818064695771432487333174595643179892784843901901529941477861851514885354107258313838293440975087129210159818424195273567735669324503611314552455207678628785761774036553366587245213376548366775731963957687177467,
99999573422146002394450844422648067826390851107865275414626284544008729030441614519203480126846175416689799292626080773909917004618350649640733114939774565153137907821084809587178494298528733501136576593071319910585810870297857412968417905926685710462724021547125078823648761947000472758479359287215114113568,
93017044558976243167569829635837992243466047324542931068791100864471436084070293992711333337523111195590625546809315581260445128022193405384124937833231496310954689358383917863175016965041658782071686394305584467145281597855954337843116133839473201864277943039525621190925298894683570052422381920802661352004,
121623070728545145633665946913165511601445466222683979002948880203677069160220932017800566047791067840400181485795795181688104582857229804691765733832110640323199885838496946284101054933435249128896365393961605991485678795278392697980786878488683741225763838056658090468308546098740771295491990122434132070641,
94680108916854770989972954390485241915588060550872659174487478548717543879441509339650463136492355828733304272744099251713164043583963668878218150870771389594446738560306127528050808661407336656340154407563822827440107626688066786125492798541301237230985341079790991893609301839761973584940475080315872122931,
91728016269968302750434131945359010460849373039083633362799749745046527022375060905896077955166035458376440873954773552044943071885743163159586648138530705690766968711668724376023008255148700213248817740149654280743573611575567844130984348844028495313914099083706036387162506521189712886768993255288864571907,
113762610219887636264101426678572196015440283457617463529185041574526025616908659283845639138900631643828196648604143989487998454269576725791431983112897144998223074845678379992837616730229284443909233817158110462912057661670156093861090546590455326036458958561275359483064207204583143142892815970048640864944,
146732416609628501431971293115652324323722793908808275406505600987622401666779805402204061254793475478373428783203990197655253689691181337201731061002333872407763190020378783392289849507403914656587904553516898242685367555893446961219043725998295738901897574962772942572319739268182931447363057340140911422058,
109211184906104254989594602385198553329769346072546168971974620920984025320154390898572648585952596299911504768422375246282217875341379714560997616049415710897569095238294646758565312966306312057502653348455825650741547023661884213742658589445180891501232439967181760385749543763524242587377107981506809403940,
101442208483859717764115931137268190885453369847862496114354055654366935293494837351163977718093393097566780735397038540263468050866458708677536707163501103225333369467570589748679828662554705030909334591088659444331678815371597758598438489581427975643212247879598988955593661724912133142222259538388519821353,
115738260449168383024127258933384710662068909539821668949132269038782349074902718514977663938472295830554326500088305443015230841025017040294710707201174558933638976044325866417658717733685446767461243031512112394780850811348445935020601541632827644501381742232460559720155635081202199045799828770500758250330,
106752966797920058555585642208744079791378287519629548288401615340858316938947889323497483686149066995012615428145798898971595362852269108275371091854085748729095855365096869914013688329703698796592923509710173362179542906302440767180090374375143624911446149583662123860153650049606133876376477434519066544513,
124433633180853973143156672021454793247561969390631960678239002725713491927414678315682666336625164844647099041197980362795621900025329534115167811136374175043980253991111916774275744049225694254757154751295415201221487580046280311641818013754796830690012626741123550538171847390286202741870793406871377018888,
117582454441215295639682465647407619127394609913976533173318143079689327697443291787079981020337014581665101016430084374184849179488183232395763999596420176793761341618060975501374038505073590514004325435354680386896705228459265180702132391980398694947413751860143779570512034421694380511601632236820510583177,
113672493659883160699382535517156236584944627695798154066376918088639226980553844975367759969873169500071985236581608369832049292011235377386329205386714895024690707811614203869205751285785993056031988774511305842137157626815853729879594993301153185005809734310573447559364170964578256179410906206838268625605,
94771636059648367944067099563217688759204159415591551592922914119249651907257437527650310751310318257330530919517264443588267108817479953455629127836118001039726793914477426987717580447782839739474668663508029572192927251256895144506247312207151972611737572852734461873477757881165024664901910958758813563494,
94937941659765496411056582004065965186223606769234045291494579570325345812106877291071120447276739588016825217956025167669604723271409880571664347855083119190556736385567992299669889127536164697594736447041546685995966914909028105949612819394868352025827791393176886457529840818713374642999140949557734763035,
114114188771087934198320422788788039225489583386077149195431304096304030413744448420635252600739770212601400251719880170177218884588039315817503992948458549892469763369482545604389807779682055736499456953067420999272548117432715521190645640656277612182259645438487317288733572852742278065013095831125793845975,
91699106949087935399185703616629704073039493714647332326886257879066793561406097659449939855693095773246847849487207124761069850176283060976012761085462503531818857539055657268100740836051245296791500404177123354417049967076801044744065385138307371166001745165877196418419972975454377004728256132372802656940,
122318731596865158711086973329032251258082628928270177025808195745940568290881440980256836841683955223757027835611170163230201804909504182211997954289061394589459743726725791146349025635536396834046408556423118270763153892361688774030986028213815673893219815636369222752449890321001098067612485966145226455741,
122279174627737213259177087099434306313789930855666507347935834474937617227392778030421533505913464220506126475746466204296877468049770136152840242704614394047335442160474456552909749237904050742381398541192032287321165571005066329109731501550870874668894806103529553269017740040983085398499374828158082972030,
99246386837090465781483387607035795469773537789298463555577292069597238157292326369374135352462481213253864868708540161350190617191127275754295386475480053017973814680067598471857690837880118806480248237493995317643611012310271178326962465506736207369443964736899564953913602083400412959137961455496464521958,
97625192082386926315095264614273002108411541872154375419718775047369397854247438872377944261359565974890296568964324496715578463579560535023015995871075733449206044281119684355990335710076341543625310228903699411302353144643618866425257887080517634484259644594564744375901146144520549891403545857172677302820,
89905259112334036607527580991149729903226867909560979619333010534512688346419013790436379196433592711941885659301881501586859437300421898997116309385257504590108052014493742628629608395885188541810274550209764523498258544240956459964253388539034671026716839786680042040469993686468409274598277632772107888640,
122155739567066646313570529892527665145904508659284169982290187357120495380841736006052530665695568653532861809323789823102545600123981410140677842885064366316621681408408658154275453304143130556113077246688340492202932342198393848444827437751434357113047066877781023022972539668480782824812800502727160935159,
9807515460830106178715193281561212257467601635340996325622240612270365429231287054861823119311657141763253283407751414388159885176712665829825437779707273191151421502615268639130572740039400739009112141]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (23 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 3 4 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_70749__k8.LowerAntiMaj

namespace PEqualNP.Outside.V_meta_70749__k8.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [4, 5]⟩,
  ⟨.and, [1, 3]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.and, [2, 8]⟩,
  ⟨.and, [3, 4]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.not, [11]⟩], 12⟩

theorem upper : HasCircuitSize 5
    (fun x : Fin 5 → Bool => (2047999 : ℕ).testBit (tableIndex x)) 8 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [witness, FanInTwo]
  · decide
  · decide +kernel

end PEqualNP.Outside.V_meta_70749__k8.Witness

theorem PEqualNP.Outside.V_meta_70749__k8 : PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (2047999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (2047999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70749__k8.Witness.upper, PEqualNP.Outside.V_meta_70749__k8.Core.lower_both
    (PEqualNP.Outside.V_meta_70749__k8.AntiMajTransfer.face_no_model false PEqualNP.Outside.V_meta_70749__k8.LowerAntiMaj.unsat)
    (PEqualNP.Outside.V_meta_70749__k8.AntiMajTransfer.face_no_model true PEqualNP.Outside.V_meta_70749__k8.LowerAntiMaj.unsat)⟩
