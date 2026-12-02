import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6974.Helpers

def code (p : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0

def ofCode (m : Nat) : Fin 6 → Bool :=
  fun i => m.testBit i.val

lemma testBit_add_pow (a m k : Nat) (hlt : a < 2 ^ m) :
    (a + 2 ^ m).testBit k = if k = m then true else a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.lt_trichotomy k m with hlt' | rfl | hgt
  · have hne : k ≠ m := Nat.ne_of_lt hlt'
    simp only [hne, ↓reduceIte]
    have hpow : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
      have : m = k + (1 + (m - k - 1)) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]
  · simp only [↓reduceIte, decide_eq_true_eq]
    have h1 : (a + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt]
    rw [h1]
  · have hne : k ≠ m := Nat.ne_of_gt hgt
    simp only [hne, ↓reduceIte]
    have hle : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt
    have h1 : a + 2 ^ m < 2 ^ k := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      omega
    have h2 : a < 2 ^ k := by omega
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

lemma testBit_code (p : Fin 6 → Bool) (j : Fin 6) :
    (code p).testBit j.val = p j := by
  unfold code
  have hsum : ∀ (m : Nat) (f : Fin m → Bool) (k : Nat),
      (∑ i : Fin m, if f i = true then 2 ^ (i : Nat) else 0).testBit k =
      if h : k < m then f ⟨k, h⟩ else false := by
    intro m
    induction m with
    | zero => intro f k; simp
    | succ m ih =>
      intro f k
      rw [Fin.sum_univ_castSucc]
      have hlt : (∑ i : Fin m, if f i.castSucc = true then 2 ^ (i : Nat) else 0) < 2 ^ m := by
        have h1 : (∑ i : Fin m, if f i.castSucc = true then 2 ^ (i : Nat) else 0) ≤
            ∑ i : Fin m, 2 ^ (i : Nat) :=
          Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
        have h2 : ∀ t : Nat, (∑ i : Fin t, 2 ^ (i : Nat)) + 1 = 2 ^ t := by
          intro t; induction t with
          | zero => simp
          | succ t iht => rw [Fin.sum_univ_castSucc]; simp [pow_succ]; omega
        have := h2 m; omega
      cases hfm : f (Fin.last m)
      · simp only [Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [ih (fun i => f i.castSucc) k]
        by_cases hlt' : k < m
        · have hlt2 : k < m + 1 := by omega
          simp [hlt', hlt2]
        · by_cases hkm : k = m
          · subst hkm
            have h1 : k < k + 1 := Nat.lt_succ_self k
            simp only [Nat.lt_irrefl, ↓reduceDIte, h1]
            exact hfm.symm
          · have hlt2 : ¬ k < m + 1 := by omega
            simp [hlt', hlt2]
      · simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
        rw [testBit_add_pow _ m k hlt]
        by_cases hkm : k = m
        · subst hkm
          have h1 : k < k + 1 := Nat.lt_succ_self k
          simp only [↓reduceIte, h1]
          exact hfm.symm
        · simp only [hkm, ↓reduceIte]
          rw [ih (fun i => f i.castSucc) k]
          by_cases hlt' : k < m
          · have hlt2 : k < m + 1 := by omega
            simp [hlt', hlt2]
          · have hlt2 : ¬ k < m + 1 := by omega
            simp [hlt', hlt2]
  have := hsum 6 p j.val
  simpa [j.isLt] using this

lemma code_lt (p : Fin 6 → Bool) : code p < 64 := by
  unfold code
  have h1 : (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0) ≤
      ∑ i : Fin 6, 2 ^ (i : Nat) :=
    Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have h2 : (∑ i : Fin 6, 2 ^ (i : Nat)) = 63 := by decide
  omega

lemma code_ofCode (m : Nat) (hm : m < 64) : code (ofCode m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 6
  · exact testBit_code (ofCode m) ⟨k, hk⟩
  · have hc' : code (ofCode m) < 2 ^ 6 := by have := code_lt (ofCode m); omega
    have hm' : m < 2 ^ 6 := by omega
    have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm' (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    rw [h1, h2]


def T : Nat := (216436718 : Nat) + (3672455257 : Nat) * 4294967296
def M64 : Nat := 2 ^ 64 - 1

lemma testBit_M64 (u : Nat) : M64.testBit u = decide (u < 64) :=
  Nat.testBit_two_pow_sub_one 64 u

lemma testBit_remBit (uncov p u : Nat) (hu : u < 64) :
    (uncov &&& (M64 ^^^ p)).testBit u = (uncov.testBit u && !p.testBit u) := by
  rw [Nat.testBit_land, Nat.testBit_xor, testBit_M64]
  simp [hu]

def mkMask (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => (if f m then 1 <<< m else 0) ||| mkMask f m

lemma testBit_mkMask (f : Nat → Bool) (m u : Nat) :
    (mkMask f m).testBit u = (decide (u < m) && f u) := by
  induction m with
  | zero => simp [mkMask]
  | succ m ih =>
    simp only [mkMask, Nat.testBit_lor, ih]
    cases hfm : f m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_or]
      by_cases hum : u = m
      · subst hum; simp [hfm]
      · by_cases hlt : u < m
        · simp [hlt, show u < m + 1 by omega]
        · simp [hlt, show ¬ u < m + 1 by omega]
    · simp only [↓reduceIte, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hum : u = m
      · subst hum; simp [hfm]
      · have hne : m ≠ u := Ne.symm hum
        simp only [hne, decide_false, Bool.false_or]
        by_cases hlt : u < m
        · simp [hlt, show u < m + 1 by omega]
        · simp [hlt, show ¬ u < m + 1 by omega]

def cMatch (k u : Nat) : Bool :=
  (List.finRange 6).all fun i =>
    let d := (k / 3 ^ i.val) % 3
    d == 2 || d == (if u.testBit i.val then 1 else 0)

def cMask (k : Nat) : Nat := mkMask (cMatch k) 64

lemma testBit_cMask (k u : Nat) (hu : u < 64) :
    (cMask k).testBit u = cMatch k u := by
  unfold cMask
  rw [testBit_mkMask]
  simp [hu]

lemma cube_enc (c : Fin 6 → Fin 3) : ∃ k < 729,
    ∀ i : Fin 6, (c i).val = (k / 3 ^ i.val) % 3 := by
  refine ⟨(c 0).val + 3 * ((c 1).val + 3 * ((c 2).val + 3 * ((c 3).val + 3 * ((c 4).val + 3 * (c 5).val)))), ?_, ?_⟩
  · have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt; omega
  · intro i
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt
    fin_cases i <;> simp <;> omega

def primes : List Nat := [0xcc,0xaa,0xf00,0xc0c,0xa0a,0x8888,0xc000c0,0xa000a0,0x220022,0x440044,0xc000c00,0x4040404,0xc0c0000000000000,0x80800000808,0xc0000000c00000,0xa0000000a00000,0x44000000440000,0x40004000400040,0x800080008000800,0x5000000000,0x1100000000,0x300000000000,0x101000000000,0x5000000000000,0xa00000000000000,0x5000000000000000,0x8800000000000000,0x1000100000000,0x1000100000000000]
def byBit : List (List Nat) := [[],[0xaa,0xa0a,0x220022],[0xcc,0xc0c,0x440044,0x4040404],[0xcc,0xaa,0xc0c,0xa0a,0x8888,0x80800000808],[],[0xaa,0xa000a0,0x220022],[0xcc,0xc000c0,0x440044,0x40004000400040],[0xcc,0xaa,0x8888,0xc000c0,0xa000a0],[0xf00],[0xf00,0xa0a],[0xf00,0xc0c,0xc000c00,0x4040404],[0xf00,0xc0c,0xa0a,0x8888,0xc000c00,0x80800000808,0x800080008000800],[],[],[],[0x8888],[],[0x220022],[0x440044,0x4040404,0x44000000440000],[],[],[0xa000a0,0x220022,0xa0000000a00000],[0xc000c0,0x440044,0xc0000000c00000,0x44000000440000,0x40004000400040],[0xc000c0,0xa000a0,0xc0000000c00000,0xa0000000a00000],[],[],[0xc000c00,0x4040404],[0xc000c00,0x800080008000800],[],[],[],[],[0x1100000000,0x1000100000000],[],[],[0x80800000808],[0x5000000000,0x1100000000,0x101000000000],[],[0x40004000400040,0x5000000000],[],[],[],[],[0x80800000808,0x800080008000800],[0x300000000000,0x101000000000,0x1000100000000000],[0x300000000000],[],[],[0x5000000000000,0x1000100000000],[],[0x44000000440000,0x5000000000000],[],[],[0xa0000000a00000],[0xc0c0000000000000,0xc0000000c00000,0x44000000440000,0x40004000400040],[0xc0c0000000000000,0xc0000000c00000,0xa0000000a00000],[],[0xa00000000000000],[],[0x800080008000800,0xa00000000000000,0x8800000000000000],[0x5000000000000000,0x1000100000000000],[],[0xc0c0000000000000,0x5000000000000000],[0xc0c0000000000000,0x8800000000000000]]

lemma valid_to_prime : (List.range 729).all (fun k =>
    if (cMask k &&& T) == cMask k then
      primes.any (fun p => (cMask k &&& p) == cMask k)
    else true) = true := by
  decide +kernel

lemma byBit_ok : (List.range 64).all (fun u =>
    primes.all (fun p => !p.testBit u || (byBit.getD u []).contains p)) = true := by
  decide +kernel

lemma land_eq_implies_bit {a b : Nat} (h : (a &&& b) = a) (u : Nat) (ha : a.testBit u = true) :
    b.testBit u = true := by
  have hb := congrArg (fun n => n.testBit u) h
  rw [Nat.testBit_land, ha, Bool.true_and] at hb
  exact hb

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

lemma nodup_of_nodupB {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans h.1), ih h.2⟩

inductive Cert
  | fail (u : Nat)
  | indep (us : List Nat)
  | br (u : Nat) (kids : List Cert)

def checkCert : Nat → Nat → Cert → Bool
  | 0, uncov, .fail u => decide (u < 64) && uncov.testBit u
  | rem, uncov, .indep us =>
      decide (us.length = rem + 1) &&
      nodupB us &&
      us.all (fun u => decide (u < 64) && uncov.testBit u) &&
      primes.all (fun p => decide (us.countP (fun u => p.testBit u) ≤ 1))
  | rem + 1, uncov, .br u kids =>
      decide (u < 64) && uncov.testBit u &&
      let cs := byBit.getD u []
      (cs.length == kids.length) &&
      checkKids rem uncov cs kids
  | _, _, _ => false
where
  checkKids : Nat → Nat → List Nat → List Cert → Bool
    | _, _, [], [] => true
    | rem, uncov, p :: ps, k :: ks =>
        checkCert rem (uncov &&& (M64 ^^^ p)) k && checkKids rem uncov ps ks
    | _, _, _, _ => false

lemma checkKids_mem {rem uncov : Nat} {ps : List Nat} {ks : List Cert}
    (h : checkCert.checkKids rem uncov ps ks = true) {p : Nat} (hp : p ∈ ps) :
    ∃ k, checkCert rem (uncov &&& (M64 ^^^ p)) k = true := by
  induction ps generalizing ks with
  | nil => simp at hp
  | cons a ps ih =>
    cases ks with
    | nil => simp [checkCert.checkKids] at h
    | cons k ks =>
      simp only [checkCert.checkKids, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨k, h.1⟩
      · exact ih h.2 hp'

lemma countP_le_one_unique {l : List Nat} {q : Nat → Bool}
    (h : l.countP q ≤ 1) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hqa : q a = true) (hqb : q b = true)
    (hnd : l.Nodup) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    simp only [List.countP_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · simp only [hqa, ↓reduceIte] at h
      have hpos : 0 < xs.countP q := List.countP_pos_iff.mpr ⟨b, hb', hqb⟩
      omega
    · simp only [hqb, ↓reduceIte] at h
      have hpos : 0 < xs.countP q := List.countP_pos_iff.mpr ⟨a, ha', hqa⟩
      omega
    · have hle : xs.countP q ≤ 1 := by split_ifs at h <;> omega
      exact ih hle ha' hb' hnd'

lemma checkCert_sound : ∀ (rem uncov : Nat) (cert : Cert),
    checkCert rem uncov cert = true →
    ∀ (P : Finset Nat), P.card ≤ rem → (∀ p ∈ P, p ∈ primes) →
    (∀ u < 64, uncov.testBit u = true → ∃ p ∈ P, p.testBit u = true) → False := by
  intro rem
  induction rem with
  | zero =>
    intro uncov cert h P hcard hsub hcov
    cases cert with
    | fail u =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, hp, _⟩ := hcov u h.1 h.2
      have : P.card = 0 := Nat.eq_zero_of_le_zero hcard
      rw [Finset.card_eq_zero] at this; subst this; simp at hp
    | indep us =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hlen, _⟩, hall⟩, _⟩
      cases us with
      | nil => simp at hlen
      | cons u _ =>
        have hu := List.all_eq_true.mp hall u (by simp)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        obtain ⟨p, hp, _⟩ := hcov u hu.1 hu.2
        have : P.card = 0 := Nat.eq_zero_of_le_zero hcard
        rw [Finset.card_eq_zero] at this; subst this; simp at hp
    | br _ _ => simp [checkCert] at h
  | succ rem ih =>
    intro uncov cert h P hcard hsub hcov
    cases cert with
    | fail _ => simp [checkCert] at h
    | indep us =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hlen, hndB⟩, hall⟩, hpr⟩
      have hnd : us.Nodup := nodup_of_nodupB hndB
      have hex : ∀ u ∈ us.toFinset, ∃ p ∈ P, p.testBit u = true := by
        intro u hu
        have hm := List.mem_toFinset.mp hu
        have h1 := List.all_eq_true.mp hall u hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact hcov u h1.1 h1.2
      classical
      let f : Nat → Nat := fun u => if h : u ∈ us.toFinset then (hex u h).choose else 0
      have hf_mem : ∀ u ∈ us.toFinset, f u ∈ P := by
        intro u hu; simp only [f, hu, ↓reduceDIte]; exact (hex u hu).choose_spec.1
      have hf_bit : ∀ u ∈ us.toFinset, (f u).testBit u = true := by
        intro u hu; simp only [f, hu, ↓reduceDIte]; exact (hex u hu).choose_spec.2
      have hf_inj : Set.InjOn f (us.toFinset : Set Nat) := by
        intro a ha b hb heq
        have hp_in_P : f a ∈ P := hf_mem a ha
        have hp_pr : f a ∈ primes := hsub (f a) hp_in_P
        have hcnt := List.all_eq_true.mp hpr (f a) hp_pr
        simp only [decide_eq_true_eq] at hcnt
        have hba : (f a).testBit a = true := hf_bit a ha
        have hbb : (f a).testBit b = true := by rw [heq]; exact hf_bit b hb
        exact countP_le_one_unique hcnt (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hba hbb hnd
      have hle : us.toFinset.card ≤ P.card :=
        Finset.card_le_card_of_injOn f (fun u hu => hf_mem u hu) hf_inj
      rw [List.toFinset_card_of_nodup hnd, hlen] at hle
      omega
    | br u kids =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hu_lt, hu_bit⟩, _, hkids⟩
      obtain ⟨p, hpP, hpu⟩ := hcov u hu_lt hu_bit
      have hp_pr : p ∈ primes := hsub p hpP
      have hbb := List.all_eq_true.mp (List.all_eq_true.mp byBit_ok u (List.mem_range.mpr hu_lt)) p hp_pr
      simp only [Bool.or_eq_true, Bool.not_eq_true', hpu, Bool.true_eq_false, false_or, List.contains_iff_mem] at hbb
      obtain ⟨k, hk⟩ := checkKids_mem hkids hbb
      refine ih (uncov &&& (M64 ^^^ p)) k hk (P.erase p) ?_ ?_ ?_
      · have := Finset.card_erase_lt_of_mem hpP; omega
      · intro q hq; exact hsub q (Finset.mem_of_mem_erase hq)
      · intro v hv hvb
        rw [testBit_remBit uncov p v hv, Bool.and_eq_true, Bool.not_eq_true'] at hvb
        obtain ⟨q, hqP, hqv⟩ := hcov v hv hvb.1
        have hqp : q ≠ p := fun hqp => by subst hqp; rw [hqv] at hvb; exact Bool.noConfusion hvb.2
        exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hqP⟩, hqv⟩

def cert : Cert := .br 8 [.br 15 [.br 17 [.br 35 [.indep [45,57,27,32,53,60,2,38,50,63]]]]]

set_option maxRecDepth 100000 in
lemma cert_ok : checkCert 13 T cert = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_6974.Helpers

theorem PEqualNP.Outside.L_lib_6974 : (¬ (
let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((216436718 : Nat) + (3672455257 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  dsimp only at h
  rcases h with ⟨cover, hcard, hcov⟩
  have hpick : ∀ c ∈ cover, ∃ p ∈ PEqualNP.Outside.L_lib_6974.Helpers.primes, ∀ u < 64,
      (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if u.testBit i.val then 1 else 0)) → p.testBit u = true := by
    intro c hc
    obtain ⟨k, hk_lt, hk_eq⟩ := PEqualNP.Outside.L_lib_6974.Helpers.cube_enc c
    have hsubT : (PEqualNP.Outside.L_lib_6974.Helpers.cMask k &&& PEqualNP.Outside.L_lib_6974.Helpers.T) = PEqualNP.Outside.L_lib_6974.Helpers.cMask k := by
      apply Nat.eq_of_testBit_eq
      intro u
      rw [Nat.testBit_land]
      cases hm : (PEqualNP.Outside.L_lib_6974.Helpers.cMask k).testBit u
      · simp
      · simp only [Bool.true_and]
        have hu : u < 64 := by
          by_contra hge
          have h0 : (PEqualNP.Outside.L_lib_6974.Helpers.cMask k).testBit u = false := by
            unfold PEqualNP.Outside.L_lib_6974.Helpers.cMask; rw [PEqualNP.Outside.L_lib_6974.Helpers.testBit_mkMask]; simp [hge]
          rw [h0] at hm; exact Bool.noConfusion hm
        rw [PEqualNP.Outside.L_lib_6974.Helpers.testBit_cMask k u hu] at hm
        have h1 := (hcov (PEqualNP.Outside.L_lib_6974.Helpers.ofCode u)).mpr ⟨c, hc, fun i => by
          have hi := List.all_eq_true.mp hm i (List.mem_finRange i)
          simp only [Bool.or_eq_true, beq_iff_eq, ← hk_eq i] at hi
          rcases hi with h2 | hbit
          · left; exact Fin.ext h2
          · right; apply Fin.ext
            unfold PEqualNP.Outside.L_lib_6974.Helpers.ofCode
            cases hb : u.testBit i.val <;> simp [hb] at hbit ⊢ <;> exact hbit⟩
        change PEqualNP.Outside.L_lib_6974.Helpers.T.testBit (PEqualNP.Outside.L_lib_6974.Helpers.code (PEqualNP.Outside.L_lib_6974.Helpers.ofCode u)) = true at h1
        rwa [PEqualNP.Outside.L_lib_6974.Helpers.code_ofCode u hu] at h1
    have hvp := List.all_eq_true.mp PEqualNP.Outside.L_lib_6974.Helpers.valid_to_prime k (List.mem_range.mpr hk_lt)
    simp only [hsubT, beq_self_eq_true, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hvp
    obtain ⟨p, hp_pr, hsubP⟩ := hvp
    refine ⟨p, hp_pr, fun u hu hcu => ?_⟩
    apply PEqualNP.Outside.L_lib_6974.Helpers.land_eq_implies_bit hsubP u
    rw [PEqualNP.Outside.L_lib_6974.Helpers.testBit_cMask k u hu]
    unfold PEqualNP.Outside.L_lib_6974.Helpers.cMatch
    rw [List.all_eq_true]
    intro i _
    simp only [Bool.or_eq_true, beq_iff_eq, ← hk_eq i]
    rcases hcu i with h2 | hbit
    · left; rw [h2]; rfl
    · right; rw [hbit]; cases u.testBit i.val <;> rfl
  classical
  let pick : (Fin 6 → Fin 3) → Nat := fun c => if h : c ∈ cover then (hpick c h).choose else 0
  let P : Finset Nat := cover.image pick
  refine PEqualNP.Outside.L_lib_6974.Helpers.checkCert_sound 13 PEqualNP.Outside.L_lib_6974.Helpers.T PEqualNP.Outside.L_lib_6974.Helpers.cert PEqualNP.Outside.L_lib_6974.Helpers.cert_ok P ?_ ?_ ?_
  · exact Finset.card_image_le.trans hcard
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    simp only [pick, hc, ↓reduceDIte]
    exact (hpick c hc).choose_spec.1
  · intro u hu hTu
    have hTu' : ((216436718 : Nat) + (3672455257 : Nat) * 4294967296).testBit (∑ i : Fin 6, if PEqualNP.Outside.L_lib_6974.Helpers.ofCode u i then 2 ^ (i : Nat) else 0) = true := by
      change PEqualNP.Outside.L_lib_6974.Helpers.T.testBit (PEqualNP.Outside.L_lib_6974.Helpers.code (PEqualNP.Outside.L_lib_6974.Helpers.ofCode u)) = true
      rwa [PEqualNP.Outside.L_lib_6974.Helpers.code_ofCode u hu]
    have hx := (hcov (PEqualNP.Outside.L_lib_6974.Helpers.ofCode u)).mp hTu'
    obtain ⟨c, hc, hcu⟩ := hx
    refine ⟨pick c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    simp only [pick, hc, ↓reduceDIte]
    exact (hpick c hc).choose_spec.2 u hu hcu
