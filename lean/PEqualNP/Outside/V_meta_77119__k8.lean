import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77119__k8.Budget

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

end PEqualNP.Outside.V_meta_77119__k8.Budget

namespace PEqualNP.Outside.V_meta_77119__k8.Budget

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

end PEqualNP.Outside.V_meta_77119__k8.Budget

namespace PEqualNP.Outside.V_meta_77119__k8.FirstBinary

open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_77119__k8.Budget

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

end PEqualNP.Outside.V_meta_77119__k8.FirstBinary

namespace PEqualNP.Outside.V_meta_77119__k8.CofactorZero

open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_77119__k8.FirstBinary

def fn (x : Fin 5 → Bool) : Bool :=
  (4159359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0, 2, 3, 5, 6, 7, 9, 11, 13, 14, 19, 21, 22, 24, 25, 31]

def witnesses : Fin 5 → Fin 5 → Fin 8 → ℕ × ℕ := ![
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(21, 22), (5, 7), (6, 7), (5, 7), (5, 7), (6, 7), (5, 7), (21, 22)], ![(11, 14), (3, 7), (6, 7), (3, 7), (3, 7), (6, 7), (3, 7), (11, 14)], ![(6, 7), (3, 11), (2, 11), (3, 11), (3, 11), (2, 11), (3, 11), (6, 7)], ![(6, 7), (9, 24), (6, 22), (6, 7), (6, 7), (6, 22), (9, 24), (6, 7)]],
  ![![(21, 22), (5, 7), (5, 7), (6, 7), (6, 7), (5, 7), (5, 7), (21, 22)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(11, 13), (3, 7), (5, 7), (3, 7), (3, 7), (5, 7), (3, 7), (11, 13)], ![(5, 7), (3, 11), (21, 31), (3, 11), (3, 11), (21, 31), (3, 11), (5, 7)], ![(5, 7), (6, 22), (13, 31), (5, 7), (5, 7), (13, 31), (6, 22), (5, 7)]],
  ![![(11, 14), (3, 7), (3, 7), (6, 7), (6, 7), (3, 7), (3, 7), (11, 14)], ![(11, 13), (3, 7), (3, 7), (5, 7), (5, 7), (3, 7), (3, 7), (11, 13)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(3, 7), (21, 25), (3, 11), (3, 7), (3, 7), (3, 11), (21, 25), (3, 7)], ![(3, 7), (6, 22), (9, 25), (3, 7), (3, 7), (9, 25), (6, 22), (3, 7)]],
  ![![(6, 7), (3, 11), (3, 11), (2, 11), (2, 11), (3, 11), (3, 11), (6, 7)], ![(5, 7), (3, 11), (3, 11), (21, 31), (21, 31), (3, 11), (3, 11), (5, 7)], ![(3, 7), (21, 25), (3, 7), (3, 11), (3, 11), (3, 7), (21, 25), (3, 7)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(3, 11), (11, 19), (0, 24), (0, 24), (0, 24), (0, 24), (11, 19), (3, 11)]],
  ![![(6, 7), (9, 24), (6, 7), (6, 22), (6, 22), (6, 7), (9, 24), (6, 7)], ![(5, 7), (6, 22), (5, 7), (13, 31), (13, 31), (5, 7), (6, 22), (5, 7)], ![(3, 7), (6, 22), (3, 7), (9, 25), (9, 25), (3, 7), (6, 22), (3, 7)], ![(3, 11), (11, 19), (0, 24), (0, 24), (0, 24), (0, 24), (11, 19), (3, 11)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]]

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

end PEqualNP.Outside.V_meta_77119__k8.CofactorZero

namespace PEqualNP.Outside.V_meta_77119__k8.CofactorOne

open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_77119__k8.FirstBinary

def fn (x : Fin 5 → Bool) : Bool :=
  (1005407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0, 1, 3, 4, 5, 9, 10, 11, 14, 16, 19, 20, 24, 31]

def witnesses : Fin 5 → Fin 5 → Fin 8 → ℕ × ℕ := ![
  ![![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(4, 5), (9, 11), (10, 11), (4, 5), (4, 5), (10, 11), (9, 11), (4, 5)], ![(11, 14), (1, 5), (0, 5), (0, 5), (0, 5), (0, 5), (1, 5), (11, 14)], ![(4, 5), (3, 11), (10, 11), (3, 11), (3, 11), (10, 11), (3, 11), (4, 5)], ![(4, 5), (9, 24), (4, 20), (4, 5), (4, 5), (4, 20), (9, 24), (4, 5)]],
  ![![(4, 5), (9, 11), (4, 5), (10, 11), (10, 11), (4, 5), (9, 11), (4, 5)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(1, 5), (3, 5), (1, 5), (9, 11), (9, 11), (1, 5), (3, 5), (1, 5)], ![(16, 24), (3, 11), (1, 11), (1, 11), (1, 11), (1, 11), (3, 11), (16, 24)], ![(4, 20), (10, 24), (4, 20), (9, 11), (9, 11), (4, 20), (10, 24), (4, 20)]],
  ![![(11, 14), (1, 5), (0, 5), (0, 5), (0, 5), (0, 5), (1, 5), (11, 14)], ![(1, 5), (3, 5), (9, 11), (1, 5), (1, 5), (9, 11), (3, 5), (1, 5)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(1, 5), (5, 9), (3, 11), (1, 5), (1, 5), (3, 11), (5, 9), (1, 5)], ![(1, 5), (4, 20), (0, 20), (0, 20), (0, 20), (0, 20), (4, 20), (1, 5)]],
  ![![(4, 5), (3, 11), (3, 11), (10, 11), (10, 11), (3, 11), (3, 11), (4, 5)], ![(16, 24), (3, 11), (1, 11), (1, 11), (1, 11), (1, 11), (3, 11), (16, 24)], ![(1, 5), (5, 9), (1, 5), (3, 11), (3, 11), (1, 5), (5, 9), (1, 5)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ![(3, 11), (11, 19), (0, 24), (0, 24), (0, 24), (0, 24), (11, 19), (3, 11)]],
  ![![(4, 5), (9, 24), (4, 5), (4, 20), (4, 20), (4, 5), (9, 24), (4, 5)], ![(4, 20), (10, 24), (9, 11), (4, 20), (4, 20), (9, 11), (10, 24), (4, 20)], ![(1, 5), (4, 20), (0, 20), (0, 20), (0, 20), (0, 20), (4, 20), (1, 5)], ![(3, 11), (11, 19), (0, 24), (0, 24), (0, 24), (0, 24), (11, 19), (3, 11)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]]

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

end PEqualNP.Outside.V_meta_77119__k8.CofactorOne

namespace PEqualNP.Outside.V_meta_77119__k8.Restrict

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

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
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
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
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
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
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
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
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
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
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
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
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
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_77119__k8.Restrict

namespace PEqualNP.Outside.V_meta_77119__k8.Relabel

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
    rw [he, hw, PEqualNP.Outside.V_meta_77119__k8.Restrict.getD_snoc_eq, PEqualNP.Outside.V_meta_77119__k8.Restrict.getD_snoc_eq]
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

end PEqualNP.Outside.V_meta_77119__k8.Relabel

namespace PEqualNP.Outside.V_meta_77119__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_77119__k8.Budget PEqualNP.Outside.V_meta_77119__k8.FirstBinary

theorem essential_from_rows (f : (Fin 5 → Bool) → Bool) (w : Fin 5 → ℕ × ℕ)
    (h : ∀ k : Fin 5, let r := (w k).1; let t := (w k).2;
      r < 32 ∧ t < 32 ∧ rowFun 5 f r ≠ rowFun 5 f t ∧
        ∀ i : Fin 5, i ≠ k → r.testBit i = t.testBit i) :
    CareEssential 5 (rowFun 5 f) (· < 32) := by
  intro k hk
  let K : Fin 5 := ⟨k, hk⟩
  obtain ⟨hr, ht, hd, hb⟩ := h K
  exact ⟨(w K).1, (w K).2, hr, ht, hd, fun i hi hne ↦
    hb ⟨i, hi⟩ (fun e ↦ hne (congrArg Fin.val e))⟩

theorem hard_cofactor (f : (Fin 5 → Bool) → Bool) (he : CareEssential 5 (rowFun 5 f) (· < 32))
    (hfactor : NoFactor 5 (rowFun 5 f) (· < 32)) (hlo : rowFun 5 f 0 = true)
    (hhi : rowFun 5 f 31 = false) :
    ∀ t, HasCircuitSize 5 f t → 6 ≤ t := by
  rintro t ⟨C, hf, hsize, hev⟩
  by_contra! hs
  have small : C.gates.length ≤ 5 := by
    change C.gates.length ≤ t at hsize
    omega
  have hv := valid_ofCirc 5 5 (rowFun 5 f) (· < 32) C hf small (fun _ _ ↦ hev _)
  obtain ⟨M, hm, hn, _⟩ := exists_nf2 ⟨_, hv⟩
  have hfall : CareDecrease 5 (rowFun 5 f) (· < 32) := by
    refine ⟨0, 31, by decide, by decide, hlo, hhi, ?_⟩
    intro i hi h
    simp at h
  obtain ⟨j, hj, hop⟩ := need_not hm hfall
  have hjmem : j ∈ notGates 5 M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hop⟩
  have hnot : 1 ≤ (notGates 5 M).card := by
    exact Finset.card_pos.mpr ⟨j, hjmem⟩
  have hnd := (tight_normalForm hm hn he (cap := 1) (by decide) hnot).2.2
  exact no_factor hm hn he (by decide) hnd hfactor

theorem cofactor_zero_lower : ∀ t, HasCircuitSize 5 PEqualNP.Outside.V_meta_77119__k8.CofactorZero.fn t → 6 ≤ t := by
  have he := essential_from_rows PEqualNP.Outside.V_meta_77119__k8.CofactorZero.fn ![(6, 7), (5, 7), (3, 7), (3, 11), (6, 22)]
    (by decide +kernel)
  have hb : ∀ r ∈ PEqualNP.Outside.V_meta_77119__k8.CofactorZero.rows, r < 32 := by decide
  exact hard_cofactor _ he (PEqualNP.Outside.V_meta_77119__k8.CofactorZero.noFactor.mono hb) (by decide) (by decide)

theorem cofactor_one_lower : ∀ t, HasCircuitSize 5 PEqualNP.Outside.V_meta_77119__k8.CofactorOne.fn t → 6 ≤ t := by
  have he := essential_from_rows PEqualNP.Outside.V_meta_77119__k8.CofactorOne.fn ![(4, 5), (9, 11), (1, 5), (3, 11), (4, 20)]
    (by decide +kernel)
  have hb : ∀ r ∈ PEqualNP.Outside.V_meta_77119__k8.CofactorOne.rows, r < 32 := by decide
  exact hard_cofactor _ he (PEqualNP.Outside.V_meta_77119__k8.CofactorOne.noFactor.mono hb) (by decide) (by decide)

def fn : (Fin 6 → Bool) → Bool :=
  fun x ↦ (4395217410047 : ℕ).testBit (tableIndex x)

def wiring : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def arranged (x : Fin 6 → Bool) : Bool := fn (x ∘ wiring)

theorem depends_on_last :
    ∃ x : Fin 6 → Bool, arranged (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ arranged x :=
  ⟨fun i ↦ decide (i.val = 0 ∨ i.val = 2), by decide +kernel⟩

theorem cofactors_nonconstant : ∀ b, ∃ y y' : Fin 5 → Bool,
    arranged (Fin.snoc y b) ≠ arranged (Fin.snoc y' b) := by
  intro b
  cases b <;> exact ⟨fun _ ↦ false, fun _ ↦ true, by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem cofactor_zero_eq : (fun y : Fin 5 → Bool ↦ arranged (Fin.snoc y false)) =
    PEqualNP.Outside.V_meta_77119__k8.CofactorZero.fn :=
  funext (show ∀ y : Fin 5 → Bool, arranged (Fin.snoc y false) = PEqualNP.Outside.V_meta_77119__k8.CofactorZero.fn y
    from by decide +kernel)

set_option maxRecDepth 8192 in
theorem cofactor_one_eq : (fun y : Fin 5 → Bool ↦ arranged (Fin.snoc y true)) =
    PEqualNP.Outside.V_meta_77119__k8.CofactorOne.fn :=
  funext (show ∀ y : Fin 5 → Bool, arranged (Fin.snoc y true) = PEqualNP.Outside.V_meta_77119__k8.CofactorOne.fn y
    from by decide +kernel)

theorem lower : ∀ t : ℕ, HasCircuitSize 6
    (fun x : Fin 6 → Bool => (4395217410047 : ℕ).testBit (tableIndex x)) t → 8 ≤ t := by
  intro t h
  have har : HasCircuitSize 6 arranged t := Relabel.relabel_size wiring fn t h
  obtain ⟨b, s, hs, hcut⟩ :=
    PEqualNP.Outside.V_meta_77119__k8.Restrict.gate_elim_two 5 arranged t depends_on_last cofactors_nonconstant har
  have hl : 6 ≤ s := by
    cases b
    · rw [cofactor_zero_eq] at hcut
      exact cofactor_zero_lower s hcut
    · rw [cofactor_one_eq] at hcut
      exact cofactor_one_lower s hcut
  omega

end PEqualNP.Outside.V_meta_77119__k8

namespace PEqualNP.Outside.V_meta_77119__k8

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def upperWitness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.and, [7, 3]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.and, [4, 9]⟩,
   ⟨.or, [8, 10]⟩,
   ⟨.and, [6, 11]⟩,
   ⟨.not, [12]⟩], 13⟩

theorem upper :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395217410047 : ℕ).testBit (tableIndex x)) 8 := by
  refine ⟨upperWitness, ?_, by decide, by decide +kernel⟩
  simp [upperWitness, FanInTwo]

end PEqualNP.Outside.V_meta_77119__k8

theorem PEqualNP.Outside.V_meta_77119__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395217410047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395217410047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_77119__k8.upper, PEqualNP.Outside.V_meta_77119__k8.lower⟩
