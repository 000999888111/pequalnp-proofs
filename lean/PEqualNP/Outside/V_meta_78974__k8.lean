import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78974__k8

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def upperWitness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [9, 2]⟩,
   ⟨.or, [10, 4]⟩,
   ⟨.or, [11, 5]⟩,
   ⟨.and, [8, 12]⟩], 13⟩

theorem upper :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020425657811072 : ℕ).testBit (tableIndex x)) 8 := by
  refine ⟨upperWitness, ?_, by decide, by decide +kernel⟩
  simp [upperWitness, FanInTwo]

end PEqualNP.Outside.V_meta_78974__k8

namespace PEqualNP.Outside.V_meta_78974__k8.Budget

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

end PEqualNP.Outside.V_meta_78974__k8.Budget

namespace PEqualNP.Outside.V_meta_78974__k8.Budget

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

end PEqualNP.Outside.V_meta_78974__k8.Budget

namespace PEqualNP.Outside.V_meta_78974__k8.FirstBinary

open PEqualNP.Library.LRAT.LinkN PEqualNP.Outside.V_meta_78974__k8.Budget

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

end PEqualNP.Outside.V_meta_78974__k8.FirstBinary

namespace PEqualNP.Outside.V_meta_78974__k8.Restrict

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

end PEqualNP.Outside.V_meta_78974__k8.Restrict

namespace PEqualNP.Outside.V_meta_78974__k8.Relabel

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
    rw [he, hw, PEqualNP.Outside.V_meta_78974__k8.Restrict.getD_snoc_eq, PEqualNP.Outside.V_meta_78974__k8.Restrict.getD_snoc_eq]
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

end PEqualNP.Outside.V_meta_78974__k8.Relabel

namespace PEqualNP.Outside.V_meta_78974__k8.Support

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
open PEqualNP.Outside.V_meta_78974__k8.Budget PEqualNP.Outside.V_meta_78974__k8.FirstBinary

theorem essential_from_rows {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → ℕ × ℕ)
    (h : ∀ k : Fin n, let r := (w k).1; let t := (w k).2;
      r < 2 ^ n ∧ t < 2 ^ n ∧ rowFun n f r ≠ rowFun n f t ∧
        ∀ i : Fin n, i ≠ k → r.testBit i = t.testBit i) :
    CareEssential n (rowFun n f) (· < 2 ^ n) := by
  intro k hk
  let pin : Fin n := ⟨k, hk⟩
  obtain ⟨hr, ht, hd, hb⟩ := h pin
  exact ⟨(w pin).1, (w pin).2, hr, ht, hd, fun i hi hne ↦
    hb ⟨i, hi⟩ (fun e ↦ hne (congrArg Fin.val e))⟩

theorem decrease_from_rows {n : ℕ} (f : (Fin n → Bool) → Bool) (r t : ℕ)
    (hr : r < 2 ^ n) (ht : t < 2 ^ n) (htrue : rowFun n f r = true)
    (hfalse : rowFun n f t = false)
    (hbits : ∀ i : Fin n, r.testBit i = true → t.testBit i = true) :
    CareDecrease n (rowFun n f) (· < 2 ^ n) :=
  ⟨r, t, hr, ht, htrue, hfalse, fun i hi ↦ hbits ⟨i, hi⟩⟩

def factor_pair {n : ℕ} (w : Array (ℕ × ℕ)) (i j : Fin n)
    (op : Fin 2) (negI negJ : Bool) : ℕ × ℕ :=
  w[((i.val * n + j.val) * 2 + op.val) * 4 + negI.toNat * 2 + negJ.toNat]?.getD (0, 0)

theorem no_factor_from_pairs {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Array (ℕ × ℕ))
    (h : ∀ i j : Fin n, i ≠ j → ∀ (op : Fin 2) (negI negJ : Bool),
      let r := (factor_pair w i j op negI negJ).1
      let t := (factor_pair w i j op negI negJ).2
      r < 2 ^ n ∧ t < 2 ^ n ∧ rowFun n f r ≠ rowFun n f t ∧
        (∀ k : Fin n, k ≠ i → k ≠ j → r.testBit k = t.testBit k) ∧
        gfun op.val (signed negI r i.val) (signed negJ r j.val) =
          gfun op.val (signed negI t i.val) (signed negJ t j.val)) :
    NoFactor n (rowFun n f) (· < 2 ^ n) := by
  intro i j hi hj hne negI negJ op hop
  let a : Fin n := ⟨i, hi⟩
  let b : Fin n := ⟨j, hj⟩
  let o : Fin 2 := ⟨op, hop⟩
  obtain ⟨hr, ht, hd, hb, hg⟩ := h a b (fun e ↦ hne (congrArg Fin.val e)) o negI negJ
  refine ⟨(factor_pair w a b o negI negJ).1, (factor_pair w a b o negI negJ).2,
    hr, ht, hd, ?_, hg⟩
  intro k hk hki hkj
  exact hb ⟨k, hk⟩ (fun e ↦ hki (congrArg Fin.val e)) (fun e ↦ hkj (congrArg Fin.val e))

private theorem no_model_lower {n s : ℕ} (f : (Fin n → Bool) → Bool)
    (h : ∀ M, Valid n s (rowFun n f) (· < 2 ^ n) M → NF n s M → False) :
    ∀ t, HasCircuitSize n f t → s + 1 ≤ t := by
  rintro t ⟨C, hf, hsize, hev⟩
  by_contra! hlow
  have hsmall : C.gates.length ≤ s := by
    change C.gates.length ≤ t at hsize
    omega
  have hv := valid_ofCirc n s (rowFun n f) (· < 2 ^ n) C hf hsmall (fun _ _ ↦ hev _)
  obtain ⟨M, hm, hn, _⟩ := exists_nf2 ⟨_, hv⟩
  exact h M hm hn

private theorem count_required_nots {n s cap : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}
    (hv : Valid n s g R M) (hc : cap ≤ 1) (hd : cap = 1 → CareDecrease n g R) :
    cap ≤ (notGates s M).card := by
  by_cases h : cap = 0
  · simp [h]
  · have h1 : cap = 1 := by omega
    obtain ⟨j, hj, hop⟩ := need_not hv (hd h1)
    have hm : j ∈ notGates s M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hop⟩
    rw [h1]
    exact Finset.card_pos.mpr ⟨j, hm⟩

theorem count_lower {n s cap : ℕ} (f : (Fin n → Bool) → Bool)
    (he : CareEssential n (rowFun n f) (· < 2 ^ n)) (hc : cap ≤ 1)
    (hd : cap = 1 → CareDecrease n (rowFun n f) (· < 2 ^ n)) (hs : s + 1 < n + cap) :
    ∀ t, HasCircuitSize n f t → s + 1 ≤ t := by
  apply no_model_lower f
  intro M hm hn
  have hnot := count_required_nots hm hc hd
  have hcount := count_bound hm hn he
  have hlive : liveGates n s M ⊆ Finset.range s := Finset.filter_subset _ _
  have hcard := Finset.card_le_card hlive
  rw [Finset.card_range] at hcard
  omega

theorem tight_lower {n s cap : ℕ} (f : (Fin n → Bool) → Bool)
    (he : CareEssential n (rowFun n f) (· < 2 ^ n)) (hc : cap ≤ 1)
    (hd : cap = 1 → CareDecrease n (rowFun n f) (· < 2 ^ n)) (hs : s + 1 = n + cap)
    (hn : 2 ≤ n) (hf : NoFactor n (rowFun n f) (· < 2 ^ n)) :
    ∀ t, HasCircuitSize n f t → s + 1 ≤ t := by
  apply no_model_lower f
  intro M hm hnf
  have hnot := count_required_nots hm hc hd
  have hdistinct := (tight_normalForm hm hnf he hs hnot).2.2
  exact no_factor hm hnf he hn hdistinct hf

theorem split_lower {n k : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (wiring : Fin (n + 1) → Fin (n + 1)) (zero one : (Fin n → Bool) → Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool,
      f (Function.update x (Fin.last n) (!x (Fin.last n)) ∘ wiring) ≠ f (x ∘ wiring))
    (hnc : ∀ b, ∃ y y' : Fin n → Bool, f (Fin.snoc y b ∘ wiring) ≠ f (Fin.snoc y' b ∘ wiring))
    (hzero : (fun y ↦ f (Fin.snoc y false ∘ wiring)) = zero)
    (hone : (fun y ↦ f (Fin.snoc y true ∘ wiring)) = one)
    (zero_lower : ∀ t, HasCircuitSize n zero t → k ≤ t)
    (one_lower : ∀ t, HasCircuitSize n one t → k ≤ t) :
    ∀ t, HasCircuitSize (n + 1) f t → k + 2 ≤ t := by
  intro t h
  have hnew := PEqualNP.Outside.V_meta_78974__k8.Relabel.relabel_size wiring f t h
  obtain ⟨b, u, hu, hcut⟩ := PEqualNP.Outside.V_meta_78974__k8.Restrict.gate_elim_two n _ t hdep hnc hnew
  have hl : k ≤ u := by
    cases b
    · rw [hzero] at hcut
      exact zero_lower u hcut
    · rw [hone] at hcut
      exact one_lower u hcut
  omega

end PEqualNP.Outside.V_meta_78974__k8.Support

namespace PEqualNP.Outside.V_meta_78974__k8.Replay.N4S4F61160

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def fn (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw_0 : List Nat := [
36116792321511425,
36204796222388230,
36292800123265035,
36345456439066640,
36028977491476499,
36451207144800256,
36521610265493529,
36574412606013440,
36627214946533376,
36028797018964003,
36028797169958912,
36715218692210725,
36785621968093224,
36028797018964012,
36820445390962688,
36028797018964014,
36028797018963968,
36891226649133056,
36961629769826354,
37013959437563958,
36029304068374585,
37137637571682304,
37208040419756096,
36028797312706628,
36029415792050176,
36029432674123849,
37383395344539723,
37453764424267854,
36028797018963968,
36028797018963968,
36028797019131904,
36029527515895808,
37577657075892224,
36028797392257024,
36028797018963968,
37648059819282432,
37683261371056128,
36028797018963968,
36028797018963968,
37736064097452032,
37788016038641762,
37876870339047525,
36029724732119146,
36029742368948224,
36029750501703680,
36028797493149696,
38088079701151744,
36028797019207798,
38157452033654784,
36028797018964090,
38264087502905467,
36029896530591744,
36029922845919232,
36028797018963968,
36028797018963968,
38350965576826880,
36028797018964101,
38440095304658944,
38491703648190602,
36030016789964800,
36028797018963968,
36028797018963968,
38544479623315456,
36028797631629456,
36028797018963968,
36030059739348992,
36028797018964116,
36028797018963968,
38668904825880576,
38721707154126848,
38809711688341658,
38878731833770143,
38896323344203776,
36028797715556516,
38984284274767872,
36030275205288105,
39091323449376768,
36030318175584431,
39177798320914610,
39232130412183552,
39265759251136695,
39300944399171584,
39353720969887931,
36030429106536448,
36030454876733631,
36028797018963968,
36028797018963968,
39441681111580672,
39496142114783232,
36028797018963968,
39548943625236480,
36028797019375616,
39600011633229824,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797883410636,
36028797018963968,
36030584593580032,
36028797018963968,
36028797018963968,
36028797018963968,
39742553037209600,
39793525725855956,
39863894487253207,
36028797937516544,
36028797945905372,
36028797958944990,
36028797971534049,
40075000769675492,
36028797996712167,
36028797018963968,
36028797018963968,
40198146101827818,
36028798021890048,
36028797018963968,
36028798030282752,
36028797018963968,
40286106041712640,
40356475813994739,
40446584244650231,
36028797019480064,
40514804460810493,
36031022894680320,
40675394386929924,
40690726320734208,
36028798139387904,
36031117429571852,
40813871623600128,
36028797018964241,
36028797018963968,
36031150661042176,
40904203375214867,
40937016925925376,
36031210791157760,
36028797018963968,
36028797018963968,
36031246342084890,
36028797018963968,
36028797018963968,
41060162227666944,
41130532184588575,
41203417792190464,
36031339640207360,
36028797018964265,
36028798273061162,
41324045018333484,
36028797019582464,
41432227934470447,
41502631054541108,
41590634956048696,
41623113510682624,
36031555730145599,
41731439846228290,
36028798386972672,
36028797018963968,
36028797018963968,
36028797019633664,
41816626227577160,
36031640287989760,
36031648877248512,
36028798424740173,
36028797018963968,
36028797018963968,
41974957316145152,
36028797019658240,
42010140274065408,
36028797018963968,
36028797018963968,
42083456800958464,
36031760546398208,
42189061482010970,
42259464601993567,
36028797019691008,
42312265453535232,
36031880805482854,
42400270843379712,
36028797019709803,
42485129298014573,
42537907403849728,
36028798584201587,
36032028408000512,
36028797019736064,
42717083301826560,
36028797019744256,
42766605876199424,
36028797018964352,
36028797018963968,
36028797018963968,
36028797019752448,
36028798647146882,
36028797018963968,
36032157319168389,
36028797018963968,
36032172864061440,
36028797018963968,
36028797018963968,
36028797018963968,
42960118320463872,
36028797019775371,
43012894878597120,
36028797019779072,
36028797018963968,
36028798692491264,
36028797018963968,
43104300373409792,
36028798714288128,
36032294826059776,
43227505804443648,
36032329201745920,
36032346390003712,
43368313753759744,
36032404792351138,
36028798794019237,
43540662247573928,
43611031008537004,
43667525204803584,
43716582321267123,
36032578431484342,
36028797018963968,
36028797018963968,
36028797018963968,
36032612808905145,
36028798890534912,
43945282623111615,
43998057298010563,
36028797018963968,
36028797018963968,
36032707343417344,
36028798931566592,
36028797018963968,
36028797018963968,
36028797018963968,
36032722619072512,
44103610413351370,
44156386972428748,
36028798970266063,
36032819068047360,
44318753916102656,
36028799008033240,
44441961343484379,
44490640520574976,
44547564002869730,
36032971727176165,
36028797019963879,
44648968180728297,
44684152552817131,
36028799086755840,
36028797018963968,
44719336924905472,
36028797019980271,
36028799108745216,
44824890042193920,
36028797019992565,
36033126345998839,
36028797018963968,
36028797018963968,
36033162833285625,
45022787089203200,
36028797018964480,
36028797018964481,
36028797018963968,
45110790990069760,
45145990386155520,
36033283151118855,
36033317527642635,
36028799234635776,
45370250032613376,
36028797020056084,
45498008154978838,
45550808234776576,
45621213615096350,
45656412889546752,
45704501646066212,
45779620637784064,
36033573023733760,
36028797018964525,
36028797018963968,
45862829018935296,
36033615972270640,
36033641743227442,
46008428409127477,
46038750878237240,
36028797018963968,
36028797018963968,
46073937641078784,
36028797020138044,
36028799430689342,
46161896180547584,
36028797018964545,
46197080552636416,
36033790204844032,
36028799460048896,
46337820495856199,
46373002413081163,
46425778972422733,
46466048584581120,
36033908030046802,
36028797020187220,
36033942389785174,
36033970681593856,
46677257897564160,
36034002519326720,
36034030840510464,
36028799577489408,
36028797018964579,
36028797018963968,
46835667447054336,
46865586201821184,
46900767994413673,
46958872908267520,
36034139958280192,
36028797018963968,
36028797018963968,
47011672639930368,
36034174318019185,
36028797020250739,
36034200087822336,
36028797018964598,
47152478847762432,
36028797018963968,
47222884612163584,
36028799700431485,
36028799708823552,
36034331635093504,
36034348822036480,
36034354706644992,
47428533575745536,
36028797018963968,
36028797020293120,
36028797018963968,
36034380476448768,
47481310133878784,
36028797018963968,
36028797020299264,
36028797018963968,
47516494505967616,
47534086692012032,
36028797018963968,
36028797018964623,
36034451951583888,
47680504896722944,
47750908016067223,
47803707558986395,
47850746042186398,
47944516599354017,
48032520500230822,
48120524401107627,
48208528301984432,
48296532202861237,
36028797020396218,
48384536102305792,
48472540004614847,
48560543905491652,
36028797020426953,
48607210040721408,
48683749365252812,
48771753267595984,
48859757168472789,
36035096512748250,
36028797018963968,
48959056840228864,
49035764968719072,
49082202173415424,
36028797018963968,
49141369649758208,
36035234018843370,
36028797018963968,
49246971189264384,
36028800183012080,
49363677217268467,
49440582914258944,
49493382052971259,
36035405901462270,
49634191496187904,
49680333391018758,
36035488579605257,
36028800290521088,
36028797018963968,
36028800294715392,
36028797018963968,
49803478693343232,
36028797018963968,
49845397572550656,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018964754,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
49873847435919360,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36035577782468608,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36035603566473216,
36028797018963968,
36028797018963968,
36028797018963968,
36028800345047040,
36028797018963968,
36028797020590080,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968,
36028797018963968]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw : List Nat := c_Kw_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_B1w_0 : List Nat := [
36169586063708161,
37049625072373760,
37929663657410620,
38808396773949550,
36116758637383840,
40780990469652742,
41625827917443072,
36151943680889152,
42611471607890286,
45211995444334968,
36033351899968012,
46237232324014090,
47041599973245510,
47222876013834868,
54555645382230654,
36037912051134464,
36996371844827190,
37013962719639875,
41676386957672763,
55365315562832969,
36038230096865280,
37137109349955646,
41711622869375297,
41711631458669643,
41641288484297802,
55400551512278093,
49900898494853120,
36038264465012736,
37348215607650378,
41711725948602689,
41570997049541713,
55488478120510547,
36038298824767488,
37453768732313680,
37471359611343171,
41641425923912001,
55646790648595545,
36038367535872000,
37594506254219352,
37928756482068803,
42521267154444655,
56263032669471870,
56315774880449299,
36038702778263552,
36035570724223094,
38192640743413880,
42626949119748465,
42626983478740101,
42591816286524551,
56526864008610954,
36038805849126912,
36035673853769865,
38526892332783757,
38790773594159479,
38896326630797739,
39001879755456939,
39019471949894059,
39107433094027693,
39195393814538667,
39283354757345707,
39371315691768235,
39406500072249771,
39512053410812333,
39582421957872043,
39617606338353579,
39705567289553323,
39951857915161003,
45336987584489999,
59079088580592925,
36040077805559808,
40145374069950697,
45301923471510029,
59888741564548395,
49832729864824832,
36040464570775552,
36035554408806658,
36035562994546947,
40655547658279174,
46287309228378693,
46216949072962897,
60011955645056338,
60082307234530070,
36040567666806784,
40972207065798936,
41236087454759495,
41253679779279485,
47237587922584179,
47096859022994816,
60839235212543362,
60839252396606227,
60891977419326279,
36040937252159488,
36036018491877683,
41587933741037879,
41658300091871869,
41693484468161149,
47167425336859251,
60997582167475595,
61050358738191182,
61103135308907347,
61138319697773396,
61684141401310038,
61719325790176119,
61754492999172985,
61754510187430727,
61807269578277755,
61807286762341192,
61824878981940092,
61877638368592767,
61877655552656204,
61912822757458816,
61912839941522254,
61965616520627074,
62018375903085447,
62018393087148884,
62053560287757192,
62053577471820630,
49785965522191242,
49909059326837778,
49926668726306076,
49979428121347359,
49979428125541404,
50014612522796320,
50120165668422946,
50120165672616996,
50155350065677608,
50331323507672362,
50718746746029105,
50701206116369738,
50736356137108550,
50736356141302857,
50736390505235789,
50771540534363208,
50771540538557515,
50771574902490447,
50824299925210186,
50824299929404492,
50806724931618128,
50824317121856849,
37106060718933068,
37035709154093897,
37035717744032586,
37000550552345418,
37000576321618765,
37035777873580879,
44701750470546255,
44736933755779133,
44754525958606905,
44772119235170361,
44842486893029431,
44860079087466551,
44877672364030007,
36040604263299129,
36038378382289400,
36040886773312010,
36038644800391692,
36038670578575887,
36040903961569808,
60861262275500563,
56285048656142336,
60859017027692544,
56302666603608064,
60876634975158272,
56302666612004864,
51757149927245188,
51757149931439235,
51809909318092167,
51809909322286212,
51809926510544264,
37915911162446980,
37915919751852931,
37951121304343427,
45862834967688067,
45880426083659885,
45915611546267757,
45968387018082411,
36041033969846381,
36038816687151671,
36041050070145592,
61125273986492985,
57129886121345024,
61703854492895232,
57165087664922624,
52566837350630837,
52566837354824881,
52602004555433397,
38866232806325427,
38866241395727278,
38831074204040110,
38831082793444273,
38866275756000177,
46584114788541361,
36041403517472927,
36039169038158425,
36041402421152346,
36039177640671836,
36041411023665757,
61864506753878622,
57323511828643840,
61897480200194048,
57323511837036544,
52813128060110270,
52865904635020739,
38831280362497216,
38831288951903167,
38866481914459071,
47006327312356287,
47129471544594593,
48202594914289823,
36028873381538057,
36044896968768191,
37100428148210369,
69001494226407424,
69001511406278656,
69001528586149888,
69001545766021120,
43561485607108668,
49310905344033404,
49346084262762557,
49363676465592381,
49715520203266109,
37001325846321415,
49733112389310238,
68086718595193095,
40662242098819394,
41709134207289659,
41572615231373894,
49821073319532318,
46270222898419979,
50102546539800576,
36036883507053483,
52642718364302114,
50190510758371328,
36036960837436340,
52853867546532647,
50278471734740992,
36037115485619139,
42703270686456626,
50471984443269120,
50014614288597682,
51122893779151641,
49915860827521553,
49863634007420936,
49792667300206597,
46151699931918344,
36044448983968326,
59858014564916062,
46197608187691066,
41735830654546496,
51763959922655232,
36032028370252666,
46237232350790526,
41698423895753288,
36044895898689854,
38812042443197317,
51985832671707142,
36032030141311873,
50830546309344136,
37087072166609220,
51967317820197706,
37056342428117309,
41696234298984448,
38002346952753476,
56210259512918652,
68088489790406664,
49797529763577864,
36032039358562888,
36030164387453874,
53286732195662785,
36169579664265481,
36177969824714526,
49995054749090582,
36136613419418389,
53392287934753571,
49909083382788363,
68081829841657856,
45218704205479936,
53497841142764306,
45359470801342467,
68081830907023360,
36083844656353280,
56215744609317646,
36032460613484918,
36160755597900798,
54113565411383296,
36044907462263315,
54896476683279366,
54201525452423168,
36033826467610949,
37999594969455627,
42611457738694656,
37951821448216944,
38834896722049183,
54395039719972919,
41661029470577218,
46276477318183494,
36029270129478474,
41625812937626652,
50780102716438848,
48154822478262586,
38940570097399966,
46287794873630720,
54623737898922673,
36029270142060859]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_B1w : List Nat := c_B1w_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def c_B1 : List (List Nat) := decodeF (unpack 11 c_B1w)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_S0_0 : List Nat := [
63812399294962458,
47301259210852995,
38884492971341341,
47753252740805284,
63777154060851310,
47886431403356682,
50704663927056158,
43167146997461649,
50020037529160462,
47586273874937384,
70850553609263900,
49996994555996831,
36034753192069051,
52554725899229978,
50108024254683136,
47283744972735405,
63760911224896289,
50014588885340801,
36036935056369192,
52713098409231131,
50196071084251136,
47442074647135158,
63760911224920870,
50014588935682697,
36037029566633512,
52977024170541851,
50284074964146176,
47530035577357252,
63760911224943403,
50014588986024590,
69934775503453736,
52589924336586752,
50035899896804133,
69002355812137123,
48083115229901474,
61716431289809325,
48945081015466364,
38866200227676583,
36085164199443040,
50353875190069412,
70850553612876457,
50040323742464801,
43653063694153891,
47902030782872365,
43581730729582366,
42656018958482095,
43511808645332413,
36082941910387281,
43406482117644452,
48051260914215064,
50154733037422471,
38903164905790384,
50352559245581087,
69002354721647273,
48083115229901474,
61804478119377325,
46517393722036595,
38913941976565919,
49472829542199882,
50384082735253925,
50143686398314375,
38903164939350960,
47907245385407263,
48190909259808594,
48100724604203682,
48120506139105969,
50372281806175021,
61804487769086635,
46814175366615424,
57109270289717409,
49490438910712571,
50401674929688999,
47779341337100399,
69935948913957682,
50384023513045660,
36034727514533767,
50084364297190192,
47980266879677109,
49140845669337831,
48156232767722157,
47117310713505803,
42505901320671860,
42703262096523630,
47990447570942771,
42643513176047991,
42668115155476490,
69935948913411455,
41171154002770739,
47061591388658295,
36210193739274971,
40268516081378103,
45301968620982795,
45236588460935412,
36044451165538308,
39775995536374419,
40731856040465687,
36099193223801527,
54395176721842438,
36103651912698266,
47622055265860371,
58953253711548687,
43120761607051957,
54451372073943043,
36101442180233967,
36103651907894074,
47622055265860375,
58953262301483279,
36028824479623865,
40697190360635400,
36101459389463279,
51781564084579131,
36036416762530683,
46235523941104433,
56193883666649197,
45344926886261254,
56475706637479038,
37791168547048002,
42591560143153521,
41171119634618658,
68106407169829495,
47641970444614290,
42608327722119699,
37988264633200743,
50068498667520786,
44079871287715989,
45271783583629317,
39833244724656954,
36169534520728855,
49260417597381049,
40761405407197449,
45338284701376516,
52642709773318414,
50214029469014810,
59094094715653051,
39892713731029217,
45231379810013709,
39487296239903468,
51740144630412166,
49260417595443974,
40743538343246089,
43426603461560344,
56296012306565908,
45828583203297412,
56210259114463339,
39828711016034833,
36157595636243735,
50595154525450343,
40767090856034313,
36259754642805140,
50630346915475721,
47046902605398393,
50453353615851632,
47241310026259071,
38006785618606090,
37771380346848119,
37915606753971323,
42527460503546393,
50401616737829756,
56295979405746287,
36064919946484229,
51634031871892289,
56207902462543872,
45670236265128059,
51935340746772589,
37988547648272496,
45133956456372326,
50718290004252779,
36032503004852753,
50145876858757927,
52836262240412592,
50110649524394787,
48174457438131117,
47640596718541618,
40801945792395795,
49646560903969426,
51652080599986289,
46626938779177554,
57390988846806198,
39768900142641348,
47062024275483541,
42068338516666709,
57232519566324345,
50668651801209009,
51810599290728817,
39557690771086145,
42608327705367433,
50612800034783467,
37915603051598971,
46224682374094850,
50332527533247641,
44050851035097532,
40691131150857265,
40662723151288368,
47639647451902764,
36120689137793555,
36846996929133202,
36085490625852464,
49792862645790720,
50511730157029150,
36157594520145204,
43180433162147853,
50771048937701385,
36044450095984907,
48211549123287700,
36190616410237451,
40768304931958792,
45375917169111568,
48295063327890103,
40655622781288975,
36029762822214007,
36319334506920753,
49842188268188692,
45784738377773186,
50823843112052845,
36143361012853524,
36085155601649664,
36174020656910336,
51724255840211993,
50401616737829755,
58953253711548527,
38111447370752221,
37893586377821312,
37850672827453957,
36120231579712270,
59481440183278393,
36036416762585463,
36249111854545713,
49806935252157459,
46224525828079765,
50876619670169709,
52146468304224519,
38006762046743426,
47640596717765495,
36157600086735379,
50815235637942284,
45271929612240905,
50870203442032648,
50317577703915523,
37850894571174292,
37915602380266619,
45357196574877698,
45266535132342272,
43618296323406039,
36031049154920453,
50101956480701236,
37988551708205995,
50511730160761511,
56718491114163508,
46339229928159891,
51616844810011822,
46219220318202068,
37893587049527405,
50900911989707269,
40690842361177367,
54384722755213326,
40690837990420750,
36101476519008270,
39828711430208336,
61802770475936273,
47962143174517422,
50057881558450606,
43406482147029425,
49508048280824572,
43558314568055209,
42473450209167536,
51781630528031570,
36035973336517499,
45415287034207026,
56634173755034751,
37967176336140816,
42591912330508657,
42615584659830891,
51799156219214740,
51728649973128063,
50985414172869443,
42527462035945585,
50580742422108993,
47062019823646109,
42068338516666709,
37893615264592505,
51711126598885751,
37988547650188153,
47633492868110996,
56718491114162447,
45406394261924419,
56634173755034751,
38164212280977936,
49839602751802135,
44007087094675867,
40690902503308331,
36312582877370395,
52063150463262983,
37899465173748607,
50084959788710001,
38903164993889195,
50057933112582948,
36193743838749105,
47609019463432871,
48082434433105927,
42103952402372955,
36124082819596967,
36081590757292663,
57338179251007652,
49472829540629254,
43512057753495973,
36164530137291519,
50895795700597164,
45516898394863807,
61910181617585280,
42774311036559477,
56370094037336963,
39956382335906348,
49998104161937937,
40033512252309933,
51052594814462477,
36044447914947372,
47633492868110996,
36120683580002575,
36031076862802756,
40726327511105538,
38024058453387313,
52554723074226551,
50103949354484524,
52695498877373357,
50458112361896745,
61681244166240946,
42139171141519944,
47976857727586987,
45133812056738562,
48117630003003499,
46259959500464982,
38831381094892437,
46488865925832707,
57531822133925042,
49472829540629254,
43512057753495973,
38899999866444543,
50842967371762500,
42948439232401612,
52041076903226826,
42304158046089590,
51710768131558264,
49986229564522858,
54468972816921365,
36442472911528364,
40690976557154571,
45342425027721247,
36176315300194568,
39954185143191326,
40767096355243293,
36442472924103075,
51122928107976971,
49915864174045970,
47639647450317582,
54451347408591379,
39883762181921180,
40768304240577037,
36734735040928582,
59289543225216039,
60383762253377544,
46146752127058733,
41100321376831774,
51158156772444741,
68084021347889727,
41751969065668608,
48434031314463420,
41576994178476353,
55275167451637765,
37000318621439306,
38024118569912782,
47046919794231670,
42703262098057844,
49402031282813686,
56669372027488627,
38938921442983942,
47997378029249200,
50057838596194982,
43406482117644721,
49525657650932476,
43471607776674219,
60328618581753863,
68997027447046458,
41606320223469568,
36117284084441598,
36997736680540482,
50137732898580851,
52889055928073136,
38396174991201076,
69020009023904909,
46516534416394905,
62035379944113592,
42932700882657647,
61084920592782218,
41841435245056568,
59958262430856020,
44781667572933083,
60204768874702172,
37212465336031493,
41571067113906495,
37471882279254294,
46181851949181245,
38938949591379977,
47962143190774444,
50057838596195138,
43406482117644721,
49525657650932476,
43577195226253739,
47082067629643783,
50137730895244677,
48174453180945328,
47064519185516847,
61788880815025612,
51203167850586479,
47188791810830710,
43576786165637424,
52554723073714335,
38803305385005876,
60765948349188930,
46166861420374537,
36031583656481342,
49331215845153522,
41658344092369215,
41661956533989429,
59965892440231993,
50198653414932804,
48174453097042870,
46499870503983898,
57320561290960052,
46552575722207404,
43401539645454501,
39111106098985708,
50913422040484680,
44676045703635423,
41606148398390354,
43583326686664780,
50278471319611550,
38903164972911556,
47087187617267919,
51369209696057509,
36032456994676900,
50049179922567988,
52625112944935075,
50057976066448163,
38843574365151665,
46594444822415948,
43401311048377527,
39427723215317158,
41667955301300649,
41571143077466436,
36119498541623391,
51249697923097450,
50110615154329426,
52695498877373357,
50058087760780070,
38921414255366577,
46488865927950922,
57390990156289202,
38706409116166776,
43506800712272293,
49651070616301575,
51687315323920497,
39484476834431141,
61315875990778758,
42050729146554708,
47237977122454135,
41577854958029630,
50278467954340269,
38903164880618436,
44236376830525495,
57563414461938500,
46374422388768932,
43524429157767329,
36031563217641792,
50121541540528940,
55809917119437743,
51420476527542786,
41577856966760876,
46444745559714424,
50790106462864563,
44535265197971637,
41641306992272463,
68088480728311813,
40662724271970304,
43180187407369046,
36239904386095982,
51897888822425863,
42646604458218366,
56281966002671616,
37973929920567839,
42591809251293553,
42470750197350406,
52642709772761464,
50425135699436324,
51794648868512123,
45430688130646612,
42556490733655168,
36137520333564020,
47203006170059633,
37034336106216007,
48905241243943234,
60994891430539641,
44672033521056016,
41570989797581906,
50021305564237829,
36044451207484195,
43180187537930899,
36088926591815689,
38815947326237530,
69003987371211180,
52695498982252544,
39709226880539420,
38936941613653196,
42527907184446040,
47200326583122711,
52713103780577280,
50455346486817573,
52695498877373106,
46712658315718969,
61859318001431738,
47901592717623674,
41751963654999891,
38184922603309787,
37915851505515653,
45606593496309762,
61822169118366590,
39029839212419663,
55366667467074375,
44552891790948825,
41606038063535443,
37265207499811290,
46216941836321087,
36119518632884490,
46150313002033466,
40801261639610859,
46131696396022645,
68088746927067451,
46325946027151360,
47606786073598612,
40732637724696583,
36104113603767057,
54518401512001798,
43457246874665006,
36099165801828355,
36174047478831793,
37928798277106550,
47201204570962723,
48174453147383808,
47637709925350193,
45375921541837071,
50777776540138320,
47096937460676875,
42884838718675252,
59305300511380360,
36101425085886915,
54694428635345160,
41401296168198562,
38024167492832644,
45325090531007026,
50156250159131148,
36034252296088967,
51477067006016168,
58958701927900179,
50773363137214868,
45211989065838859,
36101427806358194,
37928821853293432,
51183515132474139,
50401615682464641,
47167328186124399,
47996870711290165,
59094095386418975,
36477622884526778,
49916394493497607,
36568701453488132,
49965502487903260,
51203202254864386,
36064053839524214,
51182467211122796,
52642709773736095,
50462673671660324,
47132315663100594,
43025644974256441,
51794648868512656,
47999147293131348,
58958701927900959,
47613418421123731,
49806949042094087,
50773363136695160,
59094079268174091,
36108186977585843,
40787899393820934,
40691131150856192,
36101476661614640,
50158088623872891,
37035237373995799,
50251447157129851,
52695498965472190,
48003631010911028,
54895266638372639,
39663304049707466,
51054264177613660,
47893198296961631,
55644819246180179,
44871810324495035,
46217071767879006,
40825572230837109,
57246531699286810,
45606635794455127,
54574689151600749,
36583279173882278,
40690950787371271,
38024376280963114,
47201202501554808,
52713103780577280,
50425135699477292,
52146681651902843,
47999181699015260,
54895266638372639,
47615900682066580,
42491642050435079,
46259797976918777,
42608327695522969,
44075410283055874,
51738619170144261,
46307618256467280,
46181724161841152,
46274435322998793,
37089294499232066,
47885938056110400,
41751963654999891,
36121705789905781,
41698423892994364,
36044895898689854,
48328461009955480,
41629910577457467,
36068964895416898,
38829639921265433,
50161252906828411,
69019943115768755,
47642434323237529,
40801945792395795,
45611093707471506,
57267717095013246,
44552891789891765,
46287327760368979,
51761159183924095,
36120684880325421,
49750770853728261,
40767839285049609,
36523628810004913,
36028848593789825,
50511730160761489,
54895266638372148,
36028824701381065,
50809465779583874,
46504259977480018,
43577354212254900,
42668776651852142,
48834872499765309,
47135731115016819,
50631285333543642,
38812042443197316,
50172325223464966,
52554723757712307,
42594405200053036,
47977062838263226,
46607586498529650,
57109270289717409,
49472829542263416,
43471607759892901,
49616949139558407,
36182139722270729,
68084990470873200,
38903164905789440,
50128224526359327,
52713099657548719,
50321867451249445,
42703263914060744,
51809050790427441,
54384990163868460,
42578941526227313,
38913941976566445,
46488865927950922,
57302960502387890,
47157515143993954,
43441671812668621,
39709198087179006,
52162654491392427,
38833583155826859,
51740143346123638,
50726047097555131,
42527462035946001,
36137557679643457,
36124026138681718,
46214689920958613,
37893589204504685,
37918911217522791,
42650231587474315,
56299583958519808,
38061916654150178,
42626873372680563,
36137503224989818,
50830546309344135,
44201030879019332,
41606088252066886,
36981532657317940,
37087072162425155,
37207473728932682,
37000452092605517,
41613293890161123,
36029298750120781,
44341801018085436,
51967326396821561,
49792667261687967,
52748292636352512,
47586925080343336,
57320561290960671,
39360524183802475,
51992489447803674,
45359393513459717,
59377533246611456,
40097102678247832,
45231376555278863,
43547475647946760,
50102549136059154,
52554723757712301,
46348118024657705,
38843573224624293,
46379935344245359,
36155424537646257,
51688173238549137,
36191064290978864,
51991742459714196,
59042949786238981,
39945620096090541,
45266646826678799,
50145538511755500,
37036561346660459,
52889051917970522,
40965081086137140,
51074434434559327,
46015825745564040,
43544338529223566,
37043846266792722,
36035517021869447,
50268944829061916,
52713096163724227,
50196437279693618,
38936546447252406,
47007695513123722,
36155425066606027,
51688173238549137,
36191064290978864,
42638471999822484,
37893586377835391,
38132328364775966,
50145540041898355,
46682455580134284,
56370057949468092,
36137571885746298,
51848918778247534,
39364116559559038,
36063981413782298,
43901508175585696,
45301791575639078,
36453303094118623,
45231538647941389,
48187265336238088,
49859924947878799,
60922235901328149,
49791362967777912,
36155422836101120,
51473253137971857,
46325938830201644,
51570121162572635,
47096938994713367,
49364639931406644,
42597220903008623,
36137540189403898,
46291822238849936,
47159213597317981,
49791362968195702,
52554723757711360,
41477067532243764,
57123162156540533,
51352960663628362,
61700813650663853,
50633545074063713,
52094960224389232,
51147883211696914,
55633662206171193,
36035517020246336,
50251447159071524,
70850557569995710,
50462527612357405,
60906854382406322,
41364616572545333,
36155423892009593,
47726117510511249,
38815888989520197,
46664856562410067,
61894538260839868,
39055627320169067,
38936646280112551,
39343826163017911,
42668184570687907,
39586095122184940,
60204777849858902,
42632757090572887,
37893586377835391,
38272954108486178,
49998102410264943,
41648559268348029,
59937945452405373,
52994622212920083,
50198653416866594,
52625112970107830,
46713184442350385,
60977312107459770,
39293730608617793,
47097002400023372,
41436814416126547,
47167256182486404,
51288610529755762,
61894534767439985,
51941591003959678,
60906854146825034,
46566997502570677,
51777028269985211,
45609272044425517,
37893592057018477,
45362605083842923,
42626830397865087,
43581320141249392,
52994622214412447,
50198653416866594,
48174453092846518,
39381708734430001,
47061860986006350,
41665547236393563,
57214902666388872,
41353767481393327,
57567012691999351,
50631285736661198,
51829867608736121,
46436104788513069,
37950918880878007,
45362605082234882,
42626830397865087,
37087096814216048,
69003319645108653,
52713099657547776,
39381708736148261,
50878196246305614,
47717224833983059,
41648555816171845,
51950217001057171,
55384282113247549,
37368560814821865,
41696233550522683,
53065008137726013,
49635626131462940,
41751969065691301,
39730588548277097,
38843573224060109,
44198744604113479,
41605959403017286,
41683774320801844,
52554723073288253,
49628960331260711,
55592034047731877,
38815691722854864,
38866152008856750,
37109814530472551,
53065008137727774,
47647709108443932,
40801945670812179,
49627619722828654,
41701359243538597,
37759810040515329,
57651401182946404,
46286415885302390,
55278637783774383,
43136067642617910,
41667706390315013,
41570765120348482,
36119498357073971,
47082104164682649,
36035964740586098,
49584626532604722,
42526834970571127,
37879183791856376,
38002346948571513,
50453353615852156,
47100495194919551,
48806164557970132,
56210259508744827,
37856454480232456,
40801940234605326,
50955933770095252,
36120228296168727,
36185188654178304,
58958701927899136,
47613418421123731,
36120228296167431,
48139541443045376,
50233760456639299,
57105593795142588,
46295496264067840,
52319187734050977,
51621385525871791,
52554725968158720,
50049179922041629,
61698824176492707,
38724018484615319,
38866148686877095,
48047919429679263,
48085812450369311,
42188392772432027,
54895265535812271,
36088559115250527,
52342170296156318,
42668225550708895,
52554731156504576,
50181026864814874,
53065012123085748,
46341540826944308,
47100537322561701,
48823756764986073,
69019996069163635,
47695210881370777,
57214900285216827,
47122270596219483,
43471775426919628,
39339745126205613,
43523132246229411,
39694698291710533,
60383764886631212,
44104074274130435,
41711538314259526,
46309356682937240,
46181603902728192,
40414243137394935,
50724993591429703,
47743709722182009,
37072432486728265,
51187312457018243,
41701385011571782,
42668228779774006,
49793870495021056,
52340439227116106,
52414614440566943,
50384022414809517,
38903164872228743,
37881907049784103,
38866151930663746,
48876516139051736,
38006254132968057,
42216188513335820,
51025285911937713,
46875582885326851,
52428059693919684,
69935948913953915,
50000715524182836,
47135731115018171,
50635700375374554,
50701585844559984,
52395449980393824,
43436414771444910,
38829605969016985,
47999439609862575,
57129845599850503,
52554723075398059,
46318295984708380,
49787218613645473,
49610037240602627,
50384022413335462,
38903164872228743,
48841838955479852,
47170924085430901,
52425679967591127,
61681240235859067,
47743709722511944,
37072432486728265,
52457968914000771,
49804819414799535,
47136445118607363,
52146681216163280,
45096203756816965,
55824413181872185,
37720370287597662,
41711916271470911,
36032040450996229,
50040246414097200,
52713099657547939,
50462673671664421,
43548685276605106,
48876516139051736,
38006254132968057,
42246451570662308]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_S0_1 : List Nat := [
47206115075835314,
38844966583909114,
57214900690229679,
47051901852041819,
43471775410134216,
39339745126205613,
43558316601534883,
47049546527337310,
36034194141593977,
50088676453325596,
38006254397399979,
45236683362524068,
38866161609935734,
38695511775861670,
43471607741858211,
46271135038130330,
38913943103617183,
50384022414379782,
47100538144604039,
52500523648269017,
43533368297753514,
52625112944934912,
50058044798507811,
57531819970109873,
46418514380436058,
43471607758640304,
49648748834138264,
50702030594914735,
39009058330870528,
51124648523703110,
42392101780836725,
61716444287356342,
42404780527317366,
51653720060744570,
56197511740373847,
36029762813862263,
37874046666505009,
50321185909517071,
46224775126933506,
42625945194163116,
68105184745350016,
45679221418785427,
49980486193493125,
36442455723262372,
40690976557154571,
38006742929205252,
52589916036888741,
50163434676648737,
52748292636353459,
50269090893126438,
48174453197726659,
47034472977365809,
57390990202459334,
46629680792853090,
57179712120861878,
49546760567489102,
50772504129903280,
39308177104849072,
50983825156995917,
39748119295600839,
61751680131902305,
42480079907737993,
61910181617585593,
43060768214487425,
51688955905291729,
42510350840263050,
51847465980910461,
43091039151206786,
68105186313935765,
52276232742009491,
37954420941144072,
45344978490314754,
49927659694705790,
43547584552800367,
54803572340880411,
36822721808062491,
38815985637007629,
52589916035306671,
50163434676648737,
52748292636353459,
50321867451259686,
52554723757712328,
50425135698381597,
37988549229627771,
52531676290812487,
57443801170690161,
46700066733683302,
57232523042935993,
38748304068416082,
43436414788225449,
36155631350913175,
51687315323920814,
39484588641992869,
51757778456644486,
50585309609199803,
42527462035946909,
50703870542598519,
47097213839122805,
36139789003766102,
40801947851794806,
50810780873933701,
37954420966308103,
45344978490314754,
49857212046361726,
36512781442275755,
52618263930118411,
50084955457681566,
48174449821279147,
38739379095440157,
43436414788225449,
52602045035518103,
43612401123918711,
49546760565907463,
38002347041553072,
50084958697748909,
37988550542205867,
47715036457245357,
50702029048559941,
47981512098683462,
37109817187030815,
36076060076632932,
49804376856868970,
36917807323700128,
41641152373430587,
36119532725209141,
36030164387453873,
52518605838758699,
52111480091552121,
38624935367373680,
50719211337251762,
42669099926747565,
48087530944697140,
37072432486729555,
49876573744259179,
41717886277429567,
52163528883945998,
61716459845107773,
46355884600868919,
50754865722297521,
46285119897311698,
43579057925484601,
50163426080587935,
48174453143188403,
36477595412057001,
49859807334702107,
40574437633339818,
60132451255080270,
44744163867636185,
57246533208593234,
46579086015197379,
51706559118646715,
51500086887971191,
42472986864513972,
36029760660531836,
50387263167388466,
60855944054677383,
37973826727029035,
56352442170802545,
36137537501378870,
47170846759219572,
36189859414386698,
41731432598587975,
54536034437458767,
43758580328886305,
60079657529666331,
37322529129529832,
52741418032193853,
46290487539790089,
42468053858517049,
38829640152494716,
52748292636352512,
50462527611697969,
37919282370775730,
47726117553135618,
57320556471826757,
39293730609066174,
54571240395952972,
40715149347697066,
50845580930876754,
37376163380892139,
41587976912943419,
52713391551936887,
61751696204059514,
47182321616271951,
37087095482862151,
43576808474665326,
50198653414932639,
52889055928073142,
36064904477899569,
68105177258629228,
47726117553470099,
51054264177613125,
46714573405160039,
57285341039948986,
52743671255818425,
54676850357575945,
43987347521482795,
60220463771069219,
37480927569560050,
52776602404301117,
47229505043566912,
38829643184439670,
37988551607521280,
50462665077529379,
42669101517738674,
52671932738526129,
46325946027174255,
46496657303022232,
55300147000999092,
40339356974207837,
46216796873142847,
36053110427363576,
47202363039041592,
52759038545951398,
42527087227228478,
39220354976732040,
61841684442803382,
42985400073869934,
56634156575161231,
36137554781378679,
47220571511589817,
36044898058862966,
52529231569869618,
46325940843288953,
48440694381075095,
46220748243997247,
49947389180652228,
46267526837852531,
48660467640147974,
47135653805587059,
36210176811059921,
42613743695291322,
36030164619630704,
36064904477899569,
69020031498686572,
52779319500622489,
46185589633329474,
48577019408161479,
43576372823607879,
68089655490031616,
41719287928984469,
48079972450959789,
46150396713160531,
48559410038049478,
52864598819621445,
41719285089659455,
48394620622728123,
52889800588790079,
36039097018312816,
50407543513373471,
50702029057546351,
52643441400453702,
37928770742356343,
52823830729845604,
50172916387904447,
52554727083817908,
50002923234362146,
42703263914061755,
38706409114422185,
43506800712272293,
46524084678620079,
62000161178707384,
42486549147654726,
51935478446543740,
36155647722240353,
56317226564579756,
45239519966145063,
42521294461439098,
36137554747824251,
52923909906684278,
52642709772761201,
50462604939600676,
42669101517738674,
42884838721338160,
51794648868512648,
45536241246913108,
56528551927692417,
38195806067193969,
42608327703935347,
49439483255560914,
37953539105612410,
50102547654179453,
57140831917286317,
45312431423750442,
41557703864822648,
47726117552914861,
37110125111927109,
48363679766936255,
41557721048164669,
48079446260492345,
41719286453290835,
48478267690314683,
55595587027206465,
46258138152296453,
36032458130782265,
52849721395026605,
59974013046085955,
48495808318449932,
49891933297520961,
43526754024342340,
52713099657547776,
39522497797677863,
50878196246305620,
48086660740915795,
41751963654999891,
44229534275468221,
46187753204989001,
36192121489857475,
59974027103988294,
37322477539590632,
41641281239273789,
43577210864283653,
52748292636352512,
39522497797677863,
50913423576464212,
48086695142605403,
41719286453290835,
44640861323182576,
41641418661467218,
36119464098007114,
43577212206851015,
50462536205599146,
52994626224208562,
46497104626811682,
38024963902766260,
52841464967979930,
37072438987941949,
52988145406426054,
50719634606651973,
39663304052464077,
51019045437389660,
46644583373595228,
46325941701823672,
52851870104431256,
49980483333853507,
44233949521862658,
41570811376446537,
36192104305789890,
49805631901166150,
37333342103962088,
55644833116596545,
44920087490261082,
59944449532005210,
47237769648292098,
36032485599279684,
46504259979453226,
60871604347174068,
47708525366995899,
37013968260051003,
39663304052464077,
46152527016938332,
37568775004494780,
46185531780027483,
44462690652003008,
46267530205973840,
52097189846491399,
53077847201063698,
43577213304584979,
37110125111926784,
40579258585356973,
46291762147797962,
36032482768567065,
50407543513412392,
47225347738828911,
47637709922540489,
36190618583265551,
48079972450974354,
37004665377046355,
42937632472285185,
50162898749277066,
43937713597980672,
37916028378682407,
40218048170838057,
40733109511000593,
44246598483061697,
49840840696169805,
41661028611545495,
50172916398357117,
48174453092846516,
47708525366995899,
37013968260051003,
47717259235672667,
50761713022001477,
36119464011516370,
57176068449913148,
45400409550623021,
49982153408863098,
43583009505550711,
52713099657547776,
50321884635312933,
37988550542205896,
47637709921700777,
36157598996353295,
52834801757162432,
37072438987941949,
47129947453635526,
62035377594861008,
39592883738399112,
51829867608736598,
46644583373595228,
61788880529378488,
47715036455231855,
41719287502465349,
36064921767246792,
56405293409251434,
38308293204275766,
50314926761470746,
36028876249373528,
49863628699787268,
52150450229754826,
46181671541427535,
37529097853325317,
53150311955086427,
36032458130782583,
52837498507592482,
37072438987941949,
52988145406426054,
50719634606651973,
39381708736977357,
50807741585988430,
53045384151452313,
41666649291746436,
48458389757519940,
59958287047989825,
40660541331124715,
49805629506224916,
38829168583930826,
50209055880249773,
48174453176748987,
52920537957784370,
37928770742356081,
47708525366995899,
37013968260051003,
44728940855734353,
57387389513878354,
46983809457336525,
52058675317841355,
46086161074248238,
47237830002613395,
49929779810113678,
56614398969524593,
50419213064188540,
42591912357349755,
49877020427655310,
41626285960606063,
46233202571076443,
52713095697361055,
50392296333374248,
48174451817815943,
46981634500426529,
61208132512931275,
52834756346497360,
37072438987941949,
52917776662248390,
51054264177612913,
47734851421717083,
46152525926416969,
48599496741493692,
51690406493444723,
41969923724136458,
50790106446068519,
36128433654852489,
55644817023562042,
44959840021444697,
46287474863422818,
42613741402884105,
50401614816934468,
42703266137065583,
50108476349467561,
38024961727558573,
52830262412925873,
37072438987941949,
47710489593101254,
57528210658550085,
46081762340526702,
42591912330556563,
36137523915389903,
41612276498913646,
42311904699073038,
57162059346984372,
42493530942874066,
38826892246376766,
50457631910789549,
37110127703687858,
53023358328674989,
41751961434851383,
49866116944239548,
41552790112203069,
46364825029026149,
53252959413114033,
49915766341898503,
54465592761024512,
36028876094187927,
36121278444751828,
47639643138093064,
45270634753747475,
40044350958797231,
50021322746512341,
47604458747121438,
36088927699113991,
43470326076029907,
58990109999842331,
39850829230397467,
45342426123903499,
42599121248870404,
41663761086551424,
36032482768986221,
50198653416866594,
69935951808930742,
52834721823193907,
37072438987941949,
52917776662248390,
51829867608735857,
46521438071284316,
56313587702660536,
48687535058331772,
47170846776001141,
45804625926562330,
49894053621290378,
41726735415820606,
36157597791374106,
51791425075444371,
36177962338261783,
36424794721274277,
40761250803648777,
49911351130109956,
43233013718319888,
40690916402441236,
36101476531591185,
49915929551191000,
53260678424691472,
36171814972291074,
41705319180071713,
36157596726763520,
48189493007689765,
36085372770869773,
44015683844520220,
45337127231651119,
36176321677545480,
54483197749667846,
43470319228342299,
36171849339502597,
50793188113254174,
47229265595046876,
50137732026267757,
52889055928073136,
50389951327333152,
37110126437048199,
53023358328674989,
55310305604929591,
46365718838125010,
60820717780544949,
46936927056927016,
62000158821074374,
42497707463164293,
56313576727372668,
48634827270023302,
60873587746564725,
41371481022431796,
68105195992666745,
41823396372711721,
36157597862748960,
51809069333772947,
40663997763803948,
36101463411805145,
36171832170043660,
36503789357303814,
36120395941753882,
41578839658207674,
38837587804926588,
50198653414932909,
37988551657864118,
52515934360660768,
48174457220071801,
52922788026874657,
37928770742356081,
48079972451617742,
37004665377046355,
44920233823158273,
42493531591464031,
46870558375877114,
57320560015453636,
42691255902826686,
41751963654998912,
36999145811213245,
50739868791325768,
42321759795773604,
47061646200306553,
36137541145701334,
56384009068048752,
45375653878720645,
61084920609581946,
41804472802718059,
47182333917428343,
51595951786834090,
50105375236115223,
47622110514411993,
54384991446495503,
51534239892647945,
40699187444888346,
36101463424396251,
54588823962681606,
36028824609106327,
49860742509243359,
59095795057111570,
39998267654240710,
45266578107236879,
50124622001012744,
59113430192263961,
40044326107562427,
53497908691423761,
53392292286841355,
40696654513608973,
36101427806362292,
59853600655139810,
52642709773314207,
50409828381467428,
52589919991302255,
52515934360146740,
47277247141871993,
52654387520736206,
37110124208197739,
53023358328674989,
57426178293631031,
39293730609078470,
51724185618260812,
52867313578429081,
51148878553932351,
37623941407373817,
42493532682373439,
36121718377012190,
55468792104372540,
47963501320390738,
50228133982885663,
39031256128332264,
40801940234605746,
40768073771293332,
61771245209299736,
42414839785685882,
56281965541645179,
41292030796372500,
36090096987867765,
44009458044510208,
45337127231650859,
36171814950950956,
59006074287563276,
43195570157821968,
59885977212642064,
46365718838125011,
60820717780544949,
36137558300924200,
47135630232361330,
41364658273919514,
36032458130783203,
47708525367098161,
57130066091300923,
53023823428720798,
59870169303877687,
52656638138657732,
41684255788503147,
53113553918616546,
38862080133723108,
50163408896524717,
52625113003668403,
50198576085322665,
61700815875318710,
45239365158025569,
51706559068276849,
46609459168811621,
61736044056001979,
37921032968587621,
47225348833376623,
46754628798634174,
53571491632078270,
38862075506860295,
52520950842786221,
52695498927714681,
50093040154278689,
48174453155775403,
45184354517621320,
61736040776359035,
37921032968587621,
51706559068277103,
46604870981253651,
56352439989419451,
41300983276083319,
47061646200306293,
46818228616051232,
56493306360372675,
41776075491747971,
36157602146134649,
51501540695374483,
50321188744020342,
42990451996772810,
50226941610023823,
38164212279712404,
36125272770022167,
48084911524941824,
46152527016939347,
43672937032644639,
56419252114946843,
44656239445309581,
46287382584970582,
36192087121188940,
51074425411910210,
46965803792603338,
53589169751049670,
41658770334556954,
52512677142268013,
52695498927714681,
50093040154278689,
40664109009183659,
45184354517621320,
61736040776359035,
37921032968587621,
51706559068277103,
46604870981253651,
56352439989419451,
41300983276083319,
47061646200306293,
46818228616051232,
56493306360372675,
41776075491747971,
40801947851795065,
37861600692110202,
36191064290978575,
47641954641533921,
46325946027174419,
52851870104431256,
50920346848856387,
40823374144516586,
46187753205031495,
49826035898376197,
45270631444390155,
36174064679684878,
38862080125330407,
50163408896524717,
52625113003668403,
50180983899278249,
61700815875318708,
45239365158025569,
51706559068276849,
46609459168811621,
61736044056001979,
37921032968587621,
47225348833376623,
46684242853611705,
53624233822072252,
37949094308213001,
52977021437700257,
50163529181547433,
52589919991303091,
46308564165024543,
56211504898969011,
42321759801936395,
42486053240599417,
45377902965799505,
61841698044736639,
38132190812043639,
47096856350597491,
45604333360515599,
61982539711624583,
38343365826984323,
47167457073396085,
47622110515362613,
42615829650198799,
44092996934203496,
52058677751021577,
47646572496067131,
49945258863329811,
36028844126264289,
50790106446069762,
47695210884012717,
37110125111926843,
38234633889966109,
41613297427889285,
40763792328139239,
40679967332786759,
47622055265857539,
50321189957783823,
43666120594442698,
40655813748825118,
50773333864646888,
37949094308213738,
52977021437700257,
50163529181547433,
52589919991303091,
46308564165024543,
56211504898969011,
42321759801936395,
42486053240599417,
45377902965799505,
61841698044736639,
38132190812043639,
47096856350597491,
45604333360515599,
61982539711624583,
38343365826984323,
47167457073396085,
47622110515362613,
42615829650198799,
44092996934203496,
52058677751021577,
47646572496067131,
49945258863329811,
36028844126264289,
50023184562339842,
53555600669554817,
53677974423632718,
36032458130680128,
50211341308140329,
52625112970107835,
50086357168384800,
52853862915707819,
46348121396319028,
38843573224806565,
45184354517621320,
61736040776359035,
37921032968587621,
51706559068277103,
46604870981253651,
56352439989419451,
41300983276083319,
47061646200306293,
46818228616051232,
56493306360372675,
41776075491747971,
36157602146134649,
51501540695374483,
50321188744020342,
42990451996772810,
50226941610023823,
38164212279712404,
36125272770022167,
52251107384102912,
51142250898619004,
48086686535891544,
37072432486729555,
51440079986105276,
41631719522043961,
51941737129756755,
60292754480005961,
39524188719261871,
46252285449884865,
53580887839588949,
51935478429743367,
38097083837973018,
40734383724053268,
36681975664288186,
36032458130680812,
50163426082515744,
38903164939350963,
50462665077512991,
57130067416664754,
36082943550368330,
52058677751021728,
46802973215300197,
61841700066565311,
42427330116450679,
51671323148184443,
48087065214949960,
37110124004032339,
45309751107770888,
60855946201570689,
45855160486607392,
56634157699267723,
41239237043128843,
47096851979268723,
38336560756930870,
42615827807744373,
38005848214666037,
50226940015266579,
47641970444614290,
54895268907936275,
53467150089734602,
41666912265961477,
37463273479768138,
36978783895385174,
53610668604680678,
49962886967010436,
53647613657403521,
36999128835746056,
36032482776408439,
50462501839428390,
61982537531624114,
39469712636918147,
46325946027174739,
37225593662733245,
46185557516258381,
44390079112813251,
46267532357626697,
46538196596926639,
51724184354825656,
52249703093602864,
53729170623085180,
43577228261583694,
48174453122213888,
46754628798634174,
53747413492518334,
43577228261583692,
48174453113823232,
46684242853611705,
53764971310423484,
38862068258027632,
50163426080588205,
52642710239677363,
46586870231307060,
57197285607845047,
47726117554632874,
41719285337602373,
52249703093496763,
55489958812545660,
51956979518265420,
50831592116988221,
46543470950983855,
53782468990385592,
36035964741335153,
48770980188535600,
47065302241286775,
52276230996642713,
36032458130574322,
50268944829061916,
38936546448899011,
46990103327079395,
69020033560767687,
51442330553166488,
53815283488377152,
41679104916580459,
42703262097172641,
53760237366922153,
42491911588590205,
38072680784300822,
36999128865059189,
50084955468138604,
48174453097042859,
52515934358960945,
51636104407957881,
53718436183959620,
50898372463090039,
42497707467974831,
37999139486669692,
37791168546984459,
42591560143153521,
36032014467442694,
37773665773542194,
42556367172739439,
42599392633137254,
43577228042829931,
52695498877372416,
50181026862175028,
57267723521567668,
39029804822583477,
41751969065691975,
52832113250130583,
56384026260512829,
45641803652937856,
61804505851839361,
46543969486498170,
57320578470833332,
39378563049865391,
41613295225684814,
37368500421038569,
36999116480027639,
52695494921382049,
50233803420308276,
57267723555128252,
47726117554641077,
41719285337602373,
38396054625971131,
51743211076740237,
42492922743769649,
62051013628800441,
46963992503362133,
51019043859430594,
44757265279529162,
41606229043160152,
42493856692426837,
43577228042829931,
48174453092845568,
52520907890864933,
50790106446070137,
47695210884012717,
37110125111926843,
45749708754532479,
61910187850707843,
46963940930763144,
51054262616454338,
37375374444892649,
41587972096833851,
53749594862545801,
56317598125253625,
36032482776299627,
42493241560765236,
57214923135043001,
40662758229322033,
36999584157721937,
50084955468138604,
52625112944935851,
52515934358960945,
52713103780577657]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_S0_2 : List Nat := [
50251447159087911,
47277241953526718,
42427330115275764,
50790106446070651,
46309824134482508,
69020033678511539,
47695210881370777,
41719287502465083,
45239367224126395,
42599393051807857,
36137506903399415,
56295979418349936,
48599625688688762,
60855926832650867,
42686419589401122,
57285360866831805,
39519300538991209,
60028723413142356,
40737698169930224,
41641419769143873,
36121757330053396,
49964126706151738,
37533642211344439,
59905388938828891,
40486966581164521,
47243666083148561,
46966174313224394,
51970688596833734,
41705732553069097,
47182331517753977,
41876224550148396,
60873563072088866,
51545186544165168,
43526757631714062,
52554723757711360,
46348121396319028,
50719637441439909,
53533531720248251,
61700813650663583,
53797845439592801,
42617019379484729,
43531834235259889,
48174453076064256,
50181026864814874,
43653063740304308,
49189171979713471,
38815854638389679,
46717633120543315,
43506963921069242,
36155542293260471,
43531830010903549,
53972829634294443,
54031959606219178,
50000656328557225,
36034685420644283,
49081609689584636,
68108122501168129,
53990420109070994,
36033362583133983,
69022979076979709,
54136953722890240,
51477068541592595,
40805092712088582,
54113564522199930,
36031593077587795,
46329102046239748,
54224837561819136,
36029759322650731,
50251498707059490,
48174453180945342,
47075208109116425,
62035377578077644,
42884838719246728,
51724185618260872,
45927736808289201,
61225744039263632,
41911907167495066,
50808865424055126,
44836677518279152,
55736414839483482,
44396769700422141,
46181851936758860,
40922130926410004,
41676475292201535,
56427034851815433,
50419206747566450,
42486221802129787,
50903093424662656,
37089295597171008,
36029272981369146,
54204321260231687,
60028729948119625,
36121715461974921,
54278021011491138,
41553260167430727,
54113564504922950,
41717199099938643,
44317431088967938,
47242248018060363,
50313652318042221,
52713100194886600,
50128370588812066,
41755126282136495,
50457631911566130,
43531833955648178,
54129228006968329,
51829867608737619,
46503037688484459,
57285340796646580,
39364116549779640,
50315443945321242,
51551834904480202,
61771246895186706,
37973826727565675,
42562929907958129,
41740848154819595,
41570993097886542,
45392780342243818,
59874184088087939,
42691255902804428,
59958259105938304,
40642924431696347,
41676474192894533,
45699080434379788,
42467590215558276,
42316837507293291,
49840059671797172,
36192138976342997,
54313178525069888,
36029270132484733,
54157067109104417,
52713099682720816,
50427437751567138,
48174450719148411,
54205188795099936,
69022983953312329,
46503037688484459,
57285340796646580,
39364116549779640,
50315443945321242,
51551834904480202,
61771246895186706,
38009011099654507,
60855942920761719,
46732630261903980,
61788880756274622,
41327235513966959,
60979289106963271,
44643111902277956,
41570990870262866,
37423571606850574,
60889184676569409,
36137554669732378,
56560076948986222,
42321459067732494,
57162058332534196,
38890535831917044,
46217070668593937,
36192138976342997,
54330770711114304,
36029760886913183,
50286631531160356,
42669100393663428,
46659506838084612,
62140993164740028,
54308006040656906,
48138658403586685,
42670502080840156,
51161482180422476,
37212465336031493,
60028723428204863,
44975130050998762,
46181787668311136,
51231151910680846,
37089288940177991,
54113565615452474,
41717173330134867,
50832776215784125,
37001367936168250,
69022978760787968,
40629808499687900,
37106054563639875,
48506587585842193,
46237234283411779,
37001367936168250,
69022977670266880,
51745847663283209,
41606091549633872,
54345028671236576,
54395118971923009,
38812059586900755,
52625110785318912,
54049049566067710,
57176048438665901,
51265015597332839,
61788735343171749,
48157047271321914,
70850553609042078,
54169136891862020,
38903164889008187,
50251395606862623,
43531833985016766,
40526444858538731,
60220455134971215,
44304298985265863,
51074424271475527,
44573575835410437,
50901974321477693,
38973456748767609,
38843573249152179,
46963889340250695,
49804823789497538,
39272649223348398,
41625813809652504,
38814284411711808,
50137140851376183,
52554723757712303,
50145868264598304,
52748292636353456,
53999382588904444,
50832778003439391,
54382425021466990,
59938782560371268,
44132946179434764,
50898381044626243,
42673619743701482,
49882821498236349,
36082993410185383,
57162068370012320,
46682414363556440,
49804823797894328,
39096632781342882,
49998619558134548,
41579333399103894,
36029270129478214,
50040280782330650,
52589919974520995,
50198782286863139,
54386287894848438,
54076451448724483,
55292672043603975,
37375243746164791,
50792673292737619,
42743988487879145,
57193634652530111,
46286415885314642,
57267724573893807,
38783574419585647,
49945757071250191,
43178045755439307,
45238041480122377,
53638622356196108,
46270193881579523,
36029270129478474,
54217635646003994,
52625110785319497,
49178435494681372,
55363138060657071,
48388115548762182,
50722217567582783,
42373694099175893,
49882817756677559,
41000127876440073,
51127222665385314,
47019053042434051,
46267923060880409,
54113564936735562,
41667284080545619,
48453822537955399,
37106088915900993,
46276471698890761,
36029270129478474,
54485744764967959,
41625812937626651,
41755122297092416,
44370216468782084,
54541902711629885,
41661029471105810,
36029270129478215,
50086357168388897,
52695498868982699,
53999382590004009,
41755122327359263,
50233837787143175,
45379071460238268,
40560323226391579,
46181670903256399,
46312935446085635,
57267724573894067,
42210380896156271,
49945757071250243,
40462106916108491,
45238045842623821,
53467628069583099,
41711614285578245,
37471883906113541,
51039195868449881,
46684758539626873,
49963394015644856,
50780098287698117,
48154822478262586,
55354045317101726,
40579256716661788,
52554723072748574,
49532296915407868,
61703814147005102,
46287794873629022,
54570961340789425,
52625109681758373,
42392145742856195,
41641229674470215,
38867058760418333,
50128276076625975,
52554727113182127,
50190571215559685,
43531834026967990,
46289607049411581,
36190617491268783,
46450304088423023,
57267722836591795,
53467150091335859,
55503999813550085,
44832167769069653,
62051005013683031,
39364185328833121,
59148669467118362,
40121541954388969,
45301917082294801,
2056]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_S0 : List Nat := c_S0_0 ++ c_S0_1 ++ c_S0_2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=
  checkFirst_sound F c_K 11 c_S0 c_B1 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_S1_0 : List Nat := [
38814284411175969,
53998505454207031,
45379073645027103,
54139225760471849,
38940565464222739,
50138241357388572,
52889055928073136,
54078444330111996,
41579407264979215,
42392145743721498,
49804823751703367,
39610518889056662,
49875295591891751,
53504633152584280,
36063981414054411,
38889050136407003,
37105996608371473,
37568878150808605,
51039195851670619,
42867150995241460,
57214923411570117,
39100302538179177,
50139460159286036,
43806840899255256,
54641648788841508,
36032473741980337,
50128276080360445,
52977023666101167,
50086357166795806,
36160751380999083,
50198653416866594,
40805094498755510,
38783479819075587,
57549392119116559,
38994620450420939,
49945758842143507,
36028844126264289,
41667379651682306,
37428071906830404,
50898372463090771,
42673636948736489,
57214923377995197,
39100233768354397,
49998619558134548,
47237780209736536,
50102546324371617,
52625112970107821,
50093917288143657,
46329107123807147,
54094043634768899,
52713095727941903,
50246946935124773,
37988550542205886,
48471414722923202,
49804823751703107,
36968357406858144,
46255939041264711,
44640885384818697,
55468804205585231,
43183397830027750,
50227440044439561,
46590869631244880,
45238043443305655,
53392301824682975,
51706559068277005,
53381436239350348,
45301791516852491,
40026724411410655,
49983086747032865,
39268009832405993,
50163779987958969,
39577456175080029,
51794648477779139,
44855180757045630,
51970685279476567,
46022086416439630,
56405320700828814,
37967159301478540,
47237781346343281,
50102546324371617,
52695498877373357,
50141393818868518,
37988550542205872,
46816049400372018,
61841700285062595,
42427330116450679,
51671323148184443,
41419232078096452,
57228879162580357,
45448280316691029,
56281964864344171,
45855108875164191,
42521263395099787,
38336526346328183,
54694159524800885,
40747988168516425,
54217635641950263,
68108123639910985,
44396769698683907,
46216914968448076,
37212482520099078,
41561704093591871,
49805758297144191,
40637986538277131,
49720065105357577,
47241792852083215,
50102546324371617,
52695498877373357,
54139225760455462,
43531837655477267,
50407543513383714,
41684995653060719,
43177951128549959,
40769575526008841,
46609459168811621,
61771262787829179,
42321759803529579,
61788890633433977,
41419234535530863,
37928770741517701,
37921058789255694,
54736842909788527,
50004701707245677,
51902421963162400,
36029273191732094,
45285082936363945,
42615826691611773,
38308196865288317,
61084920609582215,
41841469659304491,
55454748669256532,
37322529121157616,
41641418686617917,
37005506963429452,
37988547646685612,
50233854972498740,
43531833985016764,
52517240909134845,
36160754870657401,
50216374473104389,
52625112970107835,
54579030411537184,
38834888817303717,
46400896376307715,
61771264080119221,
46825411021486680,
49804823852449219,
42421521538074981,
51777028072250235,
43178157483506051,
36125272770021385,
49211267268743168,
49900563481043580,
39956382336213408,
59129289408266769,
43578124065655017,
50023186809346841,
39364174960511160,
62000169768643771,
42879855560094305,
37955480165544840,
45749684752568322,
42556650640649350,
42564650663655560,
50102546529999112,
52554727046060973,
50470053310667781,
52889055877730994,
54078444330111996,
49804823751702799,
46586423477815702,
57162066657909943,
38501607743719586,
51989775410836623,
46544038247909743,
49892939380518068,
53341805736431817,
37914335082717447,
50170986145775777,
52977025393691571,
54069751334132511,
52713098592231431,
54099635678864167,
49804823751703059,
39610518889056662,
49875295591891751,
53504633152584280,
36063981414054411,
45644138433226874,
61874969110481793,
46893554989934981,
50104241393878208,
38862059653389280,
52695502568810496,
50265441093647137,
54386290046073795,
50231621651020801,
57126837806949308,
46988807938537628,
57197285456895175,
39188168890161320,
36125272770022167,
54774482992107520,
54694428036663560,
46890058202884485,
37917994403638464,
50128276076626081,
52554727113182127,
53990483401153541,
52713097925762847,
50251395605812220,
42669102822171582,
43177951128549959,
50227440044439561,
46590869631244880,
45238043443305655,
43681415128165343,
45337057410632994,
36174047123400733,
59058878843544078,
43357532418824429,
61859326411539221,
42689115319543982,
62035388483677056,
51904732957761903,
50454390250888237,
43531833993407154,
54820443056213034,
61894546854112027,
38308138480046462,
36064020240816503,
36028861447667720,
36029261127205935,
37902777153870855,
37988547646685292,
36030154901915650,
36082995337435932,
40675437353382962,
54940432515207168,
41625862277816642,
54958033517690880,
42541120035189108,
42703263679465472,
45216455828023302,
36174100070138380,
46237232324015158,
36192156137816646,
47152438533411895,
47277239059079798,
36035527964737546,
49847949438309372,
38882394748486832,
53972831827434554,
57234154613719466,
55100223128592384,
43531830009639703,
36039185573996723,
50006322179822588,
39357383771686075,
53972831898768447,
57533385006270890,
55188433166917632,
43531830009686828,
36041324866179280,
51677623513092916,
42315137931019700,
50454395709283396,
51733615809878706,
55277803953299456,
48174449138979711,
36036499764033911,
61916318845473588,
42754942582129538,
50454395759639625,
51980026694605490,
55365979631886336,
54386286107586569,
36035780675789206,
57131287527392262,
46293110782689441,
50084954346724430,
57169566980260779,
46363496710930591,
50102546532240464,
38873693502464941,
55490818204041216,
50120138709900727,
38871477307734959,
55526028354324480,
52625108996787639,
36039139969378897,
38835491924968226,
46521852163524024,
36030167884094551,
57272120096168739,
46592246681698465,
50155323090918489,
57281528233905075,
55649268166893568,
52713095699488927,
36039191509000796,
38835552104854309,
46733009948247486,
36030186166539358,
61986886127563557,
46821013832335521,
50243288451841120,
62031418495294398,
55772559540043776,
52977021437152455,
36039346127837807,
45274352423158572,
68108122501169417,
36028866869013171,
41650380776995837,
48394622061249087,
36029313754209383,
41685581142072324,
48447398619382335,
54113566693395561,
46217434848696147,
55931640385380352,
54113565619118661,
49915848375543635,
40805092709899035,
36171804471159640,
53990418992900891,
49909079515778847,
36176366874948370,
56003305991563264,
36033307838919231,
50728034142583805,
54166346509968454,
41694009681963067,
36033764418253634,
42477316102302728,
51693594469427574,
56073849059231744,
36033764435047760,
46154100266650633,
36031528870478146,
37111725240785924,
54183936516453193,
50826570463197509,
37075592219873340,
50778308750850952,
51950236519628860,
36031547150843000,
36179373841853448,
52299640657150735,
54201528485567610,
40695249439097417,
36035608871718917,
49989265911249917,
49933361837261589,
56250653158139904,
36028869053557003,
45221800694529025,
36035723804585989,
45239401492552707,
53513501494214664,
49785915610514560,
56321193701009408,
50707864930595657,
56101484577305418,
37023160597721149,
44361559520201170,
60011108736353615,
37005912743533039,
46181672622217531,
37458755986790664,
56339210178769217,
36981525178864199,
55591308577354562,
57201709207905463,
55056271276547130,
59938791158702865,
40453871875299593,
46216942902047295,
56031604158109759,
46267943769700413,
44543418597806920,
59975873965555027,
56071288821782792,
36985991953790084,
56347775433577298,
55278634535057465,
41580278976223989,
36996370757956158,
37035554790413384,
50982620357735471,
38868340870615876,
49812760852326400,
55109099407953025,
49847953822745367,
40702383920133252,
46216942893653331,
37262986482146437,
37035700819305550,
38868440645385263,
36035998917464900,
37463170289894534,
37035795307988054,
38867960955421743,
61898919132655616,
55038661898277960,
61986883611286287,
55287254655712329,
51712821131649919,
55423027070741585,
37920347288376755,
45239466597800859,
47225347718086769,
45206482990144020,
61067285444459903,
41577543843467819,
50756020041497419,
39396172998809927,
56463280983589293,
61986883571616118,
55287254655712329,
51712821131649919,
55423027070741585,
37920347288376755,
54888593317157877,
42477317277118572,
55397794531528811,
61740478829327535,
55603879624416339,
61986889726610615,
55029281556151394,
51677625753670415,
55106384904625210,
51923967931462423,
56277485076692032,
36073172644393483,
56445589357573257,
59148666577902362,
52249724761687168,
45274351998026364,
45206482990144020,
61067285444459903,
41225734539852077,
50756018747059011,
56429385801701703,
56497635209314358,
54906600497873054,
38818352510379148,
56488515531467861,
36039178552783006,
61864155258614923,
56586048760993792,
55663038732174522,
38818352510923921,
56488514499679325,
36041497856114846,
57642073586988171,
56674078410692608,
52918657709244529,
57219787701920918,
56523697504435259,
36035605181902264,
51801510621070478,
56761804317292544,
55144309783003930,
61899352139633819,
56611658057180232,
36036584455404738,
50323809998091411,
56849712701284352,
56759200339984387,
56867672409027354,
55387181652377609,
36091735469728929,
49813670842092704,
56920557368967168,
55820088594399501,
36197297176992932,
56875540780756095,
49813666394341380,
56688848785708188,
36040441373881108,
57184840064728226,
57007980392294400,
56498839485416887,
36036455656755358,
55302501702679720,
36985505958592832,
50721026159657283,
59876431133029199,
56022931353425050,
55349093568831548,
37438912419457101,
57078287029098819,
56963501966111555,
55292697348758859,
44368013367072830,
50771516279360685,
55292699303290880,
55912928377961576,
37023159514202691,
55004849281051755,
37954029724635718,
51836711359301632,
45394596670534795,
47096853095343491,
37967159181441555,
56352442170802545,
54239896941082934,
47061860986477703,
41329512743684418,
37005295729892167,
57093821327634756,
37105910692532545,
44343984537060399,
60011108753153099,
37089337196808446,
41641307017445693,
54945341011794184,
55504002240065850,
56322888921954575,
56953564861300845,
50007111721354002,
56495317550933142,
61828342900682910,
56231425785314391,
61740460563090192,
37921032968588355,
42626833687026031,
38072677948950638,
37091531582185845,
40771291317496128,
56857984626613412,
49901527537864713,
57017637059216536,
57184839000177531,
57128584762068117,
60855947296298113,
57109657416870187,
57272115142996862,
55052689458379836,
51677628161227952,
41311839965678095,
47226698538252923,
43495074928673074,
40700581186571551,
56246724428074093,
43577297632071947,
44350386546523176,
46181674820486479,
37157420187924738,
41580276591327555,
55864648490677299,
46241530579450435,
36029736822343942,
56752474456364197,
49971913436738330,
56496168025973911,
60855944659407006,
45503302335703339,
51766504731538820,
55109099405038662,
57148709282243351,
45307520095202383,
47202414767981953,
54312546044463407,
50808865335896119,
57142182661975157,
56769984823166130,
49866472484563842,
56688848784084128,
38818355832210196,
56795235188728983,
47096856350597922,
41353768450919599,
61828342900683383,
56231425785314391,
61740460563090192,
41248189518171203,
47167256199258739,
37973826727044151,
50791228253634929,
41735945990050993,
42546801295842699,
41916838789281932,
55349089178846038,
37104626446817783,
41711830355325247,
57016275429596211,
49971913428380539,
56864770646123670,
51731120808810505,
41300983278099622,
51766504748311157,
55109099405038662,
57148709282243351,
45307520095202383,
56322889490187649,
41364650908721690,
50756019208436345,
36963936701650097,
37094090948594759,
57192197277458900,
57236590088726637,
56489424971628599,
57253855857256606,
56489424971628918,
36040931071068318,
45448283702908084,
37903911023822008,
60984904356988057,
51836708066795520,
57209794999996969,
57337808614123626,
56949123919643774,
36034265301091090,
52249768135210166,
60949709100573885,
50922215932421308,
47227844293937152,
57315345717131588,
57423766957188498,
57219672520525187,
57443043839920234,
57426363530871623,
36036017673301379,
41424140000027836,
50922214594845891,
37112405105982657,
49813669879877632,
41686381836770499,
37006721627330560,
37024461359824065,
37006718380941312,
57491265325251631,
50887025152624701,
57526454067807351,
57583291483949112,
57438973596795979,
36033758554407751,
46295582400740552,
49866474384670720,
57579226280648962,
57650146722524235,
57634729620406590,
41686377307709763,
57533789267195070,
46190022074193976,
37370747152880691,
60063945490345043,
40942008816824822,
36038259698152003,
46154878485656781,
57712043828340736,
57494000747151939,
36040484503894077,
57533669021215950,
36033784357779512,
57689739575303376,
57764409181100607,
59964763863945216,
2310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_S1 : List Nat := c_S1_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a c_B1 → False :=
  checkLast_sound c_B1 11 c_S1 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>
  seg1 a (seg0 a ha)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (61160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_78974__k8.Replay.N4S4F61160

namespace PEqualNP.Outside.V_meta_78974__k8.Zero6.Fixed5

open PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
open PEqualNP.Outside.V_meta_78974__k8.Budget PEqualNP.Outside.V_meta_78974__k8.FirstBinary

def fn (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (tableIndex x)

theorem lower : ∀ t, HasCircuitSize 4 fn t → 5 ≤ t :=
  PEqualNP.Outside.V_meta_78974__k8.Replay.N4S4F61160.lower

end PEqualNP.Outside.V_meta_78974__k8.Zero6.Fixed5

namespace PEqualNP.Outside.V_meta_78974__k8.Zero6

open PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
open PEqualNP.Outside.V_meta_78974__k8.Budget PEqualNP.Outside.V_meta_78974__k8.FirstBinary

def fn (x : Fin 5 → Bool) : Bool := (3772833920 : ℕ).testBit (tableIndex x)

def wiring : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def arranged (x : Fin 5 → Bool) : Bool := fn (x ∘ wiring)

theorem pin_dependency : ∃ x : Fin 5 → Bool,
    arranged (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ arranged x :=
  ⟨fun i ↦ (3 : ℕ).testBit i.val, by decide +kernel⟩

theorem nonconstant : ∃ y y' : Fin 4 → Bool,
    arranged (Fin.snoc y true) ≠ arranged (Fin.snoc y' true) :=
  ⟨fun _ ↦ false, fun i ↦ (3 : ℕ).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem fixed_cofactor : (fun y : Fin 4 → Bool ↦ arranged (Fin.snoc y true)) =
    PEqualNP.Outside.V_meta_78974__k8.Zero6.Fixed5.fn :=
  funext (show ∀ y : Fin 4 → Bool,
    arranged (Fin.snoc y true) = PEqualNP.Outside.V_meta_78974__k8.Zero6.Fixed5.fn y from by decide +kernel)

theorem lower : ∀ t, HasCircuitSize 5 fn t → 6 ≤ t := by
  intro t ht
  by_contra h
  obtain ⟨C, hfan, hsize, hc⟩ := ht
  have capped : HasCircuitSize 5 fn 5 := ⟨C, hfan, hsize.trans (by omega), hc⟩
  have hArranged : HasCircuitSize 5 arranged 5 :=
    PEqualNP.Outside.V_meta_78974__k8.Relabel.relabel_size wiring fn 5 capped
  have reduced := PEqualNP.Outside.V_meta_78974__k8.Restrict.gate_elim 4 arranged true 4
    pin_dependency nonconstant hArranged
  rw [fixed_cofactor] at reduced
  have impossible := PEqualNP.Outside.V_meta_78974__k8.Zero6.Fixed5.lower 4 reduced
  omega

end PEqualNP.Outside.V_meta_78974__k8.Zero6

namespace PEqualNP.Outside.V_meta_78974__k8.One6.Fixed5

open PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
open PEqualNP.Outside.V_meta_78974__k8.Budget PEqualNP.Outside.V_meta_78974__k8.FirstBinary

def fn (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (tableIndex x)

theorem lower : ∀ t, HasCircuitSize 4 fn t → 5 ≤ t :=
  PEqualNP.Outside.V_meta_78974__k8.Replay.N4S4F61160.lower

end PEqualNP.Outside.V_meta_78974__k8.One6.Fixed5

namespace PEqualNP.Outside.V_meta_78974__k8.One6

open PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
open PEqualNP.Outside.V_meta_78974__k8.Budget PEqualNP.Outside.V_meta_78974__k8.FirstBinary

def fn (x : Fin 5 → Bool) : Bool := (4008636032 : ℕ).testBit (tableIndex x)

def wiring : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def arranged (x : Fin 5 → Bool) : Bool := fn (x ∘ wiring)

theorem pin_dependency : ∃ x : Fin 5 → Bool,
    arranged (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ arranged x :=
  ⟨fun i ↦ (3 : ℕ).testBit i.val, by decide +kernel⟩

theorem nonconstant : ∃ y y' : Fin 4 → Bool,
    arranged (Fin.snoc y true) ≠ arranged (Fin.snoc y' true) :=
  ⟨fun _ ↦ false, fun i ↦ (3 : ℕ).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem fixed_cofactor : (fun y : Fin 4 → Bool ↦ arranged (Fin.snoc y true)) =
    PEqualNP.Outside.V_meta_78974__k8.One6.Fixed5.fn :=
  funext (show ∀ y : Fin 4 → Bool,
    arranged (Fin.snoc y true) = PEqualNP.Outside.V_meta_78974__k8.One6.Fixed5.fn y from by decide +kernel)

theorem lower : ∀ t, HasCircuitSize 5 fn t → 6 ≤ t := by
  intro t ht
  by_contra h
  obtain ⟨C, hfan, hsize, hc⟩ := ht
  have capped : HasCircuitSize 5 fn 5 := ⟨C, hfan, hsize.trans (by omega), hc⟩
  have hArranged : HasCircuitSize 5 arranged 5 :=
    PEqualNP.Outside.V_meta_78974__k8.Relabel.relabel_size wiring fn 5 capped
  have reduced := PEqualNP.Outside.V_meta_78974__k8.Restrict.gate_elim 4 arranged true 4
    pin_dependency nonconstant hArranged
  rw [fixed_cofactor] at reduced
  have impossible := PEqualNP.Outside.V_meta_78974__k8.One6.Fixed5.lower 4 reduced
  omega

end PEqualNP.Outside.V_meta_78974__k8.One6

namespace PEqualNP.Outside.V_meta_78974__k8

open PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN
open PEqualNP.Outside.V_meta_78974__k8.Budget PEqualNP.Outside.V_meta_78974__k8.FirstBinary

def fn (x : Fin 6 → Bool) : Bool := (17213020425657811072 : ℕ).testBit (tableIndex x)

def wiring : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def arranged (x : Fin 6 → Bool) : Bool := fn (x ∘ wiring)

theorem pin_dependency : ∃ x : Fin 6 → Bool,
    arranged (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ arranged x :=
  ⟨fun i ↦ (9 : ℕ).testBit i.val, by decide +kernel⟩

theorem nonconstant : ∀ b, ∃ y y' : Fin 5 → Bool,
    arranged (Fin.snoc y b) ≠ arranged (Fin.snoc y' b) := by
  intro b
  cases b
  · exact ⟨fun _ ↦ false, fun i ↦ (7 : ℕ).testBit i.val, by decide +kernel⟩
  · exact ⟨fun _ ↦ false, fun i ↦ (7 : ℕ).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 8192 in
theorem false_cofactor : (fun y : Fin 5 → Bool ↦ arranged (Fin.snoc y false)) =
    PEqualNP.Outside.V_meta_78974__k8.Zero6.fn :=
  funext (show ∀ y : Fin 5 → Bool,
    arranged (Fin.snoc y false) = PEqualNP.Outside.V_meta_78974__k8.Zero6.fn y from by decide +kernel)

set_option maxRecDepth 8192 in
theorem true_cofactor : (fun y : Fin 5 → Bool ↦ arranged (Fin.snoc y true)) =
    PEqualNP.Outside.V_meta_78974__k8.One6.fn :=
  funext (show ∀ y : Fin 5 → Bool,
    arranged (Fin.snoc y true) = PEqualNP.Outside.V_meta_78974__k8.One6.fn y from by decide +kernel)

theorem lower : ∀ t, HasCircuitSize 6 fn t → 8 ≤ t :=
  PEqualNP.Outside.V_meta_78974__k8.Support.split_lower fn wiring PEqualNP.Outside.V_meta_78974__k8.Zero6.fn PEqualNP.Outside.V_meta_78974__k8.One6.fn
    pin_dependency nonconstant false_cofactor true_cofactor
    PEqualNP.Outside.V_meta_78974__k8.Zero6.lower PEqualNP.Outside.V_meta_78974__k8.One6.lower

end PEqualNP.Outside.V_meta_78974__k8

theorem PEqualNP.Outside.V_meta_78974__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020425657811072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020425657811072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78974__k8.upper, PEqualNP.Outside.V_meta_78974__k8.lower⟩
