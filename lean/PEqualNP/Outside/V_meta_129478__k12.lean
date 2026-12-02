import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129478__k12

abbrev W := BitVec 120

def goal : W := (-1 : BitVec 60) ++ (0 : BitVec 60)
def sep (x : W) : BitVec 60 := ((x >>> 60) ^^^ x).setWidth 60
def norm (x : W) : W := if x[0] then ~~~x else x
abbrev isNorm (x : W) : Prop := x[0] = false

def opW (d : ℕ) (a b : W) : W :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else b &&& ~~~a

def flipD (d : ℕ) : ℕ :=
  if d = 2 then 3 else if d = 3 then 2 else d

theorem flipD_lt {d : ℕ} (hd : d < 4) : flipD d < 4 := by
  unfold flipD; split_ifs <;> omega

theorem opW_comm {d : ℕ} (hd : d < 4) (a b : W) : opW (flipD d) b a = opW d a b := by
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    simp only [opW, flipD, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]

theorem norm_zero : norm 0 = 0 := by decide
theorem norm_allOnes : norm (~~~0) = 0 := by decide
theorem norm_goal : norm goal = goal := by decide
theorem norm_not_goal : norm (~~~goal) = goal := by decide
theorem isNorm_zero : isNorm 0 := by decide
theorem isNorm_goal : isNorm goal := by decide

theorem norm_isNorm (x : W) : isNorm (norm x) := by
  unfold norm isNorm
  cases h : x[0] <;> simp [h]

theorem norm_not (x : W) : norm (~~~x) = norm x := by
  unfold norm
  cases h : x[0] <;> simp [h, BitVec.not_not]

theorem isNorm_eq_norm {x : W} (h : isNorm x) : norm x = x := by
  unfold norm; simp only [isNorm] at h; simp [h]

theorem norm_eq_cases {x a : W} (hx : norm x = a) : x = a ∨ x = ~~~a := by
  unfold norm at hx
  cases h : x[0]
  · simp [h] at hx; exact Or.inl hx
  · simp [h] at hx; right; rw [← hx, BitVec.not_not]

theorem opW_isNorm (d : ℕ) {a b : W} (ha : isNorm a) (hb : isNorm b) : isNorm (opW d a b) := by
  unfold isNorm at ha hb ⊢
  unfold opW
  split_ifs <;> simp [ha, hb]

theorem norm_and_opW {a b : W} (ha : isNorm a) (hb : isNorm b) {x y : W}
    (hx : norm x = a) (hy : norm y = b) :
    ∃ d < 4, norm (x &&& y) = opW d a b := by
  rcases norm_eq_cases hx with h1 | h1 <;> rcases norm_eq_cases hy with h2 | h2 <;> rw [h1, h2]
  · exact ⟨0, by decide, by rw [show a &&& b = opW 0 a b from rfl]; exact isNorm_eq_norm (opW_isNorm 0 ha hb)⟩
  · exact ⟨2, by decide, by rw [show a &&& ~~~b = opW 2 a b from rfl]; exact isNorm_eq_norm (opW_isNorm 2 ha hb)⟩
  · refine ⟨3, by decide, ?_⟩
    rw [BitVec.and_comm, show b &&& ~~~a = opW 3 a b from rfl]
    exact isNorm_eq_norm (opW_isNorm 3 ha hb)
  · refine ⟨1, by decide, ?_⟩
    rw [show ~~~a &&& ~~~b = ~~~(a ||| b) from BitVec.not_or.symm, norm_not]
    rw [show a ||| b = opW 1 a b from rfl]
    exact isNorm_eq_norm (opW_isNorm 1 ha hb)

def buildN (g : W) : ℕ → Finset W → Prop
  | 0, av => g ∈ av
  | k + 1, av => buildN g k av ∨
      ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ d < 4,
        let z := opW d a b
        z ≠ 0 ∧ z ∉ av ∧ buildN g k (insert z av)

def evalStep (av : List W) (st : ℕ × ℕ × ℕ) : W :=
  opW st.2.2 (av.getD st.1 0) (av.getD st.2.1 0)

def stepKey (st : ℕ × ℕ × ℕ) : ℕ :=
  st.2.1 * 1024 + st.1 * 4 + st.2.2 + 1

def SLPOK : List W → List (ℕ × ℕ × ℕ) → Prop
  | av, [] => goal ∈ av
  | av, st :: rest =>
      st.1 < st.2.1 ∧ st.2.1 < av.length ∧ st.2.2 < 4 ∧
      let z := evalStep av st
      z ≠ 0 ∧ z ∉ av ∧ SLPOK (av ++ [z]) rest

def CanonSLPOK (lastKey : ℕ) : List W → List (ℕ × ℕ × ℕ) → Prop
  | av, [] => goal ∈ av
  | av, st :: rest =>
      lastKey < stepKey st ∧
      st.1 < st.2.1 ∧ st.2.1 < av.length ∧ st.2.2 < 4 ∧
      let z := evalStep av st
      z ≠ 0 ∧ z ∉ av ∧ CanonSLPOK (stepKey st) (av ++ [z]) rest

theorem list_getD_of_mem {a : W} {l : List W} (h : a ∈ l) :
    ∃ i < l.length, l.getD i 0 = a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, heq⟩ := ih h
      exact ⟨i + 1, by simp; omega, heq⟩

theorem buildN_to_SLP {k : ℕ} : ∀ {av : List W},
    buildN goal k av.toFinset → ∃ prog : List (ℕ × ℕ × ℕ), prog.length ≤ k ∧ SLPOK av prog := by
  induction k with
  | zero =>
    intro av h
    exact ⟨[], Nat.le_refl 0, List.mem_toFinset.mp h⟩
  | succ k ih =>
    intro av h
    rcases h with skip | ⟨a, ha, b, hb, hab, d, hd, hne0, hnotmem, tail⟩
    · obtain ⟨prog, hlen, hok⟩ := ih skip
      exact ⟨prog, by omega, hok⟩
    · obtain ⟨ia, hia, haeq⟩ := list_getD_of_mem (List.mem_toFinset.mp ha)
      obtain ⟨ib, hib, hbeq⟩ := list_getD_of_mem (List.mem_toFinset.mp hb)
      have hne_idx : ia ≠ ib := fun h => hab (by rw [← haeq, ← hbeq, h])
      have hset : (av ++ [opW d a b]).toFinset = insert (opW d a b) av.toFinset := by
        ext w; simp [or_comm]
      obtain ⟨prog, hlen, hok⟩ := ih (av := av ++ [opW d a b]) (hset.symm ▸ tail)
      have hnotl : opW d a b ∉ av := fun hm => hnotmem (List.mem_toFinset.mpr hm)
      by_cases hlt : ia < ib
      · have hev : evalStep av (ia, ib, d) = opW d a b := by
          simp only [evalStep, haeq, hbeq]
        refine ⟨(ia, ib, d) :: prog, by simp; omega, hlt, hib, hd, ?_, ?_, ?_⟩
        · simpa [hev] using hne0
        · simpa [hev] using hnotl
        · simpa [hev] using hok
      · have hgt : ib < ia := by omega
        have hev : evalStep av (ib, ia, flipD d) = opW d a b := by
          simp only [evalStep, haeq, hbeq]; exact opW_comm hd a b
        refine ⟨(ib, ia, flipD d) :: prog, by simp; omega, hgt, hia, flipD_lt hd, ?_, ?_, ?_⟩
        · simpa [hev] using hne0
        · simpa [hev] using hnotl
        · simpa [hev] using hok

def bump (n idx : ℕ) : ℕ := if idx < n then idx else idx + 1

def shiftIdx (n m idx : ℕ) : ℕ :=
  if idx < n then idx
  else if idx < n + m then idx + 1
  else if idx = n + m then n
  else idx

def remapStep (f : ℕ → ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let i := f st.1
  let j := f st.2.1
  if i < j then (i, j, st.2.2) else (j, i, flipD st.2.2)

theorem evalStep_remap {f : ℕ → ℕ} {av1 av2 : List W} {st : ℕ × ℕ × ℕ}
    (h1 : av2.getD (f st.1) 0 = av1.getD st.1 0)
    (h2 : av2.getD (f st.2.1) 0 = av1.getD st.2.1 0)
    (hd : st.2.2 < 4) :
    evalStep av2 (remapStep f st) = evalStep av1 st := by
  unfold remapStep evalStep
  by_cases hlt : f st.1 < f st.2.1
  · simp only [hlt, ite_true, h1, h2]
  · simp only [hlt, ite_false, h1, h2]
    exact opW_comm hd _ _

theorem slp_not_mem_before (av0 : List W) (st_m : ℕ × ℕ × ℕ) (post : List (ℕ × ℕ × ℕ))
    (hlt_m : st_m.1 < st_m.2.1) (hhi_m : st_m.2.1 < av0.length) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (zs : List W),
      SLPOK (av0 ++ zs) (l ++ st_m :: post) →
      st_m.2.2 < 4 ∧ evalStep av0 st_m ≠ 0 ∧ evalStep av0 st_m ∉ av0 ++ zs := by
  intro l
  induction l with
  | nil =>
    intro zs ⟨_, _, hd, hne0, hnm, _⟩
    have hev : evalStep (av0 ++ zs) st_m = evalStep av0 st_m := by
      unfold evalStep
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hhi_m]
    rw [hev] at hne0 hnm
    exact ⟨hd, hne0, hnm⟩
  | cons s r ih =>
    intro zs ⟨_, _, _, _, _, htail⟩
    have h := ih (zs ++ [evalStep (av0 ++ zs) s]) (by simpa [List.append_assoc] using htail)
    exact ⟨h.1, h.2.1, fun hm => h.2.2 (by rw [← List.append_assoc]; exact List.mem_append_left _ hm)⟩

theorem slp_suffix_transfer {f : ℕ → ℕ} {n : ℕ}
    (hbij : ∀ i < n, f i < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hid : ∀ i, n ≤ i → f i = i) :
    ∀ (post : List (ℕ × ℕ × ℕ)) (av1 av2 : List W),
      av1.length = av2.length → n ≤ av1.length →
      (∀ i < av1.length, av2.getD (f i) 0 = av1.getD i 0) →
      (∀ w, w ∈ av2 ↔ w ∈ av1) →
      SLPOK av1 post → SLPOK av2 (post.map (remapStep f)) := by
  intro post
  induction post with
  | nil =>
    intro av1 av2 _ _ _ hmem hok
    exact (hmem goal).mpr hok
  | cons st rest ih =>
    intro av1 av2 hlen hge hget hmem ⟨hlt, hhi, hd, hne0, hnotmem, htail⟩
    have hf_lt : ∀ i < av1.length, f i < av2.length := by
      intro i hi
      by_cases hn : i < n
      · have := hbij i hn; omega
      · rw [hid i (by omega)]; omega
    have hf_inj : ∀ i j, i < av1.length → j < av1.length → f i = f j → i = j := by
      intro i j hi hj heq
      by_cases hni : i < n <;> by_cases hnj : j < n
      · exact hinj i j hni hnj heq
      · have := hbij i hni; rw [hid j (by omega)] at heq; omega
      · have := hbij j hnj; rw [hid i (by omega)] at heq; omega
      · rw [hid i (by omega), hid j (by omega)] at heq; exact heq
    have hfne : f st.1 ≠ f st.2.1 := fun h => Nat.ne_of_lt hlt (hf_inj _ _ (by omega) hhi h)
    have hfi : f st.1 < av2.length := hf_lt st.1 (by omega)
    have hfj : f st.2.1 < av2.length := hf_lt st.2.1 hhi
    have hev : evalStep av2 (remapStep f st) = evalStep av1 st :=
      evalStep_remap (hget st.1 (by omega)) (hget st.2.1 hhi) hd
    have hst_lt : (remapStep f st).1 < (remapStep f st).2.1 := by
      unfold remapStep; by_cases h : f st.1 < f st.2.1
      · simp [h]
      · simp [h]; omega
    have hst_hi : (remapStep f st).2.1 < av2.length := by
      unfold remapStep; by_cases h : f st.1 < f st.2.1 <;> simp [h, hfi, hfj]
    have hst_d : (remapStep f st).2.2 < 4 := by
      unfold remapStep; by_cases h : f st.1 < f st.2.1 <;> simp [h, hd, flipD_lt hd]
    refine ⟨hst_lt, hst_hi, hst_d, ?_, ?_, ?_⟩
    · rw [hev]; exact hne0
    · rw [hev]; intro hm; exact hnotmem ((hmem _).mp hm)
    · rw [hev]
      apply ih (av1 ++ [evalStep av1 st]) (av2 ++ [evalStep av1 st]) (by simp [hlen]) (by simp; omega)
      · intro i hi
        by_cases hilt : i < av1.length
        · have hfi' : f i < av2.length := hf_lt i hilt
          rw [List.getD_append _ _ _ _ hfi', List.getD_append _ _ _ _ hilt]
          exact hget i hilt
        · have heqi : i = av1.length := by simp at hi; omega
          subst heqi
          rw [hid av1.length hge, hlen, List.getD_append_right _ _ _ _ (Nat.le_refl _),
            ← hlen, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
      · intro w; simp [hmem w]
      · exact htail

theorem bump_getD (av0 zs : List W) (zm : W) (i : ℕ) :
    (av0 ++ [zm] ++ zs).getD (bump av0.length i) 0 = (av0 ++ zs).getD i 0 := by
  unfold bump
  by_cases hi : i < av0.length
  · simp only [hi, ite_true]
    rw [List.append_assoc, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
  · simp only [hi, ite_false]
    rw [List.append_assoc, List.getD_append_right av0 ([zm] ++ zs) _ _ (by omega),
      List.getD_append_right av0 zs _ _ (by omega)]
    have hsub : i + 1 - av0.length = (i - av0.length) + 1 := by omega
    rw [hsub, List.singleton_append, List.getD_cons_succ]

theorem slp_prefix_insert (av0 : List W) (zm : W) (st_m : ℕ × ℕ × ℕ) (post : List (ℕ × ℕ × ℕ))
    (hzm : zm = evalStep av0 st_m) (hlt_m : st_m.1 < st_m.2.1) (hhi_m : st_m.2.1 < av0.length) :
    ∀ (pre : List (ℕ × ℕ × ℕ)) (zs : List W),
      SLPOK (av0 ++ zs) (pre ++ st_m :: post) →
      SLPOK (av0 ++ [zm] ++ zs) (pre.map (remapStep (bump av0.length)) ++ post.map (remapStep (shiftIdx av0.length (zs.length + pre.length)))) := by
  intro pre
  induction pre with
  | nil =>
    intro zs hok
    simp only [List.nil_append, List.map_nil] at hok ⊢
    rcases hok with ⟨_, _, _, _, _, htail⟩
    have hev_eq : evalStep (av0 ++ zs) st_m = zm := by
      rw [hzm]; unfold evalStep
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hhi_m]
    rw [hev_eq] at htail
    let n := av0.length
    let M := n + zs.length + 1
    apply slp_suffix_transfer (f := shiftIdx n zs.length) (n := M) (av1 := av0 ++ zs ++ [zm])
    · intro i hi; unfold shiftIdx
      by_cases h1 : i < n
      · simp [h1]; omega
      · by_cases h2 : i < n + zs.length
        · simp [h1, h2]; omega
        · by_cases h3 : i = n + zs.length
          · simp [h3]; omega
          · simp [h1, h2, h3]; omega
    · intro i j hi hj heq
      unfold shiftIdx at heq
      split_ifs at heq <;> omega
    · intro i hi; unfold shiftIdx
      have h1 : ¬ i < n := by omega
      have h2 : ¬ i < n + zs.length := by omega
      have h3 : i ≠ n + zs.length := by omega
      simp [h1, h2, h3]
    · simp
    · simp [M, n]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      unfold shiftIdx
      by_cases h1 : i < n
      · simp only [h1, ite_true]
        rw [List.append_assoc, List.getD_append _ _ _ _ h1,
            List.append_assoc, List.getD_append _ _ _ _ h1]
      · by_cases h2 : i < n + zs.length
        · simp only [h1, h2, ite_false, ite_true]
          rw [List.append_assoc, List.getD_append_right av0 ([zm] ++ zs) _ _ (by omega)]
          rw [List.getD_append (av0 ++ zs) [zm] _ _ (by simp; omega)]
          rw [List.getD_append_right av0 zs _ _ (by omega)]
          have hsub : i + 1 - av0.length = (i - av0.length) + 1 := by omega
          rw [hsub, List.singleton_append, List.getD_cons_succ]
        · have h3 : i = n + zs.length := by omega
          simp only [h1, h2, ite_false]
          simp only [h3, ite_true]
          rw [List.append_assoc, List.getD_append_right av0 ([zm] ++ zs) _ _ (by omega),
            show n - av0.length = 0 from Nat.sub_self _, List.singleton_append, List.getD_cons_zero]
          rw [List.getD_append_right (av0 ++ zs) [zm] _ _ (by simp [n]), List.length_append,
            show n + zs.length - (av0.length + zs.length) = 0 from Nat.sub_self _, List.getD_cons_zero]
    · intro w; simp; tauto
    · exact htail
  | cons st rest ih =>
    intro zs ⟨hlt, hhi, hd, hne0, hnotmem, htail⟩
    have hnot_after := slp_not_mem_before av0 st_m post hlt_m hhi_m rest (zs ++ [evalStep (av0 ++ zs) st])
      (by simpa [List.append_assoc] using htail)
    have hne_zm : evalStep (av0 ++ zs) st ≠ zm := by
      intro heq
      apply hnot_after.2.2
      rw [← hzm, ← heq]; simp
    have hbump_lt : bump av0.length st.1 < bump av0.length st.2.1 := by
      unfold bump; split_ifs <;> omega
    have hbump_hi : bump av0.length st.2.1 < (av0 ++ [zm] ++ zs).length := by
      unfold bump; simp at hhi ⊢; split_ifs <;> omega
    have hrem : remapStep (bump av0.length) st = (bump av0.length st.1, bump av0.length st.2.1, st.2.2) := by
      unfold remapStep; simp [hbump_lt]
    have hev : evalStep (av0 ++ [zm] ++ zs) (remapStep (bump av0.length) st) = evalStep (av0 ++ zs) st :=
      evalStep_remap (bump_getD av0 zs zm st.1) (bump_getD av0 zs zm st.2.1) hd
    simp only [List.map_cons, List.cons_append]
    refine ⟨by rw [hrem]; exact hbump_lt, by rw [hrem]; exact hbump_hi, by rw [hrem]; exact hd, ?_, ?_, ?_⟩
    · rw [hev]; exact hne0
    · rw [hev]
      intro hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (h1 | h2) | h3
      · exact hnotmem (List.mem_append_left _ h1)
      · exact hne_zm h2
      · exact hnotmem (List.mem_append_right _ h3)
    · rw [hev]
      have hlen_eq : zs.length + (rest.length + 1) = (zs ++ [evalStep (av0 ++ zs) st]).length + rest.length := by
        simp; omega
      simp only [List.length_cons]
      rw [hlen_eq]
      have hih := ih (zs ++ [evalStep (av0 ++ zs) st]) (by simpa [List.append_assoc] using htail)
      simpa [List.append_assoc] using hih

theorem pick_min_ready (n : ℕ) : ∀ (prog : List (ℕ × ℕ × ℕ)),
    (∃ st ∈ prog, st.2.1 < n) →
    ∃ pre st post, prog = pre ++ st :: post ∧ st.2.1 < n ∧
      ∀ st' ∈ pre ++ post, st'.2.1 < n → stepKey st ≤ stepKey st'
  | [], h => by obtain ⟨_, hm, _⟩ := h; simp at hm
  | a :: t, h => by
    by_cases ht : ∃ st ∈ t, st.2.1 < n
    · obtain ⟨pre, st, post, heq, hst, hmin⟩ := pick_min_ready n t ht
      by_cases ha : a.2.1 < n
      · by_cases hle : stepKey a ≤ stepKey st
        · refine ⟨[], a, t, rfl, ha, fun st' hst' hr' => ?_⟩
          rw [heq] at hst'
          simp only [List.nil_append, List.mem_append, List.mem_cons] at hst'
          rcases hst' with h1 | rfl | h2
          · exact hle.trans (hmin st' (List.mem_append_left _ h1) hr')
          · exact hle
          · exact hle.trans (hmin st' (List.mem_append_right _ h2) hr')
        · refine ⟨a :: pre, st, post, by simp [heq], hst, fun st' hst' hr' => ?_⟩
          simp only [List.cons_append, List.mem_cons] at hst'
          rcases hst' with rfl | hrest
          · omega
          · exact hmin st' hrest hr'
      · refine ⟨a :: pre, st, post, by simp [heq], hst, fun st' hst' hr' => ?_⟩
        simp only [List.cons_append, List.mem_cons] at hst'
        rcases hst' with rfl | hrest
        · exact absurd hr' ha
        · exact hmin st' hrest hr'
    · obtain ⟨st0, hmem0, hr0⟩ := h
      rcases List.mem_cons.mp hmem0 with rfl | hmemt
      · refine ⟨[], st0, t, rfl, hr0, fun st' hst' hr' => ?_⟩
        exact False.elim (ht ⟨st', hst', hr'⟩)
      · exact False.elim (ht ⟨st0, hmemt, hr0⟩)

theorem slp_step_lt_of_ready {av : List W} {pre post : List (ℕ × ℕ × ℕ)} {st : ℕ × ℕ × ℕ}
    (hok : SLPOK av (pre ++ st :: post)) : st.1 < st.2.1 ∧ st.2.2 < 4 := by
  induction pre generalizing av with
  | nil => exact ⟨hok.1, hok.2.2.1⟩
  | cons a r ih => exact ih hok.2.2.2.2.2

theorem remap_bump_ready {n : ℕ} {st : ℕ × ℕ × ℕ} (hlt : st.1 < st.2.1) :
    (remapStep (bump n) st).2.1 < n + 1 → st.2.1 < n ∧ remapStep (bump n) st = st := by
  intro hr
  have hblt : bump n st.1 < bump n st.2.1 := by unfold bump; split_ifs <;> omega
  have hrem : remapStep (bump n) st = (bump n st.1, bump n st.2.1, st.2.2) := by
    unfold remapStep; simp [hblt]
  rw [hrem] at hr ⊢
  simp only at hr
  have h1 : st.2.1 < n := by unfold bump at hr; split_ifs at hr <;> omega
  have h2 : st.1 < n := by omega
  simp [bump, h1, h2]

theorem remap_shift_ready {n m : ℕ} {st : ℕ × ℕ × ℕ} (hlt : st.1 < st.2.1) :
    (remapStep (shiftIdx n m) st).2.1 < n → st.2.1 < n ∧ remapStep (shiftIdx n m) st = st := by
  intro hr
  unfold remapStep at hr ⊢
  by_cases hcmp : shiftIdx n m st.1 < shiftIdx n m st.2.1
  · simp only [hcmp, ite_true] at hr ⊢
    have hj : st.2.1 < n := by unfold shiftIdx at hr; split_ifs at hr <;> omega
    have hi : st.1 < n := by omega
    simp [shiftIdx, hi, hj]
  · simp only [hcmp, ite_false] at hr ⊢
    have hi : st.1 < n := by unfold shiftIdx at hr; split_ifs at hr <;> omega
    have hsi : shiftIdx n m st.1 = st.1 := by unfold shiftIdx; simp [hi]
    rw [hsi] at hcmp
    have hj : shiftIdx n m st.2.1 ≤ st.1 := by omega
    have hjlt : st.2.1 < n := by unfold shiftIdx at hj; split_ifs at hj <;> omega
    have hsj : shiftIdx n m st.2.1 = st.2.1 := by unfold shiftIdx; simp [hjlt]
    rw [hsj] at hj; omega

theorem slp_all_lt {av : List W} {prog : List (ℕ × ℕ × ℕ)} (hok : SLPOK av prog) :
    ∀ st ∈ prog, st.1 < st.2.1 ∧ st.2.2 < 4 := by
  induction prog generalizing av with
  | nil => intro _ h; simp at h
  | cons a r ih =>
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hr
    · exact ⟨hok.1, hok.2.2.1⟩
    · exact ih hok.2.2.2.2.2 st hr

theorem slp_to_canon : ∀ (L : ℕ) (lastKey : ℕ) (av : List W) (prog : List (ℕ × ℕ × ℕ)),
    prog.length ≤ L → av.length + prog.length ≤ 256 →
    SLPOK av prog →
    (∀ st ∈ prog, st.2.1 < av.length → lastKey < stepKey st) →
    (∀ j, av.length ≤ j → lastKey < j * 1024 + 1) →
    ∃ cprog, cprog.length ≤ prog.length ∧ CanonSLPOK lastKey av cprog
  | 0, _, av, prog, hL, _, hok, _, _ => by
    cases prog with
    | nil => exact ⟨[], Nat.le_refl 0, hok⟩
    | cons _ _ => simp at hL
  | L + 1, lastKey, av, prog, hL, hsmall, hok, hready, hhi => by
    cases prog with
    | nil => exact ⟨[], Nat.le_refl 0, hok⟩
    | cons s0 rest0 =>
      have hex : ∃ st ∈ s0 :: rest0, st.2.1 < av.length := ⟨s0, List.mem_cons_self, hok.2.1⟩
      obtain ⟨pre, st_m, post, heq, hhi_m, hmin⟩ := pick_min_ready av.length (s0 :: rest0) hex
      have hok_eq : SLPOK av (pre ++ st_m :: post) := heq ▸ hok
      have hlt_m_d := slp_step_lt_of_ready hok_eq
      have hlt_m : st_m.1 < st_m.2.1 := hlt_m_d.1
      have hd_m : st_m.2.2 < 4 := hlt_m_d.2
      have hnm := slp_not_mem_before av st_m post hlt_m hhi_m pre [] (by simpa using hok_eq)
      let zm := evalStep av st_m
      have hlk : lastKey < stepKey st_m := hready st_m (by rw [heq]; simp) hhi_m
      let tail_prog := pre.map (remapStep (bump av.length)) ++ post.map (remapStep (shiftIdx av.length pre.length))
      have htail_ok : SLPOK (av ++ [zm]) tail_prog := by
        have h := slp_prefix_insert av zm st_m post rfl hlt_m hhi_m pre [] (by simpa using hok_eq)
        simpa [tail_prog] using h
      have htail_len : tail_prog.length = rest0.length := by
        have hl : (s0 :: rest0).length = (pre ++ st_m :: post).length := congrArg List.length heq
        simp only [tail_prog, List.length_append, List.length_map, List.length_cons] at hl ⊢
        omega
      have hall_orig := slp_all_lt hok_eq
      have hhi' : ∀ j, (av ++ [zm]).length ≤ j → stepKey st_m < j * 1024 + 1 := by
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        unfold stepKey
        have hst1 : st_m.1 < 256 := by omega
        omega
      have hready' : ∀ st' ∈ tail_prog, st'.2.1 < (av ++ [zm]).length → stepKey st_m < stepKey st' := by
        intro st' hst' hr'
        simp only [List.length_append, List.length_singleton] at hr'
        by_cases hlt_n : st'.2.1 < av.length
        · have horig : st' ∈ pre ++ post := by
            simp only [tail_prog, List.mem_append, List.mem_map] at hst'
            rcases hst' with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · have hsl := hall_orig s (by simp [hs])
              have hrb := remap_bump_ready hsl.1 (by omega)
              rw [hrb.2]; exact List.mem_append_left _ hs
            · have hsl := hall_orig s (by simp [hs])
              have hrs := remap_shift_ready hsl.1 hlt_n
              rw [hrs.2]; exact List.mem_append_right _ hs
          have hle := hmin st' horig hlt_n
          have hst'_lt := slp_all_lt htail_ok st' hst'
          by_cases hsame : stepKey st_m = stepKey st'
          · have heq_st : st' = st_m := by
              obtain ⟨i1, j1, d1⟩ := st_m
              obtain ⟨i2, j2, d2⟩ := st'
              unfold stepKey at hsame
              simp only at hlt_m hhi_m hd_m hlt_n hst'_lt hsame ⊢
              have : i1 < 256 := by omega
              have : i2 < 256 := by omega
              have : j1 = j2 := by omega
              have : i1 = i2 := by omega
              have : d1 = d2 := by omega
              simp [*]
            rw [heq_st] at hst'
            obtain ⟨t1, t2, hsplit⟩ := List.append_of_mem hst'
            have hcontra := slp_not_mem_before (av ++ [zm]) st_m t2 hlt_m (by simp; omega) t1 [] (by simpa [hsplit] using htail_ok)
            have hev_same : evalStep (av ++ [zm]) st_m = zm := by
              unfold zm; unfold evalStep
              rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hhi_m]
            rw [hev_same] at hcontra
            exact False.elim (hcontra.2.2 (by simp))
          · omega
        · have hge : st'.2.1 ≥ av.length := by omega
          unfold stepKey
          have hst1 : st_m.1 < 256 := by omega
          omega
      obtain ⟨cprog, hclen, hcok⟩ := slp_to_canon L (stepKey st_m) (av ++ [zm]) tail_prog
        (by simp at hL; omega) (by simp at hsmall ⊢; omega) htail_ok hready' hhi'
      exact ⟨st_m :: cprog, by simp; omega, hlk, hlt_m, hhi_m, hd_m, hnm.2.1, by simpa using hnm.2.2, hcok⟩

abbrev TW := W × ℕ

def tagFrom : ℕ → List W → List TW
  | _, [] => []
  | t, w :: ws => (w, t) :: tagFrom (t + 1) ws

theorem tagFrom_length (t : ℕ) (ws : List W) : (tagFrom t ws).length = ws.length := by
  induction ws generalizing t with
  | nil => rfl
  | cons _ _ ih => simp [tagFrom, ih]

theorem tagFrom_mem_iff {t : ℕ} {ws : List W} {p : TW} :
    p ∈ tagFrom t ws ↔ ∃ i < ws.length, p = (ws.getD i 0, t + i) := by
  induction ws generalizing t with
  | nil => simp [tagFrom]
  | cons w rest ih =>
    simp only [tagFrom, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp; omega, by simp; omega⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; simp
      | succ i => right; exact ⟨i, by simp at hi; omega, by simp; omega⟩

theorem tagFrom_append_singleton (t : ℕ) (ws : List W) (z : W) :
    tagFrom t (ws ++ [z]) = tagFrom t ws ++ [(z, t + ws.length)] := by
  induction ws generalizing t with
  | nil => simp [tagFrom]
  | cons w rest ih => simp [tagFrom, ih, Nat.add_assoc, Nat.add_comm]

theorem tagFrom_nodup (t : ℕ) (ws : List W) : (tagFrom t ws).Nodup := by
  induction ws generalizing t with
  | nil => simp [tagFrom]
  | cons w rest ih =>
    simp only [tagFrom, List.nodup_cons]
    refine ⟨?_, ih (t + 1)⟩
    intro hm
    obtain ⟨i, _, heq⟩ := tagFrom_mem_iff.mp hm
    have := congrArg Prod.snd heq
    omega

def cliveAny (lastKey minTag : ℕ) : ℕ → Finset TW → Prop
  | 0, s => ∃ t, s = {(goal, t)}
  | k + 1, s => cliveAny lastKey minTag k s ∨
      ∃ a ∈ s, ∃ b ∈ s, a.2 < b.2 ∧ ∃ d < 4,
        let pk := b.2 * 1024 + a.2 * 4 + d + 1
        lastKey < pk ∧
        let z := opW d a.1 b.1
        z ≠ 0 ∧ (∀ u ∈ s, u.1 ≠ z) ∧
        ∃ tnew, minTag ≤ tnew ∧ tnew < 256 ∧
        ∃ rest : Finset TW, s = insert a (insert b rest) ∧
          cliveAny pk (tnew + 1) k (insert (z, tnew) rest)

theorem cliveAny_mono {lk1 lk2 mt1 mt2 k : ℕ} {s : Finset TW}
    (hlk : lk1 ≤ lk2) (hmt : mt1 ≤ mt2) (h : cliveAny lk2 mt2 k s) :
    cliveAny lk1 mt1 k s := by
  induction k generalizing lk1 lk2 mt1 mt2 s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfresh, tnew, htnew, ht256, rest, hs, tail⟩
    · exact Or.inl (ih hlk hmt skip)
    · exact Or.inr ⟨a, ha, b, hb, hlt, d, hd, by omega, hz0, hfresh, tnew, by omega, ht256, rest, hs, tail⟩

theorem canon_compress_raw : ∀ (prog : List (ℕ × ℕ × ℕ)) (lastKey : ℕ) (av : List W),
    av.length + prog.length ≤ 256 →
    CanonSLPOK lastKey av prog →
    ∃ s ⊆ (tagFrom 0 av).toFinset, cliveAny lastKey av.length prog.length s
  | [], _, av, _, hok => by
    obtain ⟨i, hi, heq⟩ := list_getD_of_mem hok
    have hmem : (goal, i) ∈ (tagFrom 0 av).toFinset := by
      rw [List.mem_toFinset, tagFrom_mem_iff]
      exact ⟨i, hi, by rw [heq]; simp⟩
    exact ⟨{(goal, i)}, Finset.singleton_subset_iff.mpr hmem, ⟨i, rfl⟩⟩
  | st :: rest_p, lastKey, av, hsmall, ⟨hlk, hlt, hhi, hd, hne0, hnotmem, htail⟩ => by
    let z := evalStep av st
    obtain ⟨t, ht_sub, hrun⟩ := canon_compress_raw rest_p (stepKey st) (av ++ [z]) (by simp at hsmall ⊢; omega) htail
    have htf : (tagFrom 0 (av ++ [z])).toFinset = insert (z, av.length) (tagFrom 0 av).toFinset := by
      rw [tagFrom_append_singleton]; ext p; simp
    rw [htf] at ht_sub
    by_cases hsub : t ⊆ (tagFrom 0 av).toFinset
    · exact ⟨t, hsub, Or.inl (cliveAny_mono (Nat.le_of_lt hlk) (by simp) hrun)⟩
    · have hzmem : (z, av.length) ∈ t := by
        by_contra hn
        apply hsub
        intro u hu
        rcases Finset.mem_insert.mp (ht_sub hu) with rfl | ok
        · exact False.elim (hn hu)
        · exact ok
      let rest := t.erase (z, av.length)
      have hrest : rest ⊆ (tagFrom 0 av).toFinset := by
        intro u hu
        have hu' := Finset.mem_erase.mp hu
        exact (Finset.mem_insert.mp (ht_sub hu'.2)).resolve_left hu'.1
      let a : TW := (av.getD st.1 0, st.1)
      let b : TW := (av.getD st.2.1 0, st.2.1)
      have ha_av : a ∈ (tagFrom 0 av).toFinset := by
        rw [List.mem_toFinset, tagFrom_mem_iff]; exact ⟨st.1, by omega, by simp [a]⟩
      have hb_av : b ∈ (tagFrom 0 av).toFinset := by
        rw [List.mem_toFinset, tagFrom_mem_iff]; exact ⟨st.2.1, hhi, by simp [b]⟩
      let s := insert a (insert b rest)
      have hs : s ⊆ (tagFrom 0 av).toFinset := Finset.insert_subset ha_av (Finset.insert_subset hb_av hrest)
      have hfresh : ∀ u ∈ s, u.1 ≠ z := by
        intro u hu hequ
        have hu_av := List.mem_toFinset.mp (hs hu)
        obtain ⟨idx, hidx, hpeq⟩ := tagFrom_mem_iff.mp hu_av
        have hu1 : u.1 = av.getD idx 0 := by rw [hpeq]
        have hin : av.getD idx 0 ∈ av := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        rw [← hu1, hequ] at hin
        exact hnotmem hin
      refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hlt, st.2.2, hd, hlk, hne0, hfresh,
        av.length, Nat.le_refl _, by simp at hsmall; omega, rest, rfl, ?_⟩⟩
      have heq_t : insert (opW st.2.2 a.1 b.1, av.length) rest = t := by
        simpa [rest, z, evalStep, a, b] using Finset.insert_erase hzmem
      rw [heq_t]
      simpa [a, b, stepKey] using hrun

def clive (lastKey nextTag : ℕ) : ℕ → Finset TW → Prop
  | 0, s => ∃ t, s = {(goal, t)}
  | k + 1, s => clive lastKey nextTag k s ∨
      ∃ a ∈ s, ∃ b ∈ s, a.2 < b.2 ∧ ∃ d < 4,
        let pk := b.2 * 1024 + a.2 * 4 + d + 1
        lastKey < pk ∧
        let z := opW d a.1 b.1
        z ≠ 0 ∧ (∀ u ∈ s, u.1 ≠ z) ∧
        ∃ rest : Finset TW, s = insert a (insert b rest) ∧
          clive pk (nextTag + 1) k (insert (z, nextTag) rest)

set_option maxRecDepth 8000 in
theorem cliveAny_reindex {k : ℕ} : ∀ {lk lk' mt nt : ℕ} {s : Finset TW} {φ : ℕ → ℕ},
    nt + k ≤ 256 →
    (∀ u ∈ s, u.2 < mt ∧ u.2 < 256) →
    (∀ u ∈ s, φ u.2 < nt) →
    (∀ u ∈ s, ∀ v ∈ s, u.2 < v.2 → φ u.2 < φ v.2) →
    (∀ u ∈ s, ∀ v ∈ s, u.2 < v.2 → ∀ d < 4,
      lk < v.2 * 1024 + u.2 * 4 + d + 1 → lk' < φ v.2 * 1024 + φ u.2 * 4 + d + 1) →
    cliveAny lk mt k s →
    clive lk' nt k (s.image (fun p => (p.1, φ p.2))) := by
  induction k with
  | zero =>
    intro _ _ _ _ s φ _ _ _ _ _ h
    obtain ⟨t, rfl⟩ := h
    exact ⟨φ t, by simp⟩
  | succ k ih =>
    intro lk lk' mt nt s φ hnt hs_lt hφ_lt hφ_mono hφ_lk h
    rcases h with skip | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfresh, tnew, htnew, ht256, rest, hs, tail⟩
    · exact Or.inl (ih (by omega) hs_lt hφ_lt hφ_mono hφ_lk skip)
    · let a' : TW := (a.1, φ a.2)
      let b' : TW := (b.1, φ b.2)
      let rest' : Finset TW := rest.image (fun p => (p.1, φ p.2))
      have ha'_in : a' ∈ s.image (fun p => (p.1, φ p.2)) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hb'_in : b' ∈ s.image (fun p => (p.1, φ p.2)) := Finset.mem_image.mpr ⟨b, hb, rfl⟩
      have hlt' : a'.2 < b'.2 := hφ_mono a ha b hb hlt
      have hpk' : lk' < b'.2 * 1024 + a'.2 * 4 + d + 1 := hφ_lk a ha b hb hlt d hd hpk
      have hfresh' : ∀ u ∈ s.image (fun p => (p.1, φ p.2)), u.1 ≠ opW d a'.1 b'.1 := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        exact hfresh v hv
      have hs_img : s.image (fun p => (p.1, φ p.2)) = insert a' (insert b' rest') := by
        rw [hs]; simp [rest', a', b']
      let φ' : ℕ → ℕ := fun x => if x = tnew then nt else φ x
      have hrest_sub : ∀ u ∈ rest, u ∈ s := fun u hu => by rw [hs]; simp [hu]
      have hrest_ne : ∀ u ∈ rest, u.2 ≠ tnew := fun u hu => by
        have := (hs_lt u (hrest_sub u hu)).1; omega
      have htail_img : (insert (opW d a.1 b.1, tnew) rest).image (fun p => (p.1, φ' p.2)) =
          insert (opW d a'.1 b'.1, nt) rest' := by
        rw [Finset.image_insert]
        simp only [φ', ite_true, a', b']
        congr 1
        ext p
        simp only [rest', Finset.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp [hrest_ne u hu]⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp [hrest_ne u hu]⟩
      refine Or.inr ⟨a', ha'_in, b', hb'_in, hlt', d, hd, hpk', hz0, hfresh', rest', hs_img, ?_⟩
      rw [← htail_img]
      apply ih (lk := b.2 * 1024 + a.2 * 4 + d + 1) (lk' := b'.2 * 1024 + a'.2 * 4 + d + 1)
        (mt := tnew + 1) (nt := nt + 1) (φ := φ') (by omega)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨by omega, ht256⟩
        · have := hs_lt u (hrest_sub u hu); exact ⟨by omega, this.2⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp [φ']
        · have := hφ_lt u (hrest_sub u hu); simp [φ', hrest_ne u hu]; omega
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · omega
          · simp only [φ', ite_true, hrest_ne u hu, ite_false]
            exact hφ_lt u (hrest_sub u hu)
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · have := (hs_lt v (hrest_sub v hv)).1; omega
          · simp only [φ', hrest_ne u hu, hrest_ne v hv, ite_false]
            exact hφ_mono u (hrest_sub u hu) v (hrest_sub v hv) huv
      · intro u hu v hv huv d' hd' hgt
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · omega
          · simp only [φ', ite_true, hrest_ne u hu, ite_false]
            have hba : φ b.2 < nt := hφ_lt b hb
            have haa : φ a.2 < nt := hφ_lt a ha
            have : φ a.2 < 256 := by omega
            change φ b.2 * 1024 + φ a.2 * 4 + d + 1 < nt * 1024 + φ u.2 * 4 + d' + 1
            omega
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · have := (hs_lt v (hrest_sub v hv)).1; omega
          · simp only [φ', hrest_ne u hu, hrest_ne v hv, ite_false]
            have hua := (hs_lt u (hrest_sub u hu)).2
            have hva := (hs_lt v (hrest_sub v hv)).2
            have haa := (hs_lt a ha).2
            have hba := (hs_lt b hb).2
            have hφa : φ a.2 < 256 := by have := hφ_lt a ha; omega
            have hφu : φ u.2 < 256 := by have := hφ_lt u (hrest_sub u hu); omega
            change φ b.2 * 1024 + φ a.2 * 4 + d + 1 < φ v.2 * 1024 + φ u.2 * 4 + d' + 1
            by_cases hbv : b.2 < v.2
            · have := hφ_mono b hb v (hrest_sub v hv) hbv; omega
            · have hbv_eq : b.2 = v.2 := by omega
              have hφbv : φ b.2 = φ v.2 := congrArg φ hbv_eq
              by_cases hau : a.2 < u.2
              · have := hφ_mono a ha u (hrest_sub u hu) hau; omega
              · have hau_eq : a.2 = u.2 := by omega
                have hφau : φ a.2 = φ u.2 := congrArg φ hau_eq
                omega
      · exact tail

theorem clive_card {lk nt k : ℕ} {s : Finset TW} (h : clive lk nt k s) : s.card ≤ k + 1 := by
  induction k generalizing lk nt s with
  | zero => obtain ⟨t, rfl⟩ := h; simp
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfresh, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : (opW d a.1 b.1, nt) ∉ rest := fun hm =>
        hfresh (opW d a.1 b.1, nt) (by simp [hm]) rfl
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      omega

def differs (i : Fin 60) (w : W) : Prop :=
  w.getLsbD (60 + i.val) ≠ w.getLsbD i.val

theorem opW_differs (i : Fin 60) (d : ℕ) (a b : W) (hd : differs i (opW d a b)) :
    differs i a ∨ differs i b := by
  by_contra! fail
  obtain ⟨ha, hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 60 + i.val < 120 := by omega
  have hi' : i.val < 120 := by omega
  have ha' : a[60 + i.val] = a[i.val] := by simpa [BitVec.getLsbD_eq_getElem, hi, hi'] using ha
  have hb' : b[60 + i.val] = b[i.val] := by simpa [BitVec.getLsbD_eq_getElem, hi, hi'] using hb
  unfold opW
  split_ifs <;> simp [BitVec.getLsbD_eq_getElem, hi, hi', ha', hb']

theorem clive_separates (i : Fin 60) {lk nt k : ℕ} {s : Finset TW} (h : clive lk nt k s) :
    ∃ p ∈ s, differs i p.1 := by
  have hdg : ∀ j : Fin 60, differs j goal := by unfold differs; decide +kernel
  induction k generalizing lk nt s with
  | zero => obtain ⟨t, rfl⟩ := h; exact ⟨(goal, t), by simp, hdg i⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfresh, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨p, hp, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rcases opW_differs i d a.1 b.1 hD with h1 | h2
        · exact ⟨a, ha, h1⟩
        · exact ⟨b, hb, h2⟩
      · exact ⟨p, by simp [hp], hD⟩

def cutsTW (ws : List TW) : BitVec 60 := ws.foldr (fun w v => sep w.1 ||| v) 0

theorem cutsTW_spec (ws : List TW) (i : Fin 60) :
    (cutsTW ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w.1 := by
  induction ws with
  | nil => simp [cutsTW]
  | cons a rest ih =>
    change (sep a.1 ||| cutsTW rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cutsTW_full {lk nt k : ℕ} {ws : List TW} (h : clive lk nt k ws.toFinset) :
    cutsTW ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := clive_separates ⟨j, hj⟩ h
  have hbit := (cutsTW_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cutsTW ws)[j] = (BitVec.allOnes 60)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem first_clive {lk nt k : ℕ} {s : Finset TW} (h : clive lk nt (k + 1) s) :
    (∃ t, s = {(goal, t)}) ∨
    ∃ a ∈ s, ∃ b ∈ s, a.2 < b.2 ∧ ∃ d < 4,
      let pk := b.2 * 1024 + a.2 * 4 + d + 1
      lk < pk ∧
      let z := opW d a.1 b.1
      z ≠ 0 ∧ (∀ u ∈ s, u.1 ≠ z) ∧
      ∃ rest : Finset TW, s = insert a (insert b rest) ∧
        clive pk (nt + 1) k (insert (z, nt) rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfr, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfr, r, hs, Or.inl tail⟩
    · exact Or.inr step

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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

def keepChoices (a b : TW) (r : List TW) : List (List TW) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List TW} {a b : TW} {needed : Finset TW}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v; simp [hp.mem_iff]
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

theorem singleton_list_TW {ws : List TW} {t : ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {(goal, t)}) :
    ws = [(goal, t)] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def isGoalTW : List TW → Bool
  | [p] => p.1 == goal
  | _ => false

def hasValTW (z : W) (ws : List TW) : Bool :=
  ws.any (fun u => u.1 == z)

def check1W (lk : ℕ) : List TW → Bool
  | [x, y] =>
    let a := if x.2 < y.2 then x else y
    let b := if x.2 < y.2 then y else x
    let bk := b.2 * 1024 + a.2 * 4 + 1
    decide (lk < bk + 3) &&
    ((decide (lk < bk) && (a.1 &&& b.1 == goal)) ||
     (decide (lk < bk + 1) && (a.1 ||| b.1 == goal)) ||
     (decide (lk < bk + 2) && (a.1 &&& ~~~b.1 == goal)) ||
     (b.1 &&& ~~~a.1 == goal))
  | _ => false

def tryW (extra nextTag pk : ℕ) (next : ℕ → ℕ → ℕ → List TW → Bool) (base : BitVec 60)
    (a b : TW) (r : List TW) (w : W) : Bool :=
  let v := sep w ||| base
  let ok0 := (v == -1)
  let ok1a := (extra != 0) && (v ||| sep a.1 == -1)
  let ok1b := (extra != 0) && (v ||| sep b.1 == -1)
  let ok2 := (extra ≥ 2) && (v ||| sep a.1 ||| sep b.1 == -1)
  if !(ok0 || ok1a || ok1b || ok2) then false
  else if (w == 0) || (a.1 == w) || (b.1 == w) || hasValTW w r then false
  else
    let wn : TW := (w, nextTag)
    (ok0 && next extra pk (nextTag + 1) (wn :: r)) ||
    (ok1a && next (extra - 1) pk (nextTag + 1) (wn :: a :: r)) ||
    (ok1b && next (extra - 1) pk (nextTag + 1) (wn :: b :: r)) ||
    (ok2 && next (extra - 2) pk (nextTag + 1) (wn :: a :: b :: r))

def dispWOrd (extra lk nt : ℕ) (next : ℕ → ℕ → ℕ → List TW → Bool) (a b : TW) (r : List TW) : Bool :=
  let bk := b.2 * 1024 + a.2 * 4 + 1
  if decide (lk < bk + 3) then
    let base := cutsTW r
    (decide (lk < bk) && tryW extra nt bk next base a b r (a.1 &&& b.1)) ||
    (decide (lk < bk + 1) && tryW extra nt (bk + 1) next base a b r (a.1 ||| b.1)) ||
    (decide (lk < bk + 2) && tryW extra nt (bk + 2) next base a b r (a.1 &&& ~~~b.1)) ||
    tryW extra nt (bk + 3) next base a b r (b.1 &&& ~~~a.1)
  else false

def dispW (extra lk nt : ℕ) (next : ℕ → ℕ → ℕ → List TW → Bool) (x y : TW) (r : List TW) : Bool :=
  if x.2 < y.2 then dispWOrd extra lk nt next x y r else dispWOrd extra lk nt next y x r

def optimizedW : ℕ → ℕ → ℕ → ℕ → List TW → Bool
  | 0, _, _, _, ws => isGoalTW ws
  | 1, _, lk, _, ws => isGoalTW ws || check1W lk ws
  | k + 2, extra, lk, nt, ws => isGoalTW ws ||
      (pairs ws).any (fun (a, b, r) => dispW extra lk nt (optimizedW (k + 1)) a b r)

theorem tryW_complete {k extra nt pk : ℕ} {a b : TW} {z : W} {r kept : List TW}
    (next : ℕ → ℕ → ℕ → List TW → Bool)
    (hz0 : z ≠ 0) (hza : a.1 ≠ z) (hzb : b.1 ≠ z) (hzr : ∀ u ∈ r, u.1 ≠ z)
    (hk : kept ∈ keepChoices a b r) (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cutsTW ((z, nt) :: kept) = -1)
    (ht : next (k - kept.length) pk (nt + 1) ((z, nt) :: kept) = true) :
    tryW extra nt pk next (cutsTW r) a b r z = true := by
  have hnotr : hasValTW z r = false := by
    unfold hasValTW
    rw [List.any_eq_false]
    intro u hu
    simp [hzr u hu]
  have hcond : ((z == 0) || (a.1 == z) || (b.1 == z) || hasValTW z r) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, hz0, hza, hzb, hnotr, not_false_eq_true, and_self]
  have hcuts_cons : ∀ (x : TW) (l : List TW), cutsTW (x :: l) = sep x.1 ||| cutsTW l := fun _ _ => rfl
  unfold tryW
  dsimp only
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with hkr | hkr | hkr | hkr <;> rw [hkr] at hc ht hn
  · rw [hcuts_cons] at hc
    have hok0 : (sep z ||| cutsTW r == -1) = true := beq_iff_eq.mpr hc
    have hex : extra = k - r.length := by omega
    rw [hok0, hcond, hex]; simp [ht]
  · rw [hcuts_cons, hcuts_cons] at hc
    have hc' : sep z ||| cutsTW r ||| sep a.1 = -1 := by
      calc sep z ||| cutsTW r ||| sep a.1
          = sep z ||| (sep a.1 ||| cutsTW r) := by ac_rfl
        _ = -1 := hc
    have hok1a : ((extra != 0) && (sep z ||| cutsTW r ||| sep a.1 == -1)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hc', and_true]
      simp only [List.length_cons] at hn; omega
    have hex : extra - 1 = k - (a :: r).length := by simp only [List.length_cons] at hn ⊢; omega
    rw [hok1a, hcond, hex, ht]; simp
  · rw [hcuts_cons, hcuts_cons] at hc
    have hc' : sep z ||| cutsTW r ||| sep b.1 = -1 := by
      calc sep z ||| cutsTW r ||| sep b.1
          = sep z ||| (sep b.1 ||| cutsTW r) := by ac_rfl
        _ = -1 := hc
    have hok1b : ((extra != 0) && (sep z ||| cutsTW r ||| sep b.1 == -1)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hc', and_true]
      simp only [List.length_cons] at hn; omega
    have hex : extra - 1 = k - (b :: r).length := by simp only [List.length_cons] at hn ⊢; omega
    rw [hok1b, hcond, hex, ht]; simp
  · rw [hcuts_cons, hcuts_cons, hcuts_cons] at hc
    have hc' : sep z ||| cutsTW r ||| sep a.1 ||| sep b.1 = -1 := by
      calc sep z ||| cutsTW r ||| sep a.1 ||| sep b.1
          = sep z ||| (sep a.1 ||| (sep b.1 ||| cutsTW r)) := by ac_rfl
        _ = -1 := hc
    have hok2 : (decide (extra ≥ 2) && (sep z ||| cutsTW r ||| sep a.1 ||| sep b.1 == -1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hc', and_true]
      simp only [List.length_cons] at hn; omega
    have hex : extra - 2 = k - (a :: b :: r).length := by simp only [List.length_cons] at hn ⊢; omega
    rw [hok2, hcond, hex, ht]; simp

theorem check1W_complete {lk nt : ℕ} {ws : List TW} (hn : ws.Nodup) (h : clive lk nt 1 ws.toFinset) :
    isGoalTW ws || check1W lk ws = true := by
  rcases first_clive h with ⟨t, hs⟩ | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfr, rest, hs, tail⟩
  · rw [singleton_list_TW hn hs]; simp [isGoalTW]
  · obtain ⟨tg, htg⟩ := tail
    have hrest_empty : rest = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hu_in : u ∈ insert (opW d a.1 b.1, nt) rest := Finset.mem_insert_of_mem hu
      rw [htg] at hu_in
      have hu_eq : u = (goal, tg) := Finset.mem_singleton.mp hu_in
      have hz_in : (opW d a.1 b.1, nt) ∈ ({(goal, tg)} : Finset TW) := htg ▸ Finset.mem_insert_self _ _
      have hz_eq := Finset.mem_singleton.mp hz_in
      have hfu := hfr u (by rw [hs]; simp [hu])
      rw [hu_eq, ← congrArg Prod.fst hz_eq] at hfu
      exact hfu rfl
    have hz_goal : opW d a.1 b.1 = goal := by
      have hz_in : (opW d a.1 b.1, nt) ∈ ({(goal, tg)} : Finset TW) := htg ▸ Finset.mem_insert_self _ _
      exact congrArg Prod.fst (Finset.mem_singleton.mp hz_in)
    rw [hrest_empty] at hs
    have hne : a ≠ b := fun heq => by rw [heq] at hlt; omega
    obtain ⟨r, _, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
    have hlen : ws.length = 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_insert_of_notMem (by simp : b ∉ (∅ : Finset TW)), Finset.card_empty]
    rcases ws with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    have hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      have hx : x ∈ insert a (insert b (∅ : Finset TW)) := by rw [← hs]; simp
      have hy : y ∈ insert a (insert b (∅ : Finset TW)) := by rw [← hs]; simp
      have hxy : x ≠ y := (List.nodup_cons.mp hn).1 |> fun h => fun e => h (by simp [e])
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hxy
    simp only [Bool.or_eq_true]
    right
    unfold check1W
    have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    · simp only [hlt, ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      rcases h4 with rfl | rfl | rfl | rfl
      · left; left; left; exact ⟨by omega, by simpa [opW] using hz_goal⟩
      · left; left; right; exact ⟨by omega, by simpa [opW] using hz_goal⟩
      · left; right; exact ⟨by omega, by simpa [opW] using hz_goal⟩
      · right; simpa [opW] using hz_goal
    · have hnotlt : ¬ (b.2 < a.2) := by omega
      simp only [hnotlt, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      rcases h4 with rfl | rfl | rfl | rfl
      · left; left; left; exact ⟨by omega, by simpa [opW] using hz_goal⟩
      · left; left; right; exact ⟨by omega, by simpa [opW] using hz_goal⟩
      · left; right; exact ⟨by omega, by simpa [opW] using hz_goal⟩
      · right; simpa [opW] using hz_goal

theorem optimizedW_complete (n : ℕ) : ∀ (extra lk nt : ℕ) (ws : List TW),
    ws.Nodup → extra + ws.length = n + 1 → clive lk nt n ws.toFinset →
    optimizedW n extra lk nt ws = true := by
  induction n with
  | zero =>
    intro extra lk nt ws hn _ h
    obtain ⟨t, hs⟩ := h
    rw [singleton_list_TW hn hs]; simp [optimizedW, isGoalTW]
  | succ m ih =>
    cases m with
    | zero =>
      intro extra lk nt ws hn _ h
      exact check1W_complete hn h
    | succ k =>
      intro extra lk nt ws hn room h
      rcases first_clive h with ⟨t, hs⟩ | ⟨a, ha, b, hb, hlt, d, hd, hpk, hz0, hfr, needed, hs, tail⟩
      · rw [singleton_list_TW hn hs]; simp [optimizedW, isGoalTW]
      · have hne : a ≠ b := fun e => by rw [e] at hlt; omega
        obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
        have hord : dispWOrd extra lk nt (optimizedW (k + 1)) a b r = true := by
          obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept hp hn hs
          have hznew : (opW d a.1 b.1, nt) ∉ kept := by
            intro hu
            have hin : (opW d a.1 b.1, nt) ∈ ws.toFinset := by
              rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
            exact hfr _ hin rfl
          have hnd : ((opW d a.1 b.1, nt) :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
          have hl : clive (b.2 * 1024 + a.2 * 4 + d + 1) (nt + 1) (k + 1) ((opW d a.1 b.1, nt) :: kept).toFinset := by
            simpa [hfin] using tail
          have hc := clive_card hl
          rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
          have len := hp.length_eq
          simp only [List.length_cons] at len
          have hza : a.1 ≠ opW d a.1 b.1 := hfr a ha
          have hzb : b.1 ≠ opW d a.1 b.1 := hfr b hb
          have hzr : ∀ u ∈ r, u.1 ≠ opW d a.1 b.1 := fun u hu =>
            hfr u (List.mem_toFinset.mpr (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))))
          have htry := tryW_complete (k := k + 1) (extra := extra) (nt := nt)
            (pk := b.2 * 1024 + a.2 * 4 + d + 1) (a := a) (b := b) (z := opW d a.1 b.1)
            (r := r) (kept := kept) (optimizedW (k + 1)) hz0 hza hzb hzr hk (by omega) (by omega)
            (cutsTW_full hl) (ih _ _ _ _ hnd (by simp; omega) hl)
          unfold dispWOrd
          have hlt3 : lk < b.2 * 1024 + a.2 * 4 + 1 + 3 := by omega
          simp only [hlt3, decide_true, ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
          rcases h4 with rfl | rfl | rfl | rfl
          · left; left; left; exact ⟨by omega, by simpa [opW] using htry⟩
          · left; left; right; exact ⟨by omega, by simpa [opW] using htry⟩
          · left; right; exact ⟨by omega, by simpa [opW] using htry⟩
          · right; simpa [opW] using htry
        simp only [optimizedW, Bool.or_eq_true, List.any_eq_true]
        right
        rcases hm with direct | swap
        · refine ⟨(a, b, r), direct, ?_⟩
          unfold dispW; simp [hlt, hord]
        · refine ⟨(b, a, r), swap, ?_⟩
          have hnot : ¬ (b.2 < a.2) := by omega
          unfold dispW; simp [hnot, hord]

def searchW (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    let tws := tagFrom 0 ws
    decide (ws.length ≤ n + 1) && (cutsTW tws == -1) &&
      optimizedW n (n + 1 - ws.length) 0 ws.length tws

theorem tagFrom_filter_iso (inputs : List W) (P : W → Prop) [DecidablePred P] :
    ∃ φ : ℕ → ℕ,
      (∀ i j, i < j → j < inputs.length → P (inputs.getD i 0) → P (inputs.getD j 0) → φ i < φ j) ∧
      (∀ i < inputs.length, P (inputs.getD i 0) → φ i < (inputs.filter (fun w => decide (P w))).length) ∧
      ∀ s : Finset TW, s ⊆ (tagFrom 0 inputs).toFinset →
        (∀ p, p ∈ s ↔ p ∈ (tagFrom 0 inputs).toFinset ∧ P p.1) →
        s.image (fun p => (p.1, φ p.2)) = (tagFrom 0 (inputs.filter (fun w => decide (P w)))).toFinset := by
  let cnt (k : ℕ) : ℕ := ((inputs.take k).filter (fun w => decide (P w))).length
  have hstep : ∀ k (hk : k < inputs.length),
      cnt (k + 1) = cnt k + (if P (inputs.getD k 0) then 1 else 0) := by
    intro k hk
    unfold cnt
    have htk : inputs.take (k + 1) = inputs.take k ++ [inputs.getD k 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
      congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [htk, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hp : P (inputs.getD k 0) <;> simp only [hp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil]
  have hmono_le : ∀ a b, a ≤ b → b ≤ inputs.length → cnt a ≤ cnt b := by
    intro a b hab
    induction hab with
    | refl => intro _; exact Nat.le_refl _
    | @step m hm ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      change cnt a ≤ cnt (m + 1)
      omega
  refine ⟨cnt, ?_, ?_, ?_⟩
  · intro i j hij hj hpi _
    have h1 := hstep i (by omega)
    have h2 := hmono_le (i + 1) j (by omega) (by omega)
    simp only [hpi, ite_true] at h1
    omega
  · intro i hi hpi
    have h1 := hstep i hi
    have h2 := hmono_le (i + 1) inputs.length (by omega) (Nat.le_refl _)
    have hfull : cnt inputs.length = (inputs.filter (fun w => decide (P w))).length := by
      simp [cnt]
    simp only [hpi, ite_true] at h1
    omega
  · intro s hsub hiff
    have hmem_filt : ∀ (l : List W) (k : ℕ) (p : TW),
        p ∈ tagFrom k (l.filter (fun w => decide (P w))) ↔
        ∃ i < l.length, P (l.getD i 0) ∧ p = (l.getD i 0, k + ((l.take i).filter (fun w => decide (P w))).length) := by
      intro l
      induction l with
      | nil => intro k p; simp [tagFrom]
      | cons a rest ih =>
        intro k p
        by_cases ha : P a
        · simp only [List.filter_cons, ha, decide_true, ite_true, tagFrom, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨i, hi, hpi, rfl⟩)
            · exact ⟨0, by simp, ha, by simp⟩
            · exact ⟨i + 1, by simp; omega, hpi, by simp [ha]; omega⟩
          · rintro ⟨i, hi, hpi, rfl⟩
            cases i with
            | zero => left; simp
            | succ i => right; exact ⟨i, by simp at hi; omega, hpi, by simp [ha]; omega⟩
        · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ite_false, ih]
          constructor
          · rintro ⟨i, hi, hpi, rfl⟩
            exact ⟨i + 1, by simp; omega, hpi, by simp [ha]⟩
          · rintro ⟨i, hi, hpi, rfl⟩
            cases i with
            | zero => exact absurd hpi ha
            | succ i => exact ⟨i, by simp at hi; omega, hpi, by simp [ha]⟩
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, hmem_filt, Nat.zero_add]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' := (hiff u).mp hu
      obtain ⟨i, hi, hpeq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp hu'.1)
      have hu1 : u.1 = inputs.getD i 0 := by rw [hpeq]
      have hu2 : u.2 = i := by rw [hpeq]; simp
      exact ⟨i, hi, hu1 ▸ hu'.2, by simp [cnt, hu1, hu2]⟩
    · rintro ⟨i, hi, hpi, rfl⟩
      refine ⟨(inputs.getD i 0, i), (hiff _).mpr ⟨?_, hpi⟩, rfl⟩
      rw [List.mem_toFinset, tagFrom_mem_iff]
      exact ⟨i, hi, by simp⟩

theorem searchW_complete (n : ℕ) (inputs : List W) (hn : inputs.Nodup) (hsmall : inputs.length + n ≤ 256)
    (h : buildN goal n inputs.toFinset) : searchW n inputs = true := by
  classical
  obtain ⟨prog, hplen, hslp⟩ := buildN_to_SLP h
  obtain ⟨cprog, hclen, hcok⟩ := slp_to_canon prog.length 0 inputs prog (Nat.le_refl _) (by omega) hslp
    (fun st _ _ => by unfold stepKey; omega) (fun j _ => by omega)
  obtain ⟨s, hs_sub, hca⟩ := canon_compress_raw cprog 0 inputs (by omega) hcok
  let P : W → Prop := fun w => ∃ p ∈ s, p.1 = w
  have hs_iff : ∀ p, p ∈ s ↔ p ∈ (tagFrom 0 inputs).toFinset ∧ P p.1 := by
    intro p
    constructor
    · intro hp; exact ⟨hs_sub hp, ⟨p, hp, rfl⟩⟩
    · rintro ⟨hmem, ⟨q, hq, hqp⟩⟩
      obtain ⟨i, hi, hp_eq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp hmem)
      obtain ⟨j, hj, hq_eq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp (hs_sub hq))
      have hij : i = j := by
        have h1 : inputs[i] = inputs[j] := by
          have ha : p.1 = inputs[i] := by rw [hp_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          have hb : q.1 = inputs[j] := by rw [hq_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [← ha, ← hb, hqp]
        exact (List.Nodup.getElem_inj_iff hn).mp h1
      have hpq : p = q := by rw [hp_eq, hq_eq, hij]
      exact hpq ▸ hq
  obtain ⟨φ, hφ_mono, hφ_lt, hφ_img⟩ := tagFrom_filter_iso inputs P
  let ws := inputs.filter (fun w => decide (P w))
  have hcl : clive 0 ws.length cprog.length (tagFrom 0 ws).toFinset := by
    rw [← hφ_img s hs_sub hs_iff]
    apply cliveAny_reindex (mt := inputs.length) (nt := ws.length) (φ := φ)
    · have hwl : ws.length ≤ inputs.length := List.length_filter_le _ _
      omega
    · intro u hu
      obtain ⟨i, hi, hu_eq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp (hs_sub hu))
      have hu2 : u.2 = i := by rw [hu_eq]; simp
      exact ⟨by omega, by omega⟩
    · intro u hu
      obtain ⟨i, hi, hu_eq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp (hs_sub hu))
      have hu1 : u.1 = inputs.getD i 0 := by rw [hu_eq]
      have hu2 : u.2 = i := by rw [hu_eq]; simp
      rw [hu2]
      exact hφ_lt i hi (hu1 ▸ ⟨u, hu, rfl⟩)
    · intro u hu v hv huv
      obtain ⟨i, hi, hu_eq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp (hs_sub hu))
      obtain ⟨j, hj, hv_eq⟩ := tagFrom_mem_iff.mp (List.mem_toFinset.mp (hs_sub hv))
      have hu1 : u.1 = inputs.getD i 0 := by rw [hu_eq]
      have hu2 : u.2 = i := by rw [hu_eq]; simp
      have hv1 : v.1 = inputs.getD j 0 := by rw [hv_eq]
      have hv2 : v.2 = j := by rw [hv_eq]; simp
      rw [hu2, hv2] at huv ⊢
      exact hφ_mono i j huv hj (hu1 ▸ ⟨u, hu, rfl⟩) (hv1 ▸ ⟨v, hv, rfl⟩)
    · intro _ _ _ _ _ _ _ _; exact Nat.succ_pos _
    · exact hca
  have hcl_lift : ∀ a b, a ≤ b → clive 0 ws.length a (tagFrom 0 ws).toFinset → clive 0 ws.length b (tagFrom 0 ws).toFinset := by
    intro a b hab h0
    induction hab with
    | refl => exact h0
    | step _ ih => exact Or.inl ih
  have hcl_n : clive 0 ws.length n (tagFrom 0 ws).toFinset := hcl_lift cprog.length n (by omega) hcl
  have hnd : (tagFrom 0 ws).Nodup := tagFrom_nodup 0 ws
  have hsz := clive_card hcl_n
  rw [List.toFinset_card_of_nodup hnd, tagFrom_length] at hsz
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [hsz, cutsTW_full hcl_n, optimizedW_complete n (n + 1 - ws.length) 0 ws.length (tagFrom 0 ws) hnd (by rw [tagFrom_length]; omega) hcl_n]⟩

abbrev W3 := ℕ × ℕ × ℕ
abbrev W3S := W3 × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl
theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

def cP : ℕ := Nat.pow 2 60
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 120) 1
def cG : ℕ := Nat.mul cM cP

def enc3 (tw : TW) : W3 := (tw.1.toNat, (sep tw.1).toNat, tw.2)
def sep120 (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 60) x) P

def cuts3 (zs : List W3) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2.1 ih) zs

def isGoal3 (G : ℕ) (zs : List W3) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (Nat.beq z.1 G) (fun _ _ _ => false) t) zs

def mem3 (w : ℕ) (zs : List W3) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun u _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq u.1 w)) zs

def mem3S (w : ℕ) (ts : List W3S) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq p.1.1 w)) ts

def revApp3 (pre t : List W3) : List W3 :=
  List.rec (motive := fun _ => List W3 → List W3) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL3 (l : List W3) (k : List W3 → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def stripK3 (t : List W3S) : (List W3 → Bool) → Bool :=
  List.rec (motive := fun _ => (List W3 → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR3 (pre : List W3) (t : List W3S) (k : List W3 → Bool) : Bool :=
  stripK3 t fun s => stL3 (revApp3 pre s) k
def sufFin3 (k : List W3S → ℕ → Bool) (z : W3) (ts : List W3S) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep3 (k : List W3S → ℕ → Bool) (z : W3) (ts : List W3S) (c : ℕ) : Bool :=
  st (Nat.lor z.2.1 c) (sufFin3 k z ts c)
def sufK3 (zs : List W3) : (List W3S → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List W3S → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep3 k z)) zs
def stepB3 (f : W3 → List W3 → List W3S → ℕ → Bool) (t : List W3S) (ih : List W3 → ℕ → Bool)
    (pre : List W3) (cp : ℕ) (zb : W3) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2.1 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB3 (f : W3 → List W3 → List W3S → ℕ → Bool) (t : List W3S) (pre : List W3) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List W3 → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB3 f t ih pre cp) b) t pre cp
def stepA3 (f : W3 → W3 → List W3 → List W3S → ℕ → Bool) (t : List W3S) (ih : List W3 → ℕ → Bool)
    (pre : List W3) (cp : ℕ) (za : W3) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2.1 cp)) true (loopB3 (f za) t pre cp)
def loopA3 (f : W3 → W3 → List W3 → List W3S → ℕ → Bool) (ws : List W3S) (pre : List W3) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List W3 → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA3 f t ih pre cp) a) ws pre cp

def hit1 (F G a b : ℕ) : Bool :=
  bor (Nat.beq (Nat.land a b) G)
    (bor (Nat.beq (Nat.lor a b) G)
      (bor (Nat.beq (Nat.land a (Nat.sub F b)) G)
           (Nat.beq (Nat.land b (Nat.sub F a)) G)))

def check1Ord3 (F G lk1 : ℕ) (a b : W3) : Bool :=
  st (Nat.add (Nat.add (Nat.mul b.2.2 1024) (Nat.mul a.2.2 4)) 1) fun bk =>
    Bool.rec (motive := fun _ => Bool) false
      (bor (band (Nat.ble lk1 bk) (Nat.beq (Nat.land a.1 b.1) G))
        (bor (band (Nat.ble lk1 (Nat.add bk 1)) (Nat.beq (Nat.lor a.1 b.1) G))
          (bor (band (Nat.ble lk1 (Nat.add bk 2)) (Nat.beq (Nat.land a.1 (Nat.sub F b.1)) G))
               (Nat.beq (Nat.land b.1 (Nat.sub F a.1)) G))))
      (Nat.ble lk1 (Nat.add bk 3))

def check1_3 (F G lk : ℕ) (zs : List W3) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x t1 _ =>
      List.rec (motive := fun _ => Bool) false
        (fun y t2 _ =>
          List.rec (motive := fun _ => Bool)
            (st (Nat.add lk 1) fun lk1 =>
              Bool.rec (motive := fun _ => Bool)
                (check1Ord3 F G lk1 y x) (check1Ord3 F G lk1 x y)
                (Nat.ble (Nat.add x.2.2 1) y.2.2))
            (fun _ _ _ => false) t2) t1) zs

def try2_3 (P M F G : ℕ) (cw csep : ℕ) (w : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st w fun w' => hit1 F G cw w')
    (Nat.beq (Nat.lor (sep120 P w) csep) M)

def pair2Ord3 (P M F G lk1 : ℕ) (a b c : W3) : Bool :=
  st (Nat.add (Nat.add (Nat.mul b.2.2 1024) (Nat.mul a.2.2 4)) 1) fun bk =>
    Bool.rec (motive := fun _ => Bool) false
      (bor (band (Nat.ble lk1 bk) (try2_3 P M F G c.1 c.2.1 (Nat.land a.1 b.1)))
        (bor (band (Nat.ble lk1 (Nat.add bk 1)) (try2_3 P M F G c.1 c.2.1 (Nat.lor a.1 b.1)))
          (bor (band (Nat.ble lk1 (Nat.add bk 2)) (try2_3 P M F G c.1 c.2.1 (Nat.land a.1 (Nat.sub F b.1))))
               (try2_3 P M F G c.1 c.2.1 (Nat.land b.1 (Nat.sub F a.1))))))
      (Nat.ble lk1 (Nat.add bk 3))

def pair2_3 (P M F G lk1 : ℕ) (x y c : W3) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (pair2Ord3 P M F G lk1 y x c) (pair2Ord3 P M F G lk1 x y c)
    (Nat.ble (Nat.add x.2.2 1) y.2.2)

def check2_0_3 (P M F G lk1 : ℕ) (zs : List W3) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x t1 _ =>
      List.rec (motive := fun _ => Bool) false
        (fun y t2 _ =>
          List.rec (motive := fun _ => Bool) false
            (fun z t3 _ =>
              List.rec (motive := fun _ => Bool)
                (bor (pair2_3 P M F G lk1 x y z)
                  (bor (pair2_3 P M F G lk1 x z y)
                       (pair2_3 P M F G lk1 y z x)))
                (fun _ _ _ => false) t3) t2) t1) zs

def try0_3 (P M nt pk : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (base aw bw : ℕ)
    (pre : List W3) (t : List W3S) (w : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st w fun w' =>
      Bool.rec (motive := fun _ => Bool)
        (st (sep120 P w') fun sw =>
          mkR3 pre t fun r => st (Nat.add nt 1) fun nt1 => nx pk nt1 ((w', sw, nt) :: r))
        false
        (bor (Nat.beq w' 0) (bor (Nat.beq aw w') (bor (Nat.beq bw w') (bor (mem3 w' pre) (mem3S w' t))))))
    (Nat.beq (Nat.lor (sep120 P w) base) M)

def disp0Ord3 (P M F lk1 nt : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (base : ℕ)
    (a b : W3) (pre : List W3) (t : List W3S) : Bool :=
  st (Nat.add (Nat.add (Nat.mul b.2.2 1024) (Nat.mul a.2.2 4)) 1) fun bk =>
    Bool.rec (motive := fun _ => Bool) false
      (bor (band (Nat.ble lk1 bk) (try0_3 P M nt bk nx base a.1 b.1 pre t (Nat.land a.1 b.1)))
        (bor (band (Nat.ble lk1 (Nat.add bk 1)) (try0_3 P M nt (Nat.add bk 1) nx base a.1 b.1 pre t (Nat.lor a.1 b.1)))
          (bor (band (Nat.ble lk1 (Nat.add bk 2)) (try0_3 P M nt (Nat.add bk 2) nx base a.1 b.1 pre t (Nat.land a.1 (Nat.sub F b.1))))
               (try0_3 P M nt (Nat.add bk 3) nx base a.1 b.1 pre t (Nat.land b.1 (Nat.sub F a.1))))))
      (Nat.ble lk1 (Nat.add bk 3))

def disp0_3 (P M F lk1 nt : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (x y : W3) (pre : List W3) (t : List W3S) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (disp0Ord3 P M F lk1 nt nx base y x pre t) (disp0Ord3 P M F lk1 nt nx base x y pre t)
    (Nat.ble (Nat.add x.2.2 1) y.2.2)

def tryG3 (P M extra nt pk : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (base : ℕ)
    (a b : W3) (pre : List W3) (t : List W3S) (w : ℕ) : Bool :=
  st (sep120 P w) fun sw => st (Nat.lor sw base) fun v =>
    let ok0 := Nat.beq v M
    let ok1a := Nat.beq (Nat.lor v a.2.1) M
    let ok1b := Nat.beq (Nat.lor v b.2.1) M
    let ok2 := band (Nat.ble 2 extra) (Nat.beq (Nat.lor (Nat.lor v a.2.1) b.2.1) M)
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (mkR3 pre t fun r =>
          st (Nat.add nt 1) fun nt1 =>
            bor (band ok0 (next extra pk nt1 ((w, sw, nt) :: r)))
              (bor (st (Nat.sub extra 1) fun e1 =>
                bor (band ok1a (next e1 pk nt1 ((w, sw, nt) :: a :: r)))
                    (band ok1b (next e1 pk nt1 ((w, sw, nt) :: b :: r))))
                   (band ok2 (st (Nat.sub extra 2) fun e2 => next e2 pk nt1 ((w, sw, nt) :: a :: b :: r)))))
        false
        (bor (Nat.beq w 0) (bor (Nat.beq a.1 w) (bor (Nat.beq b.1 w) (bor (mem3 w pre) (mem3S w t))))))
      (bor ok0 (bor ok1a (bor ok1b ok2)))

def dispGOrd3 (P M F extra lk1 nt : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (base : ℕ)
    (a b : W3) (pre : List W3) (t : List W3S) : Bool :=
  st (Nat.add (Nat.add (Nat.mul b.2.2 1024) (Nat.mul a.2.2 4)) 1) fun bk =>
    Bool.rec (motive := fun _ => Bool) false
      (bor (band (Nat.ble lk1 bk) (st (Nat.land a.1 b.1) (tryG3 P M extra nt bk next base a b pre t)))
        (bor (band (Nat.ble lk1 (Nat.add bk 1)) (st (Nat.lor a.1 b.1) (tryG3 P M extra nt (Nat.add bk 1) next base a b pre t)))
          (bor (band (Nat.ble lk1 (Nat.add bk 2)) (st (Nat.land a.1 (Nat.sub F b.1)) (tryG3 P M extra nt (Nat.add bk 2) next base a b pre t)))
               (st (Nat.land b.1 (Nat.sub F a.1)) (tryG3 P M extra nt (Nat.add bk 3) next base a b pre t)))))
      (Nat.ble lk1 (Nat.add bk 3))

def dispG3 (P M F extra lk1 nt : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (x y : W3) (pre : List W3) (t : List W3S) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (dispGOrd3 P M F extra lk1 nt next base y x pre t) (dispGOrd3 P M F extra lk1 nt next base x y pre t)
    (Nat.ble (Nat.add x.2.2 1) y.2.2)

def genK3 (P M F extra lk1 nt : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (ts : List W3S) (_c : ℕ) : Bool :=
  loopA3 (dispG3 P M F extra lk1 nt next) ts [] 0
def fastK3 (P M F lk1 nt : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (ts : List W3S) (_c : ℕ) : Bool :=
  loopA3 (disp0_3 P M F lk1 nt nx) ts [] 0

def optimizedC (P M F G k : ℕ) : ℕ → ℕ → ℕ → List W3 → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W3 → Bool)
    (fun _ _ _ zs => isGoal3 G zs)
    (fun j ih extra lk nt zs =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (st (Nat.add lk 1) fun lk1 =>
            Bool.rec (motive := fun _ => Bool)
              (sufK3 zs (genK3 P M F extra lk1 nt ih))
              (Bool.rec (motive := fun _ => Bool)
                (sufK3 zs (fastK3 P M F lk1 nt (ih 0)))
                (check2_0_3 P M F G lk1 zs)
                (Nat.beq j 1))
              (Nat.beq extra 0))
          (check1_3 F G lk zs)
          (Nat.beq j 0))
        true (isGoal3 G zs)) k

def tag3 (P t : ℕ) (rows : List ℕ) : (List W3 → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List W3 → Bool) → Bool) (fun _ k => k [])
    (fun w _ ih t k => st w fun w' => st (sep120 P w') fun s =>
      ih (Nat.add t 1) (fun r => k ((w', s, t) :: r))) rows t

def searchC (n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    inputs.sublists.any fun sub =>
      decide (sub.length ≤ n + 1) &&
      tag3 P 0 sub fun zs =>
        band (Nat.beq (cuts3 zs) M) (st (Nat.sub (Nat.add n 1) sub.length) fun e => optimizedC P M F G n e 0 sub.length zs)

theorem revApp3_eq (pre t : List W3) : revApp3 pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp3 pre (x :: t) = _; rw [ih]; simp

theorem stL3_eq (l : List W3) (k : List W3 → Bool) : stL3 l k = k l := by cases l <;> rfl

def triples3 : List W3 → List W3S
  | [] => []
  | z :: t => (z, cuts3 t) :: triples3 t

theorem strip_triples3 (t : List W3) : (triples3 t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples3, ih]

theorem stripK3_eq (t : List W3S) (k : List W3 → Bool) : stripK3 t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih => obtain ⟨z, c⟩ := p; show stripK3 t (fun r => k (z :: r)) = _; rw [ih]; rfl

theorem mkR3_eq (pre : List W3) (t : List W3S) (k : List W3 → Bool) :
    mkR3 pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR3; rw [stripK3_eq, stL3_eq, revApp3_eq]

theorem sufK3_eq (zs : List W3) (k : List W3S → ℕ → Bool) : sufK3 zs k = k (triples3 zs) (cuts3 zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih => show sufK3 t (sufStep3 k z) = _; rw [ih]; rfl

theorem cuts3_append (x y : List W3) : cuts3 (x ++ y) = Nat.lor (cuts3 x) (cuts3 y) := by
  induction x with
  | nil => show cuts3 y = Nat.lor 0 (cuts3 y); simp
  | cons z t ih =>
    show Nat.lor z.2.1 (cuts3 (t ++ y)) = Nat.lor (Nat.lor z.2.1 (cuts3 t)) (cuts3 y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cuts3_reverse (x : List W3) : cuts3 x.reverse = cuts3 x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cuts3_append, ih]
    show Nat.lor (cuts3 t) (Nat.lor z.2.1 0) = Nat.lor z.2.1 (cuts3 t)
    rw [show Nat.lor z.2.1 0 = z.2.1 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem mem3_eq (w : ℕ) (l : List W3) : mem3 w l = l.any (fun u => Nat.beq u.1 w) := by
  induction l with
  | nil => rfl
  | cons u t ih =>
    show Bool.rec (motive := fun _ => Bool) (mem3 w t) true (Nat.beq u.1 w) = _
    rw [rec_or, ih]; rfl

theorem mem3S_eq (w : ℕ) (t : List W3S) : mem3S w t = mem3 w (t.map Prod.fst) := by
  induction t with
  | nil => rfl
  | cons p r ih =>
    show Bool.rec (motive := fun _ => Bool) (mem3S w r) true (Nat.beq p.1.1 w) =
         Bool.rec (motive := fun _ => Bool) (mem3 w (r.map Prod.fst)) true (Nat.beq p.1.1 w)
    rw [ih]

theorem mem3_rev_app (w : ℕ) (pre : List W3) (t : List W3S) :
    bor (mem3 w pre) (mem3S w t) = mem3 w (pre.reverse ++ t.map Prod.fst) := by
  rw [bor_eq, mem3S_eq, mem3_eq, mem3_eq, mem3_eq, List.any_append]
  have hr : pre.reverse.any (fun u => Nat.beq u.1 w) = pre.any (fun u => Nat.beq u.1 w) := by
    rw [Bool.eq_iff_iff]; simp
  rw [hr]

theorem loopB3_eq (f : W3 → List W3 → List W3S → ℕ → Bool) (g : W3 → ℕ → List W3 → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List W3) :
    loopB3 f (triples3 t) pre (cuts3 pre) =
      (singles t).any (fun p => g p.1 (cuts3 (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB3 f (triples3 t) (b :: pre) (Nat.lor b.2.1 (cuts3 pre))) true
      (f b pre (triples3 t) (Nat.lor (cuts3 pre) (cuts3 t))) = _
    rw [rec_or, hf, strip_triples3, show Nat.lor b.2.1 (cuts3 pre) = cuts3 (b :: pre) from rfl, ih,
      ← cuts3_reverse pre, ← cuts3_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA3_eq (f : W3 → W3 → List W3 → List W3S → ℕ → Bool) (g : W3 → W3 → ℕ → List W3 → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List W3) :
    loopA3 f (triples3 ws) pre (cuts3 pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cuts3 (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA3 f (triples3 t) (a :: pre) (Nat.lor a.2.1 (cuts3 pre))) true
      (loopB3 (f a) (triples3 t) pre (cuts3 pre)) = _
    rw [rec_or, loopB3_eq (f a) (g a) (hf a), show Nat.lor a.2.1 (cuts3 pre) = cuts3 (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem singles_len {α : Type} {l : List α} {p : α × List α} (h : p ∈ singles l) :
    p.2.length + 1 = l.length := by
  induction l generalizing p with
  | nil => simp [singles] at h
  | cons a t ih =>
    simp only [singles, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · simp
    · have := ih hq; simp; omega

theorem pairs_len {α : Type} {l : List α} {p : α × α × List α} (h : p ∈ pairs l) :
    p.2.2.length + 2 = l.length := by
  induction l generalizing p with
  | nil => simp [pairs] at h
  | cons a t ih =>
    simp only [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := singles_len hq; simp; omega
    · have := ih hq; simp; omega

theorem sep120_enc (w : W) : sep120 cP w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 60) ^^^ w.toNat) % 2 ^ 60 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cuts3_enc (ws : List TW) : cuts3 (ws.map enc3) = (cutsTW ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w.1).toNat (cuts3 (t.map enc3)) = _
    rw [ih]; simp [cutsTW]

theorem beq_full60 (x : BitVec 60) : Nat.beq x.toNat cM = (x == -1) := by
  rw [Bool.eq_iff_iff]; simp [cM, cP, ← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]; simp [← BitVec.toNat_inj]

theorem beq_word_zero (w : W) : Nat.beq w.toNat 0 = (w == 0) := beq_word w 0

theorem cG_eq_goal : cG = goal.toNat := by decide +kernel

theorem isGoal3_enc (ws : List TW) : isGoal3 cG (ws.map enc3) = isGoalTW ws := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show Nat.beq w.1.toNat cG = _
      rw [cG_eq_goal, beq_word]; rfl
    | cons _ _ => rfl

theorem mem3_enc (w : W) (r : List TW) : mem3 w.toNat (r.map enc3) = hasValTW w r := by
  rw [mem3_eq, List.any_map]
  unfold hasValTW
  apply congrArg (fun f => List.any r f)
  funext u
  exact beq_word u.1 w

theorem ble_lt_eq (a b : ℕ) : Nat.ble (Nat.add a 1) b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

theorem land_toNat (a b : W) : Nat.land a.toNat b.toNat = (a &&& b).toNat := by simp
theorem lor_toNat (a b : W) : Nat.lor a.toNat b.toNat = (a ||| b).toNat := by simp
theorem land_not_toNat (a b : W) : Nat.land a.toNat (Nat.sub cF b.toNat) = (a &&& ~~~b).toNat := by
  have hcF : cF = 2 ^ 120 - 1 := rfl
  rw [hcF]; simp

theorem check1_3_enc (lk : ℕ) (ws : List TW) : check1_3 cF cG lk (ws.map enc3) = check1W lk ws := by
  cases ws with
  | nil => rfl
  | cons x t1 =>
    cases t1 with
    | nil => rfl
    | cons y t2 =>
      cases t2 with
      | cons _ _ => rfl
      | nil =>
        have hord (a b : TW) : check1Ord3 cF cG (Nat.add lk 1) (enc3 a) (enc3 b) =
            (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 3) &&
            ((decide (lk < b.2 * 1024 + a.2 * 4 + 1) && (a.1 &&& b.1 == goal)) ||
             (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 1) && (a.1 ||| b.1 == goal)) ||
             (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 2) && (a.1 &&& ~~~b.1 == goal)) ||
             (b.1 &&& ~~~a.1 == goal))) := by
          unfold check1Ord3
          simp only [st_eq, bor_eq, band_eq, ble_lt_eq]
          rw [show (enc3 a).1 = a.1.toNat from rfl, show (enc3 b).1 = b.1.toNat from rfl,
              show (enc3 a).2.2 = a.2 from rfl, show (enc3 b).2.2 = b.2 from rfl,
              cG_eq_goal, land_toNat, lor_toNat, land_not_toNat, land_not_toNat,
              beq_word, beq_word, beq_word, beq_word]
          change Bool.rec (motive := fun _ => Bool) false _ (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 3)) = _
          by_cases hlt : lk < b.2 * 1024 + a.2 * 4 + 1 + 3
          · rw [decide_eq_true hlt]; simp only [Bool.true_and, Bool.or_assoc]; rfl
          · rw [decide_eq_false hlt]; rfl
        show st (Nat.add lk 1) (fun lk1 => Bool.rec (motive := fun _ => Bool) (check1Ord3 cF cG lk1 (enc3 y) (enc3 x))
          (check1Ord3 cF cG lk1 (enc3 x) (enc3 y)) (Nat.ble (Nat.add x.2 1) y.2)) = _
        rw [st_eq, ble_lt_eq]
        unfold check1W
        by_cases hxy : x.2 < y.2
        · simp [hxy, hord x y]
        · simp [hxy, hord y x]

theorem hit1_of_check1W (pk : ℕ) (w c : TW) (h : check1W pk [w, c] = true) :
    hit1 cF cG c.1.toNat w.1.toNat = true := by
  have hsym : hit1 cF cG c.1.toNat w.1.toNat =
      ((c.1 &&& w.1 == goal) || (c.1 ||| w.1 == goal) || (c.1 &&& ~~~w.1 == goal) || (w.1 &&& ~~~c.1 == goal)) := by
    unfold hit1
    simp only [bor_eq, cG_eq_goal, land_toNat, lor_toNat, land_not_toNat, beq_word, Bool.or_assoc]
  rw [hsym]
  unfold check1W at h
  by_cases hlt : w.2 < c.2
  · simp only [hlt, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h.2 with (((⟨_, he⟩ | ⟨_, he⟩) | ⟨_, he⟩) | he)
    · left; left; left; rwa [BitVec.and_comm]
    · left; left; right; rwa [BitVec.or_comm]
    · right; exact he
    · left; right; exact he
  · simp only [hlt, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h.2 with (((⟨_, he⟩ | ⟨_, he⟩) | ⟨_, he⟩) | he)
    · left; left; left; exact he
    · left; left; right; exact he
    · left; right; exact he
    · right; exact he

theorem try2_3_of_tryW (nt pk : ℕ) (a b c : TW) (w : W)
    (h : tryW 0 nt pk (optimizedW 1) (cutsTW [c]) a b [c] w = true) :
    try2_3 cP cM cF cG c.1.toNat (sep c.1).toNat w.toNat = true := by
  unfold tryW at h
  dsimp only at h
  have hc1 : cutsTW [c] = sep c.1 := by simp [cutsTW]
  rw [hc1] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.or_false,
    show decide (0 ≥ 2) = false from rfl] at h
  cases hok : (sep w ||| sep c.1 == -1)
  · rw [hok] at h; simp at h
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at h
    split at h
    · exact Bool.noConfusion h
    · have hsep : Nat.beq (Nat.lor (sep120 cP w.toNat) (sep c.1).toNat) cM = true := by
        rw [sep120_enc, show Nat.lor (sep w).toNat (sep c.1).toNat = (sep w ||| sep c.1).toNat from by simp,
          beq_full60, hok]
      unfold try2_3
      rw [hsep, st_eq]
      simp only [optimizedW, isGoalTW, Bool.false_or] at h
      exact hit1_of_check1W pk (w, nt) c h

theorem pair2_3_of_dispW (lk nt : ℕ) (x y c : TW)
    (h : dispW 0 lk nt (optimizedW 1) x y [c] = true) :
    pair2_3 cP cM cF cG (Nat.add lk 1) (enc3 x) (enc3 y) (enc3 c) = true := by
  have hord (a b : TW) (ho : dispWOrd 0 lk nt (optimizedW 1) a b [c] = true) :
      pair2Ord3 cP cM cF cG (Nat.add lk 1) (enc3 a) (enc3 b) (enc3 c) = true := by
    unfold dispWOrd at ho
    unfold pair2Ord3
    simp only [st_eq, bor_eq, band_eq, ble_lt_eq]
    rw [show (enc3 a).1 = a.1.toNat from rfl, show (enc3 b).1 = b.1.toNat from rfl,
        show (enc3 a).2.2 = a.2 from rfl, show (enc3 b).2.2 = b.2 from rfl,
        show (enc3 c).1 = c.1.toNat from rfl, show (enc3 c).2.1 = (sep c.1).toNat from rfl,
        land_toNat, lor_toNat, land_not_toNat, land_not_toNat]
    change Bool.rec (motive := fun _ => Bool) false _ (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 3)) = true
    by_cases hlt : lk < b.2 * 1024 + a.2 * 4 + 1 + 3
    · rw [decide_eq_true hlt]
      simp only [hlt, decide_true, ite_true, Bool.or_eq_true, Bool.and_eq_true] at ho ⊢
      rcases ho with ((h0 | h1) | h2) | h3
      · left; exact ⟨h0.1, try2_3_of_tryW nt _ a b c _ h0.2⟩
      · right; left; exact ⟨h1.1, try2_3_of_tryW nt _ a b c _ h1.2⟩
      · right; right; left; exact ⟨h2.1, try2_3_of_tryW nt _ a b c _ h2.2⟩
      · right; right; right; exact try2_3_of_tryW nt _ a b c _ h3
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at ho
  unfold pair2_3
  unfold dispW at h
  rw [show (enc3 x).2.2 = x.2 from rfl, show (enc3 y).2.2 = y.2 from rfl, ble_lt_eq]
  by_cases hxy : x.2 < y.2
  · simp only [hxy, ite_true] at h; simp [hxy, hord x y h]
  · simp only [hxy, ite_false] at h; simp [hxy, hord y x h]

def try0B3 (P M nt pk : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (base aw bw : ℕ) (r : List W3) (w : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st w fun w' =>
      Bool.rec (motive := fun _ => Bool)
        (st (sep120 P w') fun sw => st (Nat.add nt 1) fun nt1 => nx pk nt1 ((w', sw, nt) :: r))
        false
        (bor (Nat.beq w' 0) (bor (Nat.beq aw w') (bor (Nat.beq bw w') (mem3 w' r)))))
    (Nat.beq (Nat.lor (sep120 P w) base) M)

def disp0BOrd3 (P M F lk1 nt : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (base : ℕ) (a b : W3) (r : List W3) : Bool :=
  st (Nat.add (Nat.add (Nat.mul b.2.2 1024) (Nat.mul a.2.2 4)) 1) fun bk =>
    Bool.rec (motive := fun _ => Bool) false
      (bor (band (Nat.ble lk1 bk) (try0B3 P M nt bk nx base a.1 b.1 r (Nat.land a.1 b.1)))
        (bor (band (Nat.ble lk1 (Nat.add bk 1)) (try0B3 P M nt (Nat.add bk 1) nx base a.1 b.1 r (Nat.lor a.1 b.1)))
          (bor (band (Nat.ble lk1 (Nat.add bk 2)) (try0B3 P M nt (Nat.add bk 2) nx base a.1 b.1 r (Nat.land a.1 (Nat.sub F b.1))))
               (try0B3 P M nt (Nat.add bk 3) nx base a.1 b.1 r (Nat.land b.1 (Nat.sub F a.1))))))
      (Nat.ble lk1 (Nat.add bk 3))

def tryGB3 (P M extra nt pk : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (base : ℕ) (a b : W3) (r : List W3) (w : ℕ) : Bool :=
  st (sep120 P w) fun sw => st (Nat.lor sw base) fun v =>
    let ok0 := Nat.beq v M
    let ok1a := Nat.beq (Nat.lor v a.2.1) M
    let ok1b := Nat.beq (Nat.lor v b.2.1) M
    let ok2 := band (Nat.ble 2 extra) (Nat.beq (Nat.lor (Nat.lor v a.2.1) b.2.1) M)
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (st (Nat.add nt 1) fun nt1 =>
          bor (band ok0 (next extra pk nt1 ((w, sw, nt) :: r)))
            (bor (st (Nat.sub extra 1) fun e1 =>
              bor (band ok1a (next e1 pk nt1 ((w, sw, nt) :: a :: r)))
                  (band ok1b (next e1 pk nt1 ((w, sw, nt) :: b :: r))))
                 (band ok2 (st (Nat.sub extra 2) fun e2 => next e2 pk nt1 ((w, sw, nt) :: a :: b :: r)))))
        false
        (bor (Nat.beq w 0) (bor (Nat.beq a.1 w) (bor (Nat.beq b.1 w) (mem3 w r)))))
      (bor ok0 (bor ok1a (bor ok1b ok2)))

def dispGBOrd3 (P M F extra lk1 nt : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (base : ℕ) (a b : W3) (r : List W3) : Bool :=
  st (Nat.add (Nat.add (Nat.mul b.2.2 1024) (Nat.mul a.2.2 4)) 1) fun bk =>
    Bool.rec (motive := fun _ => Bool) false
      (bor (band (Nat.ble lk1 bk) (st (Nat.land a.1 b.1) (tryGB3 P M extra nt bk next base a b r)))
        (bor (band (Nat.ble lk1 (Nat.add bk 1)) (st (Nat.lor a.1 b.1) (tryGB3 P M extra nt (Nat.add bk 1) next base a b r)))
          (bor (band (Nat.ble lk1 (Nat.add bk 2)) (st (Nat.land a.1 (Nat.sub F b.1)) (tryGB3 P M extra nt (Nat.add bk 2) next base a b r)))
               (st (Nat.land b.1 (Nat.sub F a.1)) (tryGB3 P M extra nt (Nat.add bk 3) next base a b r)))))
      (Nat.ble lk1 (Nat.add bk 3))

theorem try0_3_eq (P M nt pk : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (base aw bw : ℕ) (pre : List W3) (t : List W3S) (w : ℕ) :
    try0_3 P M nt pk nx base aw bw pre t w = try0B3 P M nt pk nx base aw bw (pre.reverse ++ t.map Prod.fst) w := by
  unfold try0_3 try0B3; simp only [st_eq, mkR3_eq, mem3_rev_app]

theorem disp0_3_eq (P M F lk1 nt : ℕ) (nx : ℕ → ℕ → List W3 → Bool) (x y : W3) (pre : List W3) (t : List W3S) (base : ℕ) :
    disp0_3 P M F lk1 nt nx x y pre t base =
      Bool.rec (motive := fun _ => Bool)
        (disp0BOrd3 P M F lk1 nt nx base y x (pre.reverse ++ t.map Prod.fst))
        (disp0BOrd3 P M F lk1 nt nx base x y (pre.reverse ++ t.map Prod.fst))
        (Nat.ble (Nat.add x.2.2 1) y.2.2) := by
  unfold disp0_3 disp0Ord3 disp0BOrd3; simp only [st_eq, try0_3_eq]

theorem tryG3_eq (P M extra nt pk : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (base : ℕ) (a b : W3) (pre : List W3) (t : List W3S) (w : ℕ) :
    tryG3 P M extra nt pk next base a b pre t w = tryGB3 P M extra nt pk next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryG3 tryGB3; simp only [st_eq, mkR3_eq, mem3_rev_app]

theorem dispG3_eq (P M F extra lk1 nt : ℕ) (next : ℕ → ℕ → ℕ → List W3 → Bool) (x y : W3) (pre : List W3) (t : List W3S) (base : ℕ) :
    dispG3 P M F extra lk1 nt next x y pre t base =
      Bool.rec (motive := fun _ => Bool)
        (dispGBOrd3 P M F extra lk1 nt next base y x (pre.reverse ++ t.map Prod.fst))
        (dispGBOrd3 P M F extra lk1 nt next base x y (pre.reverse ++ t.map Prod.fst))
        (Nat.ble (Nat.add x.2.2 1) y.2.2) := by
  unfold dispG3 dispGOrd3 dispGBOrd3; simp only [st_eq, tryG3_eq]

theorem try0B3_of_tryW (k nt pk : ℕ)
    (nx : ℕ → ℕ → List W3 → Bool) (next : ℕ → ℕ → ℕ → List TW → Bool)
    (hn : ∀ l n ws, ws.length = k + 1 → next 0 l n ws = true → nx l n (ws.map enc3) = true)
    (a b : TW) (r : List TW) (hrlen : r.length + 1 = k + 1) (w : W)
    (h : tryW 0 nt pk next (cutsTW r) a b r w = true) :
    try0B3 cP cM nt pk nx (cutsTW r).toNat a.1.toNat b.1.toNat (r.map enc3) w.toNat = true := by
  unfold tryW at h
  dsimp only at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.or_false,
    show decide (0 ≥ 2) = false from rfl] at h
  cases hok : (sep w ||| cutsTW r == -1)
  · rw [hok] at h; simp at h
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at h
    cases hdup : ((w == 0) || (a.1 == w) || (b.1 == w) || hasValTW w r)
    · simp only [hdup, Bool.false_eq_true, ite_false] at h
      unfold try0B3
      simp only [st_eq, bor_eq]
      rw [sep120_enc, show Nat.lor (sep w).toNat (cutsTW r).toNat = (sep w ||| cutsTW r).toNat from by simp,
        beq_full60, hok, beq_word_zero w, beq_word a.1 w, beq_word b.1 w, mem3_enc]
      have hdup' : ((w == 0) || ((a.1 == w) || ((b.1 == w) || hasValTW w r))) = false := by
        simpa [Bool.or_assoc] using hdup
      rw [hdup']
      exact hn pk (nt + 1) ((w, nt) :: r) (by simp; omega) h
    · rw [hdup] at h; simp at h

theorem tryGB3_of_tryW (k e nt pk : ℕ)
    (nextN : ℕ → ℕ → ℕ → List W3 → Bool) (next : ℕ → ℕ → ℕ → List TW → Bool)
    (hn : ∀ ex l n ws, ex + ws.length = k + 1 → next ex l n ws = true → nextN ex l n (ws.map enc3) = true)
    (a b : TW) (r : List TW) (hinv : (e + 1) + (r.length + 2) = k + 2) (w : W)
    (h : tryW (e + 1) nt pk next (cutsTW r) a b r w = true) :
    tryGB3 cP cM (e + 1) nt pk nextN (cutsTW r).toNat (enc3 a) (enc3 b) (r.map enc3) w.toNat = true := by
  have o0 : Nat.lor (sep w).toNat (cutsTW r).toNat = (sep w ||| cutsTW r).toNat := by simp
  have o1a : Nat.lor (sep w ||| cutsTW r).toNat (enc3 a).2.1 = (sep w ||| cutsTW r ||| sep a.1).toNat := by simp [enc3]
  have o1b : Nat.lor (sep w ||| cutsTW r).toNat (enc3 b).2.1 = (sep w ||| cutsTW r ||| sep b.1).toNat := by simp [enc3]
  have o2 : Nat.lor (sep w ||| cutsTW r ||| sep a.1).toNat (enc3 b).2.1 = (sep w ||| cutsTW r ||| sep a.1 ||| sep b.1).toNat := by simp [enc3]
  have hge2 : Nat.ble 2 (e + 1) = decide (e + 1 ≥ 2) := by rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
  unfold tryW at h
  dsimp only at h
  have hne0 : (e + 1 != 0) = true := by simp
  simp only [hne0, Bool.true_and] at h
  cases hok : ((sep w ||| cutsTW r == -1) || (sep w ||| cutsTW r ||| sep a.1 == -1) ||
               (sep w ||| cutsTW r ||| sep b.1 == -1) ||
               (decide (e + 1 ≥ 2) && (sep w ||| cutsTW r ||| sep a.1 ||| sep b.1 == -1)))
  · rw [hok] at h; simp at h
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases hdup : ((w == 0) || (a.1 == w) || (b.1 == w) || hasValTW w r)
    · simp only [hdup, Bool.false_eq_true, ite_false] at h
      unfold tryGB3
      simp only [st_eq, bor_eq, band_eq]
      rw [sep120_enc, o0, o1a, o1b, o2, beq_full60, beq_full60, beq_full60, beq_full60,
        hge2, show (enc3 a).1 = a.1.toNat from rfl, show (enc3 b).1 = b.1.toNat from rfl,
        beq_word_zero w, beq_word a.1 w, beq_word b.1 w, mem3_enc]
      have hok' : ((sep w ||| cutsTW r == -1) || ((sep w ||| cutsTW r ||| sep a.1 == -1) ||
        ((sep w ||| cutsTW r ||| sep b.1 == -1) ||
        (decide (e + 1 ≥ 2) && (sep w ||| cutsTW r ||| sep a.1 ||| sep b.1 == -1))))) = true := by
        simpa [Bool.or_assoc] using hok
      have hdup' : ((w == 0) || ((a.1 == w) || ((b.1 == w) || hasValTW w r))) = false := by
        simpa [Bool.or_assoc] using hdup
      rw [hok', hdup']
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with ((⟨c0, r0⟩ | ⟨c1a, r1a⟩) | ⟨c1b, r1b⟩) | ⟨c2, r2⟩
      · left; exact ⟨c0, hn (e + 1) pk (nt + 1) ((w, nt) :: r) (by simp; omega) r0⟩
      · right; left; left; exact ⟨c1a, hn e pk (nt + 1) ((w, nt) :: a :: r) (by simp; omega) r1a⟩
      · right; left; right; exact ⟨c1b, hn e pk (nt + 1) ((w, nt) :: b :: r) (by simp; omega) r1b⟩
      · right; right
        have hge2' : e + 1 ≥ 2 := of_decide_eq_true c2.1
        exact ⟨c2, hn (e + 1 - 2) pk (nt + 1) ((w, nt) :: a :: b :: r) (by simp; omega) r2⟩
    · rw [hdup] at h; simp at h

theorem optimizedC_of_W (k : ℕ) : ∀ (extra lk nt : ℕ) (ws : List TW),
    extra + ws.length = k + 1 →
    optimizedW k extra lk nt ws = true →
    optimizedC cP cM cF cG k extra lk nt (ws.map enc3) = true := by
  induction k with
  | zero =>
    intro extra lk nt ws _ h
    show isGoal3 cG (ws.map enc3) = true
    rwa [isGoal3_enc]
  | succ m ih =>
    cases m with
    | zero =>
      intro extra lk nt ws _ h
      show Bool.rec (motive := fun _ => Bool) (check1_3 cF cG lk (ws.map enc3)) true (isGoal3 cG (ws.map enc3)) = true
      rw [rec_or, isGoal3_enc, check1_3_enc]; exact h
    | succ m =>
      intro extra lk nt ws hinv h
      simp only [optimizedW, Bool.or_eq_true] at h
      show Bool.rec (motive := fun _ => Bool)
        (st (Nat.add lk 1) fun lk1 =>
          Bool.rec (motive := fun _ => Bool)
            (sufK3 (ws.map enc3) (genK3 cP cM cF extra lk1 nt (optimizedC cP cM cF cG (m + 1))))
            (Bool.rec (motive := fun _ => Bool)
              (sufK3 (ws.map enc3) (fastK3 cP cM cF lk1 nt (optimizedC cP cM cF cG (m + 1) 0)))
              (check2_0_3 cP cM cF cG lk1 (ws.map enc3))
              (Nat.beq (m + 1) 1))
            (Nat.beq extra 0))
        true (isGoal3 cG (ws.map enc3)) = true
      rw [rec_or, isGoal3_enc, Bool.or_eq_true]
      rcases h with hg | hp
      · exact Or.inl hg
      · right
        rw [st_eq]
        cases extra with
        | zero =>
          cases m with
          | zero =>
            have hlen : ws.length = 3 := by omega
            rcases ws with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
            change (dispW 0 lk nt (optimizedW 1) x y [z] ||
              (dispW 0 lk nt (optimizedW 1) x z [y] ||
              (dispW 0 lk nt (optimizedW 1) y z [x] || false))) = true at hp
            simp only [Bool.or_false, Bool.or_eq_true] at hp
            show bor (pair2_3 cP cM cF cG (Nat.add lk 1) (enc3 x) (enc3 y) (enc3 z))
              (bor (pair2_3 cP cM cF cG (Nat.add lk 1) (enc3 x) (enc3 z) (enc3 y))
                   (pair2_3 cP cM cF cG (Nat.add lk 1) (enc3 y) (enc3 z) (enc3 x))) = true
            rw [bor_eq, bor_eq, Bool.or_eq_true, Bool.or_eq_true]
            rcases hp with h1 | h2 | h3
            · exact Or.inl (pair2_3_of_dispW lk nt x y z h1)
            · exact Or.inr (Or.inl (pair2_3_of_dispW lk nt x z y h2))
            · exact Or.inr (Or.inr (pair2_3_of_dispW lk nt y z x h3))
          | succ m' =>
            show sufK3 (ws.map enc3) (fastK3 cP cM cF (Nat.add lk 1) nt (optimizedC cP cM cF cG (m' + 2) 0)) = true
            rw [sufK3_eq]
            have hl := loopA3_eq
              (disp0_3 cP cM cF (Nat.add lk 1) nt (optimizedC cP cM cF cG (m' + 2) 0))
              (fun x y base r => Bool.rec (motive := fun _ => Bool)
                (disp0BOrd3 cP cM cF (Nat.add lk 1) nt (optimizedC cP cM cF cG (m' + 2) 0) base y x r)
                (disp0BOrd3 cP cM cF (Nat.add lk 1) nt (optimizedC cP cM cF cG (m' + 2) 0) base x y r)
                (Nat.ble (Nat.add x.2.2 1) y.2.2))
              (fun x y pre t base => disp0_3_eq cP cM cF (Nat.add lk 1) nt _ x y pre t base) (ws.map enc3) []
            rw [show cuts3 ([] : List W3) = 0 from rfl] at hl
            show loopA3 _ (triples3 (ws.map enc3)) [] 0 = true
            rw [hl, pairs_map, List.any_map]
            simp only [List.any_eq_true, Function.comp_def] at hp ⊢
            obtain ⟨⟨x, y, r⟩, hmem, hdisp⟩ := hp
            refine ⟨(x, y, r), hmem, ?_⟩
            have hrlen : r.length + 2 = ws.length := pairs_len hmem
            have hord (a b : TW) (ho : dispWOrd 0 lk nt (optimizedW (m' + 2)) a b r = true) :
                disp0BOrd3 cP cM cF (Nat.add lk 1) nt (optimizedC cP cM cF cG (m' + 2) 0)
                  (cuts3 (r.map enc3)) (enc3 a) (enc3 b) (r.map enc3) = true := by
              rw [cuts3_enc]
              unfold dispWOrd at ho
              unfold disp0BOrd3
              simp only [st_eq, bor_eq, band_eq, ble_lt_eq]
              rw [show (enc3 a).1 = a.1.toNat from rfl, show (enc3 b).1 = b.1.toNat from rfl,
                  show (enc3 a).2.2 = a.2 from rfl, show (enc3 b).2.2 = b.2 from rfl,
                  land_toNat, lor_toNat, land_not_toNat, land_not_toNat]
              have hih : ∀ l n ws', ws'.length = (m' + 2) + 1 → optimizedW (m' + 2) 0 l n ws' = true →
                  optimizedC cP cM cF cG (m' + 2) 0 l n (ws'.map enc3) = true :=
                fun l n ws' hlen hok => ih 0 l n ws' (by omega) hok
              change Bool.rec (motive := fun _ => Bool) false _ (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 3)) = true
              by_cases hlt : lk < b.2 * 1024 + a.2 * 4 + 1 + 3
              · rw [decide_eq_true hlt]
                simp only [hlt, decide_true, ite_true, Bool.or_eq_true, Bool.and_eq_true] at ho ⊢
                rcases ho with ((h0 | h1) | h2) | h3
                · left; exact ⟨h0.1, try0B3_of_tryW (m' + 2) nt _ _ _ hih a b r (by omega) _ h0.2⟩
                · right; left; exact ⟨h1.1, try0B3_of_tryW (m' + 2) nt _ _ _ hih a b r (by omega) _ h1.2⟩
                · right; right; left; exact ⟨h2.1, try0B3_of_tryW (m' + 2) nt _ _ _ hih a b r (by omega) _ h2.2⟩
                · right; right; right; exact try0B3_of_tryW (m' + 2) nt _ _ _ hih a b r (by omega) _ h3
              · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at ho
            unfold dispW at hdisp
            rw [show (enc3 x).2.2 = x.2 from rfl, show (enc3 y).2.2 = y.2 from rfl, ble_lt_eq]
            by_cases hxy : x.2 < y.2
            · simp only [hxy, ite_true] at hdisp; simp [hxy, hord x y hdisp]
            · simp only [hxy, ite_false] at hdisp; simp [hxy, hord y x hdisp]
        | succ e =>
          show sufK3 (ws.map enc3) (genK3 cP cM cF (e + 1) (Nat.add lk 1) nt (optimizedC cP cM cF cG (m + 1))) = true
          rw [sufK3_eq]
          have hl := loopA3_eq
            (dispG3 cP cM cF (e + 1) (Nat.add lk 1) nt (optimizedC cP cM cF cG (m + 1)))
            (fun x y base r => Bool.rec (motive := fun _ => Bool)
              (dispGBOrd3 cP cM cF (e + 1) (Nat.add lk 1) nt (optimizedC cP cM cF cG (m + 1)) base y x r)
              (dispGBOrd3 cP cM cF (e + 1) (Nat.add lk 1) nt (optimizedC cP cM cF cG (m + 1)) base x y r)
              (Nat.ble (Nat.add x.2.2 1) y.2.2))
            (fun x y pre t base => dispG3_eq cP cM cF (e + 1) (Nat.add lk 1) nt _ x y pre t base) (ws.map enc3) []
          rw [show cuts3 ([] : List W3) = 0 from rfl] at hl
          show loopA3 _ (triples3 (ws.map enc3)) [] 0 = true
          rw [hl, pairs_map, List.any_map]
          simp only [List.any_eq_true, Function.comp_def] at hp ⊢
          obtain ⟨⟨x, y, r⟩, hmem, hdisp⟩ := hp
          refine ⟨(x, y, r), hmem, ?_⟩
          have hrlen : r.length + 2 = ws.length := pairs_len hmem
          have hord (a b : TW) (ho : dispWOrd (e + 1) lk nt (optimizedW (m + 1)) a b r = true) :
              dispGBOrd3 cP cM cF (e + 1) (Nat.add lk 1) nt (optimizedC cP cM cF cG (m + 1))
                (cuts3 (r.map enc3)) (enc3 a) (enc3 b) (r.map enc3) = true := by
            rw [cuts3_enc]
            unfold dispWOrd at ho
            unfold dispGBOrd3
            simp only [st_eq, bor_eq, band_eq, ble_lt_eq]
            rw [show (enc3 a).1 = a.1.toNat from rfl, show (enc3 b).1 = b.1.toNat from rfl,
                show (enc3 a).2.2 = a.2 from rfl, show (enc3 b).2.2 = b.2 from rfl,
                land_toNat, lor_toNat, land_not_toNat, land_not_toNat]
            change Bool.rec (motive := fun _ => Bool) false _ (decide (lk < b.2 * 1024 + a.2 * 4 + 1 + 3)) = true
            by_cases hlt : lk < b.2 * 1024 + a.2 * 4 + 1 + 3
            · rw [decide_eq_true hlt]
              simp only [hlt, decide_true, ite_true, Bool.or_eq_true, Bool.and_eq_true] at ho ⊢
              rcases ho with ((h0 | h1) | h2) | h3
              · left; exact ⟨h0.1, tryGB3_of_tryW (m + 1) e nt _ _ _ ih a b r (by omega) _ h0.2⟩
              · right; left; exact ⟨h1.1, tryGB3_of_tryW (m + 1) e nt _ _ _ ih a b r (by omega) _ h1.2⟩
              · right; right; left; exact ⟨h2.1, tryGB3_of_tryW (m + 1) e nt _ _ _ ih a b r (by omega) _ h2.2⟩
              · right; right; right; exact tryGB3_of_tryW (m + 1) e nt _ _ _ ih a b r (by omega) _ h3
            · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at ho
          unfold dispW at hdisp
          rw [show (enc3 x).2.2 = x.2 from rfl, show (enc3 y).2.2 = y.2 from rfl, ble_lt_eq]
          by_cases hxy : x.2 < y.2
          · simp only [hxy, ite_true] at hdisp; simp [hxy, hord x y hdisp]
          · simp only [hxy, ite_false] at hdisp; simp [hxy, hord y x hdisp]

theorem tag3_eq (t : ℕ) (ws : List W) (k : List W3 → Bool) :
    tag3 cP t (ws.map BitVec.toNat) k = k ((tagFrom t ws).map enc3) := by
  induction ws generalizing t k with
  | nil => rfl
  | cons w rest ih =>
    show st w.toNat (fun w' => st (sep120 cP w') fun s =>
      tag3 cP (Nat.add t 1) (rest.map BitVec.toNat) (fun r => k ((w', s, t) :: r))) = _
    simp only [st_eq, sep120_enc]
    rw [ih]
    rfl

theorem searchC_of_searchW (n : ℕ) (inputs : List W) (h : searchW n inputs = true) :
    searchC n (inputs.map BitVec.toNat) = true := by
  unfold searchW at h
  unfold searchC
  simp only [st_eq]
  rw [List.sublists_map, List.any_map]
  simp only [List.any_eq_true, Function.comp_def, List.length_map] at h ⊢
  obtain ⟨s, hsub, hs⟩ := h
  refine ⟨s, hsub, ?_⟩
  rw [tag3_eq, band_eq, cuts3_enc, beq_full60]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
  refine ⟨hs.1.1, hs.1.2, optimizedC_of_W n (n + 1 - s.length) 0 s.length (tagFrom 0 s)
    (by rw [tagFrom_length]; omega) hs.2⟩

theorem searchW_of_fast (n : ℕ) (inputs : List W) (h : searchC n (inputs.map BitVec.toNat) = false) :
    searchW n inputs = false := by
  cases hw : searchW n inputs
  · rfl
  · exact absurd (searchC_of_searchW n inputs hw) (by rw [h]; decide)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  norm z = 0 ∨ norm z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_insert_of_mem h)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  unfold holds; rw [norm_not]; exact h

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ d < 4,
    let w := opW d a b
    w ≠ 0 ∧ w ∉ av ∧ holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h | ⟨a, ha, b, hb, ne, d, hd, hw0, hwn, hz⟩
  · exact Or.inl (holds_not h)
  · exact Or.inr ⟨a, ha, b, hb, ne, d, hd, hw0, hwn, holds_not hz⟩

theorem and_reach {av : Finset W} (hav : ∀ u ∈ av, isNorm u ∧ u ≠ 0) {x y : W}
    (hx : holds av x) (hy : holds av y) : reachable av (x &&& y) := by
  rcases hx with hx0 | hxa
  · rcases norm_eq_cases hx0 with rfl | rfl
    · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact Or.inl (Or.inl norm_zero)
    · rw [show ~~~(0 : W) = BitVec.allOnes 120 from rfl, BitVec.allOnes_and]; exact Or.inl hy
  rcases hy with hy0 | hyb
  · rcases norm_eq_cases hy0 with rfl | rfl
    · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact Or.inl (Or.inl norm_zero)
    · rw [show ~~~(0 : W) = BitVec.allOnes 120 from rfl, BitVec.and_allOnes]; exact Or.inl (Or.inr hxa)
  by_cases heq : norm x = norm y
  · have hxa' : norm (norm x) ∈ av := by rwa [isNorm_eq_norm (norm_isNorm x)]
    rcases norm_eq_cases (rfl : norm x = norm x) with hx1 | hx1 <;>
    rcases norm_eq_cases heq.symm with hy1 | hy1
    · rw [hx1, hy1, BitVec.and_self]; exact Or.inl (Or.inr hxa')
    · rw [hx1, hy1, BitVec.and_not_self]; exact Or.inl (Or.inl norm_zero)
    · rw [hx1, hy1, BitVec.not_and_self]; exact Or.inl (Or.inl norm_zero)
    · rw [hx1, hy1, BitVec.and_self]; exact Or.inl (holds_not (Or.inr hxa'))
  · obtain ⟨d, hd, hnorm⟩ := norm_and_opW (hav _ hxa).1 (hav _ hyb).1 rfl rfl
    by_cases hw0 : opW d (norm x) (norm y) = 0
    · exact Or.inl (Or.inl (hnorm.trans hw0))
    · by_cases hwm : opW d (norm x) (norm y) ∈ av
      · exact Or.inl (Or.inr (hnorm.symm ▸ hwm))
      · exact Or.inr ⟨norm x, hxa, norm y, hyb, heq, d, hd, hw0, hwm, Or.inr (hnorm.symm ▸ Finset.mem_insert_self _ _)⟩

theorem or_reach {av : Finset W} (hav : ∀ u ∈ av, isNorm u ∧ u ≠ 0) {x y : W}
    (hx : holds av x) (hy : holds av y) : reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach hav (holds_not hx) (holds_not hy))

private def bit (k : Fin 120) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 120) :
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

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 120) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#120)[k.val] = false; simp
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq,
      Bool.and_true, Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      bit0, Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact Or.inl norm_zero

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hav : ∀ u ∈ av, isNorm u ∧ u ≠ 0)
    (hw : ∀ u ∈ w, holds av u) (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl | rfl <;> simp only [isBinary, Bool.false_eq_true, ite_false, ite_true,
    action, List.head?_nil, List.head?_cons, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
    Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact Or.inl (Or.inl norm_zero)
    | exact Or.inl norm_allOnes
    | exact Or.inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach hav (available_read hw _) (available_read hw _)
    | exact or_reach hav (available_read hw _) (available_read hw _)

def tbl : ℕ := 4918002228132868344

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit tbl (PEqualNP.MetaComplexity.tableIndex x)

def evalF (w : List ((Fin 6 → Bool) → Bool)) (g : Gate) : (Fin 6 → Bool) → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => (w.getD i (fun _ => false)) x)

abbrev agreeOn (S : List (Fin 6 × Bool)) (x : Fin 6 → Bool) : Prop :=
  ∀ p ∈ S, x p.1 = p.2

def constOnS (S : List (Fin 6 × Bool)) (f : (Fin 6 → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ x : Fin 6 → Bool, agreeOn S x → f x = b

def noDepS (S : List (Fin 6 × Bool)) (v : Fin 6) (f : (Fin 6 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 6 → Bool, agreeOn S x → agreeOn S y → (∀ j, j ≠ v → x j = y j) → f x = f y

def killedGateS (S : List (Fin 6 × Bool)) (wf : List ((Fin 6 → Bool) → Bool)) (g : Gate) : Prop :=
  isBinary g = true ∧ (g.inputs.length < 2 ∨ ∃ i ∈ g.inputs, constOnS S (wf.getD i (fun _ => false)))

noncomputable def killedCountS (S : List (Fin 6 × Bool)) : List ((Fin 6 → Bool) → Bool) → List Gate → ℕ
  | _, [] => 0
  | wf, g :: gs =>
    (@ite ℕ (killedGateS S wf g) (Classical.propDecidable _) 1 0) +
      killedCountS S (wf ++ [evalF wf g]) gs

theorem agreeOn_tail {v : Fin 6} {c : Bool} {S : List (Fin 6 × Bool)} {x : Fin 6 → Bool}
    (h : agreeOn ((v, c) :: S) x) : agreeOn S x :=
  fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem agreeOn_cons_of {S : List (Fin 6 × Bool)} {v : Fin 6} {c : Bool} {x : Fin 6 → Bool}
    (hx : agreeOn S x) (hxv : x v = c) : agreeOn ((v, c) :: S) x := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hxv
  · exact hx p hp

theorem agreeOn_upd {S : List (Fin 6 × Bool)} {v : Fin 6} (hvS : ∀ p ∈ S, p.1 ≠ v)
    {x : Fin 6 → Bool} (hx : agreeOn S x) (d : Bool) :
    agreeOn ((v, d) :: S) (fun u => if u = v then d else x u) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  · simp [hvS p hp, hx p hp]

theorem constOnS_cons {v : Fin 6} {c : Bool} {S : List (Fin 6 × Bool)} {f : (Fin 6 → Bool) → Bool}
    (h : constOnS S f) : constOnS ((v, c) :: S) f :=
  let ⟨b, hb⟩ := h
  ⟨b, fun x hx => hb x (agreeOn_tail hx)⟩

theorem killedGateS_cons {v : Fin 6} {c : Bool} {S : List (Fin 6 × Bool)}
    {wf : List ((Fin 6 → Bool) → Bool)} {g : Gate}
    (h : killedGateS S wf g) : killedGateS ((v, c) :: S) wf g :=
  ⟨h.1, h.2.elim Or.inl (fun ⟨i, hi, hc⟩ => Or.inr ⟨i, hi, constOnS_cons hc⟩)⟩

theorem killedCountS_cons_of_pos {S : List (Fin 6 × Bool)} {wf : List ((Fin 6 → Bool) → Bool)} {g : Gate} {gs : List Gate}
    (h : killedGateS S wf g) :
    killedCountS S wf (g :: gs) = 1 + killedCountS S (wf ++ [evalF wf g]) gs := by
  dsimp only [killedCountS]
  simp only [h, ite_true]

theorem killedCountS_cons_of_neg {S : List (Fin 6 × Bool)} {wf : List ((Fin 6 → Bool) → Bool)} {g : Gate} {gs : List Gate}
    (h : ¬ killedGateS S wf g) :
    killedCountS S wf (g :: gs) = killedCountS S (wf ++ [evalF wf g]) gs := by
  dsimp only [killedCountS]
  simp only [h, ite_false, Nat.zero_add]

theorem killedCountS_mono (S : List (Fin 6 × Bool)) (v : Fin 6) (c : Bool) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)) (gs : List Gate),
      killedCountS S wf gs ≤ killedCountS ((v, c) :: S) wf gs
  | _, [] => Nat.le_refl 0
  | wf, g :: gs => by
    have ih := killedCountS_mono S v c (wf ++ [evalF wf g]) gs
    by_cases hk : killedGateS S wf g
    · rw [killedCountS_cons_of_pos hk, killedCountS_cons_of_pos (killedGateS_cons hk)]
      omega
    · rw [killedCountS_cons_of_neg hk]
      by_cases hk' : killedGateS ((v, c) :: S) wf g
      · rw [killedCountS_cons_of_pos hk']
        omega
      · rw [killedCountS_cons_of_neg hk']
        exact ih

theorem killedCountS_le_binaryCost (S : List (Fin 6 × Bool)) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)) (gs : List Gate), killedCountS S wf gs ≤ binaryCost gs
  | _, [] => Nat.le_refl 0
  | wf, g :: gs => by
    by_cases hk : killedGateS S wf g
    · rw [killedCountS_cons_of_pos hk]
      have hb : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, hk.1]
      have ih := killedCountS_le_binaryCost S (wf ++ [evalF wf g]) gs
      omega
    · rw [killedCountS_cons_of_neg hk]
      have ih := killedCountS_le_binaryCost S (wf ++ [evalF wf g]) gs
      have hle : binaryCost gs ≤ binaryCost (g :: gs) := by
        cases hbin : isBinary g <;> simp [binaryCost, hbin]
      omega

def agreeW (full : List W) (wf : List ((Fin 6 → Bool) → Bool)) (ww : List W) : Prop :=
  wf.length = ww.length ∧
  ∀ (i : ℕ) (k : Fin 120), (ww.getD i 0)[k.val] = (wf.getD i (fun _ => false)) (fun j : Fin 6 => (full.getD j.val 0)[k.val])

theorem agreeW_snoc {full : List W} {wf : List ((Fin 6 → Bool) → Bool)} {ww : List W}
    (hag : agreeW full wf ww) (g : Gate) (hg : legal g) :
    agreeW full (wf ++ [evalF wf g]) (ww ++ [action ww g]) := by
  refine ⟨by simp [hag.1], fun i k => ?_⟩
  by_cases hi : i < wf.length
  · have hiw : i < ww.length := hag.1 ▸ hi
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hiw]
    exact hag.2 i k
  · by_cases heq : i = wf.length
    · subst heq
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), hag.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getD_cons_zero]
      have hsp := action_spec ww g hg k
      have hlen : (ww.map (bit k)).length = ww.length := List.length_map _
      have hget := congrArg (fun l : List Bool => l.getD ww.length false) hsp
      rw [step, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero] at hget
      rw [List.map_append, List.map_singleton, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero] at hget
      change (action ww g)[k.val] = evalF wf g (fun j : Fin 6 => (full.getD j.val 0)[k.val])
      rw [← show bit k (action ww g) = (action ww g)[k.val] from rfl, ← hget]
      unfold evalF
      congr 1
      apply List.map_congr_left
      intro idx _
      rw [read_bit]
      exact hag.2 idx k
    · have hgt : (wf ++ [evalF wf g]).length ≤ i := by simp; omega
      have hgtw : (ww ++ [action ww g]).length ≤ i := by simp [← hag.1]; omega
      rw [List.getD_eq_default _ _ hgt, List.getD_eq_default _ _ hgtw]
      change (0#120)[k.val] = false
      simp

theorem w_not_zero_bit (j : ℕ) (hj : j < 120) : (~~~(0 : W))[j] = true := by
  rw [BitVec.getElem_not]
  change !(0#120)[j] = true
  simp

theorem constOnS_word {S : List (Fin 6 × Bool)} {full : List W}
    (hS : ∀ p ∈ S, full.getD p.1.val 0 = if p.2 then ~~~0 else 0)
    {wf : List ((Fin 6 → Bool) → Bool)} {ww : List W} (hag : agreeW full wf ww)
    {i : ℕ} (hc : constOnS S (wf.getD i (fun _ => false))) :
    ww.getD i 0 = 0 ∨ ww.getD i 0 = ~~~0 := by
  obtain ⟨b, hb⟩ := hc
  have hbit : ∀ k : Fin 120, (ww.getD i 0)[k.val] = b := by
    intro k
    rw [hag.2 i k]
    apply hb
    intro p hp
    dsimp only
    rw [hS p hp]
    cases p.2
    · change (0#120)[k.val] = false; simp
    · exact w_not_zero_bit k.val k.isLt
  cases b
  · left
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [hbit ⟨j, hj⟩]
    change false = (0#120)[j]; simp
  · right
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [hbit ⟨j, hj⟩, w_not_zero_bit j hj]

theorem w_and_all1 (x : W) : x &&& ~~~(0 : W) = x := BitVec.and_allOnes
theorem w_all1_and (x : W) : ~~~(0 : W) &&& x = x := BitVec.allOnes_and
theorem w_or_all1 (x : W) : x ||| ~~~(0 : W) = ~~~(0 : W) := BitVec.or_allOnes
theorem w_all1_or (x : W) : ~~~(0 : W) ||| x = ~~~(0 : W) := BitVec.allOnes_or
theorem w_zero_and (x : W) : (0 : W) &&& x = 0 := BitVec.zero_and
theorem w_and_zero (x : W) : x &&& (0 : W) = 0 := BitVec.and_zero
theorem w_zero_or (x : W) : (0 : W) ||| x = x := BitVec.zero_or
theorem w_or_zero (x : W) : x ||| (0 : W) = x := BitVec.or_zero

set_option maxRecDepth 5000 in
theorem gate_killedS_holds {S : List (Fin 6 × Bool)} {full : List W}
    (hS : ∀ p ∈ S, full.getD p.1.val 0 = if p.2 then ~~~0 else 0)
    {wf : List ((Fin 6 → Bool) → Bool)} {ww : List W} {av : Finset W}
    (hag : agreeW full wf ww) (hw : ∀ u ∈ ww, holds av u)
    (g : Gate) (hg : legal g) (hk : killedGateS S wf g) :
    holds av (action ww g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  obtain ⟨hbin, harg⟩ := hk
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases hop with rfl | rfl | rfl
  · rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
    · simp [action]; exact Or.inl norm_allOnes
    · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_and_all1]
      exact available_read hw i
    · rcases harg with hlt | ⟨idx, hidx, hconst⟩
      · simp at hlt
      · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_and_all1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl
        · rcases constOnS_word hS hag hconst with hz | ho
          · rw [hz, w_zero_and]; exact Or.inl norm_zero
          · rw [ho, w_all1_and]; exact available_read hw j
        · rcases constOnS_word hS hag hconst with hz | ho
          · rw [hz, w_and_zero]; exact Or.inl norm_zero
          · rw [ho, w_and_all1]; exact available_read hw i
    · simp at cap
  · rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
    · simp [action]; exact Or.inl norm_zero
    · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_or_zero]
      exact available_read hw i
    · rcases harg with hlt | ⟨idx, hidx, hconst⟩
      · simp at hlt
      · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_or_zero]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl
        · rcases constOnS_word hS hag hconst with hz | ho
          · rw [hz, w_zero_or]; exact available_read hw j
          · rw [ho, w_all1_or]; exact Or.inl norm_allOnes
        · rcases constOnS_word hS hag hconst with hz | ho
          · rw [hz, w_or_zero]; exact available_read hw i
          · rw [ho, w_or_all1]; exact Or.inl norm_allOnes
    · simp at cap
  · simp [isBinary] at hbin

set_option maxRecDepth 4000 in
theorem compile_saved_S (S : List (Fin 6 × Bool)) (full : List W)
    (hS : ∀ p ∈ S, full.getD p.1.val 0 = if p.2 then ~~~0 else 0)
    (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (wf : List ((Fin 6 → Bool) → Bool)) (ww : List W) (av : Finset W)
    (hav : ∀ u ∈ av, isNorm u ∧ u ≠ 0)
    (hag : agreeW full wf ww) (hw : ∀ u ∈ ww, holds av u)
    (he : ∀ k, (gs.foldl step (ww.map (bit k))).getD out false = bit k (~~~goal)) :
    buildN goal (binaryCost gs - killedCountS S wf gs) av := by
  induction gs generalizing wf ww av with
  | nil =>
    have hv : ww.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ing
    · rw [norm_not_goal] at zero
      exact False.elim ((by decide : goal ≠ 0) zero)
    · rwa [norm_not_goal] at ing
  | cons g gs ih =>
    let z := action ww g
    let zf := evalF wf g
    have hlg := hg g (by simp)
    have stepOK := action_spec ww g hlg
    have nextEval : ∀ k, (gs.foldl step ((ww ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have hag' := agreeW_snoc hag g hlg
    have tail := ih (fun t ht => hg t (by simp [ht])) (wf ++ [zf]) (ww ++ [z])
    have cont (A : Finset W) (hA : ∀ u ∈ A, isNorm u ∧ u ≠ 0) (hold : ∀ u ∈ ww, holds A u) (new : holds A z) :=
      tail A hA hag' (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach ww av hav hw g hlg
    cases neg : isBinary g
    · have hnk : ¬ killedGateS S wf g := fun hk => by have h1 := hk.1; rw [neg] at h1; exact Bool.noConfusion h1
      rw [killedCountS_cons_of_neg hnk]
      simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hav hw stepClass
    · have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      by_cases hk : killedGateS S wf g
      · rw [killedCountS_cons_of_pos hk, len]
        have hsub : binaryCost gs + 1 - (1 + killedCountS S (wf ++ [zf]) gs) = binaryCost gs - killedCountS S (wf ++ [zf]) gs := by omega
        rw [hsub]
        exact cont av hav hw (gate_killedS_holds hS hag hw g hlg hk)
      · rw [killedCountS_cons_of_neg hk, len]
        have hle := killedCountS_le_binaryCost S (wf ++ [zf]) gs
        have hsub : binaryCost gs + 1 - killedCountS S (wf ++ [zf]) gs = (binaryCost gs - killedCountS S (wf ++ [zf]) gs) + 1 := by omega
        rw [hsub]
        simp only [neg, ite_true] at stepClass
        rcases stepClass with existing | ⟨a, ha, b, hb, ne, d, hd, hw0, hwn, rep⟩
        · exact Or.inl (cont av hav hw existing)
        · have hav' : ∀ u ∈ insert (opW d a b) av, isNorm u ∧ u ≠ 0 := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact ⟨opW_isNorm d (hav a ha).1 (hav b hb).1, hw0⟩
            · exact hav u hu
          exact Or.inr ⟨a, ha, b, hb, ne, d, hd, hw0, hwn, cont (insert (opW d a b) av) hav' (fun u hu => holds_insert (hw u hu)) rep⟩

theorem evalF_fold_eval (gs : List Gate) (wf : List ((Fin 6 → Bool) → Bool)) (x : Fin 6 → Bool) :
    (gs.foldl (fun w g => w ++ [evalF w g]) wf).map (fun f => f x) = gs.foldl step (wf.map (fun f => f x)) := by
  induction gs generalizing wf with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    simp only [List.map_append, List.map_singleton, step, evalF]
    congr 3
    apply List.map_congr_left
    intro i _
    by_cases hi : i < wf.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem getD_inv {P : ((Fin 6 → Bool) → Bool) → Prop} (hfalse : P (fun _ => false))
    {wf : List ((Fin 6 → Bool) → Bool)} (hw : ∀ f ∈ wf, P f) (i : ℕ) :
    P (wf.getD i (fun _ => false)) := by
  by_cases hi : i < wf.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact hfalse

theorem constOnS_false_fn (S : List (Fin 6 × Bool)) : constOnS S (fun _ => false) := ⟨false, fun _ _ => rfl⟩

theorem evalF_and2 (wf : List ((Fin 6 → Bool) → Bool)) (g : Gate) (hop : g.op = .and) (i j : ℕ) (hargs : g.inputs = [i, j]) (x : Fin 6 → Bool) :
    evalF wf g x = (wf.getD i (fun _ => false) x && wf.getD j (fun _ => false) x) := by
  simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]

theorem evalF_or2 (wf : List ((Fin 6 → Bool) → Bool)) (g : Gate) (hop : g.op = .or) (i j : ℕ) (hargs : g.inputs = [i, j]) (x : Fin 6 → Bool) :
    evalF wf g x = (wf.getD i (fun _ => false) x || wf.getD j (fun _ => false) x) := by
  simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]

theorem evalF_not_inv_S {S : List (Fin 6 × Bool)} {v : Fin 6} {c : Bool} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, constOnS ((v, c) :: S) f ∨ noDepS S v f) (g : Gate) (hop : g.op = .not) :
    constOnS ((v, c) :: S) (evalF wf g) ∨ noDepS S v (evalF wf g) := by
  cases hargs : g.inputs with
  | nil => right; intro x y _ _ _; simp only [evalF, hop, hargs, GateOp.eval, List.map_nil]
  | cons i rest =>
    rcases getD_inv (Or.inl (constOnS_false_fn ((v, c) :: S))) hw i with ⟨b, hb⟩ | hnd
    · left; refine ⟨!b, fun x hx => ?_⟩
      simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hb x hx]
    · right; intro x y hx hy hxy
      simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hnd x y hx hy hxy]

theorem evalF_not_inv2_S {S : List (Fin 6 × Bool)} {v : Fin 6} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, (constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f) ∨ noDepS S v f) (g : Gate) (hop : g.op = .not) :
    (constOnS ((v, false) :: S) (evalF wf g) ∧ constOnS ((v, true) :: S) (evalF wf g)) ∨ noDepS S v (evalF wf g) := by
  cases hargs : g.inputs with
  | nil => right; intro x y _ _ _; simp only [evalF, hop, hargs, GateOp.eval, List.map_nil]
  | cons i rest =>
    rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
    · left; refine ⟨⟨!b0, fun x hx => ?_⟩, ⟨!b1, fun x hx => ?_⟩⟩
      · simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hb0 x hx]
      · simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hb1 x hx]
    · right; intro x y hx hy hxy
      simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hnd x y hx hy hxy]

theorem evalF_killedS_inv1 {S : List (Fin 6 × Bool)} {v : Fin 6} {c : Bool} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, constOnS ((v, c) :: S) f ∨ noDepS S v f)
    (g : Gate) (hlg : legal g) (hk : killedGateS S wf g) :
    constOnS ((v, c) :: S) (evalF wf g) ∨ noDepS S v (evalF wf g) := by
  have hcap := hlg.2
  rcases hlg.1 with hop | hop | hop
  · cases hargs : g.inputs with
    | nil => exact Or.inl ⟨true, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.all_nil]⟩
    | cons i r1 =>
      cases r1 with
      | nil =>
        rcases getD_inv (Or.inl (constOnS_false_fn _)) hw i with ⟨b, hb⟩ | hnd
        · exact Or.inl ⟨b, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hb x hx]⟩
        · exact Or.inr (fun x y hx hy hxy => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hnd x y hx hy hxy])
      | cons j r2 =>
        cases r2 with
        | nil =>
          rcases hk.2 with hlt | ⟨idx, hidx, ⟨b, hb⟩⟩
          · rw [hargs] at hlt; simp at hlt
          · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
            rcases hidx with rfl | rfl
            · cases b
              · exact Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop idx j hargs, hb x (agreeOn_tail hx)]; rfl⟩
              · rcases getD_inv (Or.inl (constOnS_false_fn _)) hw j with ⟨bj, hbj⟩ | hnd
                · exact Or.inl ⟨bj, fun x hx => by rw [evalF_and2 wf g hop idx j hargs, hb x (agreeOn_tail hx), hbj x hx]; simp⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_and2 wf g hop idx j hargs, evalF_and2 wf g hop idx j hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
            · cases b
              · exact Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i idx hargs, hb x (agreeOn_tail hx)]; simp⟩
              · rcases getD_inv (Or.inl (constOnS_false_fn _)) hw i with ⟨bi, hbi⟩ | hnd
                · exact Or.inl ⟨bi, fun x hx => by rw [evalF_and2 wf g hop i idx hargs, hb x (agreeOn_tail hx), hbi x hx]; simp⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_and2 wf g hop i idx hargs, evalF_and2 wf g hop i idx hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
        | cons _ _ => rw [hargs] at hcap; simp at hcap
  · cases hargs : g.inputs with
    | nil => exact Or.inl ⟨false, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.any_nil]⟩
    | cons i r1 =>
      cases r1 with
      | nil =>
        rcases getD_inv (Or.inl (constOnS_false_fn _)) hw i with ⟨b, hb⟩ | hnd
        · exact Or.inl ⟨b, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hb x hx]⟩
        · exact Or.inr (fun x y hx hy hxy => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hnd x y hx hy hxy])
      | cons j r2 =>
        cases r2 with
        | nil =>
          rcases hk.2 with hlt | ⟨idx, hidx, ⟨b, hb⟩⟩
          · rw [hargs] at hlt; simp at hlt
          · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
            rcases hidx with rfl | rfl
            · cases b
              · rcases getD_inv (Or.inl (constOnS_false_fn _)) hw j with ⟨bj, hbj⟩ | hnd
                · exact Or.inl ⟨bj, fun x hx => by rw [evalF_or2 wf g hop idx j hargs, hb x (agreeOn_tail hx), hbj x hx]; simp⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_or2 wf g hop idx j hargs, evalF_or2 wf g hop idx j hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
              · exact Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop idx j hargs, hb x (agreeOn_tail hx)]; rfl⟩
            · cases b
              · rcases getD_inv (Or.inl (constOnS_false_fn _)) hw i with ⟨bi, hbi⟩ | hnd
                · exact Or.inl ⟨bi, fun x hx => by rw [evalF_or2 wf g hop i idx hargs, hb x (agreeOn_tail hx), hbi x hx]; simp⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_or2 wf g hop i idx hargs, evalF_or2 wf g hop i idx hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
              · exact Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i idx hargs, hb x (agreeOn_tail hx)]; simp⟩
        | cons _ _ => rw [hargs] at hcap; simp at hcap
  · have hbin := hk.1; simp [isBinary, hop] at hbin

theorem evalF_killedS_inv2 {S : List (Fin 6 × Bool)} {v : Fin 6} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, (constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f) ∨ noDepS S v f)
    (g : Gate) (hlg : legal g) (hk : killedGateS S wf g) :
    (constOnS ((v, false) :: S) (evalF wf g) ∧ constOnS ((v, true) :: S) (evalF wf g)) ∨ noDepS S v (evalF wf g) := by
  have hcap := hlg.2
  rcases hlg.1 with hop | hop | hop
  · cases hargs : g.inputs with
    | nil => exact Or.inl ⟨⟨true, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.all_nil]⟩,
                           ⟨true, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.all_nil]⟩⟩
    | cons i r1 =>
      cases r1 with
      | nil =>
        rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
        · exact Or.inl ⟨⟨b0, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hb0 x hx]⟩,
                        ⟨b1, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hb1 x hx]⟩⟩
        · exact Or.inr (fun x y hx hy hxy => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hnd x y hx hy hxy])
      | cons j r2 =>
        cases r2 with
        | nil =>
          rcases hk.2 with hlt | ⟨idx, hidx, ⟨b, hb⟩⟩
          · rw [hargs] at hlt; simp at hlt
          · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
            rcases hidx with rfl | rfl
            · cases b
              · exact Or.inl ⟨⟨false, fun x hx => by rw [evalF_and2 wf g hop idx j hargs, hb x (agreeOn_tail hx)]; rfl⟩,
                              ⟨false, fun x hx => by rw [evalF_and2 wf g hop idx j hargs, hb x (agreeOn_tail hx)]; rfl⟩⟩
              · rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw j with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
                · exact Or.inl ⟨⟨b0, fun x hx => by rw [evalF_and2 wf g hop idx j hargs, hb x (agreeOn_tail hx), hb0 x hx]; simp⟩,
                                ⟨b1, fun x hx => by rw [evalF_and2 wf g hop idx j hargs, hb x (agreeOn_tail hx), hb1 x hx]; simp⟩⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_and2 wf g hop idx j hargs, evalF_and2 wf g hop idx j hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
            · cases b
              · exact Or.inl ⟨⟨false, fun x hx => by rw [evalF_and2 wf g hop i idx hargs, hb x (agreeOn_tail hx)]; simp⟩,
                              ⟨false, fun x hx => by rw [evalF_and2 wf g hop i idx hargs, hb x (agreeOn_tail hx)]; simp⟩⟩
              · rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
                · exact Or.inl ⟨⟨b0, fun x hx => by rw [evalF_and2 wf g hop i idx hargs, hb x (agreeOn_tail hx), hb0 x hx]; simp⟩,
                                ⟨b1, fun x hx => by rw [evalF_and2 wf g hop i idx hargs, hb x (agreeOn_tail hx), hb1 x hx]; simp⟩⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_and2 wf g hop i idx hargs, evalF_and2 wf g hop i idx hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
        | cons _ _ => rw [hargs] at hcap; simp at hcap
  · cases hargs : g.inputs with
    | nil => exact Or.inl ⟨⟨false, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.any_nil]⟩,
                           ⟨false, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.any_nil]⟩⟩
    | cons i r1 =>
      cases r1 with
      | nil =>
        rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
        · exact Or.inl ⟨⟨b0, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hb0 x hx]⟩,
                        ⟨b1, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hb1 x hx]⟩⟩
        · exact Or.inr (fun x y hx hy hxy => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hnd x y hx hy hxy])
      | cons j r2 =>
        cases r2 with
        | nil =>
          rcases hk.2 with hlt | ⟨idx, hidx, ⟨b, hb⟩⟩
          · rw [hargs] at hlt; simp at hlt
          · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
            rcases hidx with rfl | rfl
            · cases b
              · rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw j with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
                · exact Or.inl ⟨⟨b0, fun x hx => by rw [evalF_or2 wf g hop idx j hargs, hb x (agreeOn_tail hx), hb0 x hx]; simp⟩,
                                ⟨b1, fun x hx => by rw [evalF_or2 wf g hop idx j hargs, hb x (agreeOn_tail hx), hb1 x hx]; simp⟩⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_or2 wf g hop idx j hargs, evalF_or2 wf g hop idx j hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
              · exact Or.inl ⟨⟨true, fun x hx => by rw [evalF_or2 wf g hop idx j hargs, hb x (agreeOn_tail hx)]; rfl⟩,
                              ⟨true, fun x hx => by rw [evalF_or2 wf g hop idx j hargs, hb x (agreeOn_tail hx)]; rfl⟩⟩
            · cases b
              · rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
                · exact Or.inl ⟨⟨b0, fun x hx => by rw [evalF_or2 wf g hop i idx hargs, hb x (agreeOn_tail hx), hb0 x hx]; simp⟩,
                                ⟨b1, fun x hx => by rw [evalF_or2 wf g hop i idx hargs, hb x (agreeOn_tail hx), hb1 x hx]; simp⟩⟩
                · exact Or.inr (fun x y hx hy hxy => by rw [evalF_or2 wf g hop i idx hargs, evalF_or2 wf g hop i idx hargs, hb x hx, hb y hy, hnd x y hx hy hxy])
              · exact Or.inl ⟨⟨true, fun x hx => by rw [evalF_or2 wf g hop i idx hargs, hb x (agreeOn_tail hx)]; simp⟩,
                              ⟨true, fun x hx => by rw [evalF_or2 wf g hop i idx hargs, hb x (agreeOn_tail hx)]; simp⟩⟩
        | cons _ _ => rw [hargs] at hcap; simp at hcap
  · have hbin := hk.1; simp [isBinary, hop] at hbin

theorem zero_diff_inv (S : List (Fin 6 × Bool)) (v : Fin 6) (c : Bool) (gs : List Gate) (hg : ∀ g ∈ gs, legal g) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)),
      (∀ f ∈ wf, constOnS ((v, c) :: S) f ∨ noDepS S v f) →
      killedCountS ((v, c) :: S) wf gs = killedCountS S wf gs →
      ∀ f ∈ gs.foldl (fun w g => w ++ [evalF w g]) wf, constOnS ((v, c) :: S) f ∨ noDepS S v f := by
  induction gs with
  | nil => intro wf hw _; exact hw
  | cons g gs ih =>
    intro wf hw heq
    have hlg := hg g (by simp)
    have hmono := killedCountS_mono S v c (wf ++ [evalF wf g]) gs
    have hnew : constOnS ((v, c) :: S) (evalF wf g) ∨ noDepS S v (evalF wf g) := by
      by_cases hkS : killedGateS S wf g
      · exact evalF_killedS_inv1 hw g hlg hkS
      · have hnk' : ¬ killedGateS ((v, c) :: S) wf g := by
          intro hk'
          rw [killedCountS_cons_of_pos hk', killedCountS_cons_of_neg hkS] at heq
          omega
        rcases hlg.1 with hop | hop | hop
        · have hbin : isBinary g = true := by simp [isBinary, hop]
          have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk' ⟨hbin, Or.inl hlt⟩
          have hcap := hlg.2
          cases hargs : g.inputs with
          | nil => rw [hargs] at hlen; simp at hlen
          | cons i r1 =>
            cases r1 with
            | nil => rw [hargs] at hlen; simp at hlen
            | cons j r2 =>
              cases r2 with
              | nil =>
                have hi_nc : ¬ constOnS ((v, c) :: S) (wf.getD i (fun _ => false)) :=
                  fun hc => hnk' ⟨hbin, Or.inr ⟨i, by simp [hargs], hc⟩⟩
                have hj_nc : ¬ constOnS ((v, c) :: S) (wf.getD j (fun _ => false)) :=
                  fun hc => hnk' ⟨hbin, Or.inr ⟨j, by simp [hargs], hc⟩⟩
                have hi_nd := (getD_inv (Or.inl (constOnS_false_fn _)) hw i).resolve_left hi_nc
                have hj_nd := (getD_inv (Or.inl (constOnS_false_fn _)) hw j).resolve_left hj_nc
                right; intro x y hx hy hxy
                rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hi_nd x y hx hy hxy, hj_nd x y hx hy hxy]
              | cons _ _ => rw [hargs] at hcap; simp at hcap
        · have hbin : isBinary g = true := by simp [isBinary, hop]
          have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk' ⟨hbin, Or.inl hlt⟩
          have hcap := hlg.2
          cases hargs : g.inputs with
          | nil => rw [hargs] at hlen; simp at hlen
          | cons i r1 =>
            cases r1 with
            | nil => rw [hargs] at hlen; simp at hlen
            | cons j r2 =>
              cases r2 with
              | nil =>
                have hi_nc : ¬ constOnS ((v, c) :: S) (wf.getD i (fun _ => false)) :=
                  fun hc => hnk' ⟨hbin, Or.inr ⟨i, by simp [hargs], hc⟩⟩
                have hj_nc : ¬ constOnS ((v, c) :: S) (wf.getD j (fun _ => false)) :=
                  fun hc => hnk' ⟨hbin, Or.inr ⟨j, by simp [hargs], hc⟩⟩
                have hi_nd := (getD_inv (Or.inl (constOnS_false_fn _)) hw i).resolve_left hi_nc
                have hj_nd := (getD_inv (Or.inl (constOnS_false_fn _)) hw j).resolve_left hj_nc
                right; intro x y hx hy hxy
                rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hi_nd x y hx hy hxy, hj_nd x y hx hy hxy]
              | cons _ _ => rw [hargs] at hcap; simp at hcap
        · exact evalF_not_inv_S hw g hop
    have htail_eq : killedCountS ((v, c) :: S) (wf ++ [evalF wf g]) gs = killedCountS S (wf ++ [evalF wf g]) gs := by
      by_cases hkS : killedGateS S wf g
      · rw [killedCountS_cons_of_pos hkS, killedCountS_cons_of_pos (killedGateS_cons hkS)] at heq; omega
      · have hnk' : ¬ killedGateS ((v, c) :: S) wf g := by
          intro hk'; rw [killedCountS_cons_of_pos hk', killedCountS_cons_of_neg hkS] at heq; omega
        rw [killedCountS_cons_of_neg hkS, killedCountS_cons_of_neg hnk'] at heq; exact heq
    apply ih (fun t ht => hg t (by simp [ht])) (wf ++ [evalF wf g]) _ htail_eq
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hw f hf
    · exact (List.mem_singleton.mp hf) ▸ hnew

theorem one_diff_killed {S : List (Fin 6 × Bool)} {v : Fin 6} {c : Bool} {gs : List Gate} {out : ℕ}
    (hg : ∀ g ∈ gs, legal g) {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, constOnS ((v, c) :: S) f ∨ noDepS S v f)
    (hnc : ¬ constOnS ((v, c) :: S) ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)))
    (hnd : ¬ noDepS S v ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false))) :
    killedCountS S wf gs + 1 ≤ killedCountS ((v, c) :: S) wf gs := by
  have hmono := killedCountS_mono S v c wf gs
  by_contra hlt
  have heq : killedCountS ((v, c) :: S) wf gs = killedCountS S wf gs := by omega
  have hall := zero_diff_inv S v c gs hg wf hw heq
  rcases getD_inv (Or.inl (constOnS_false_fn _)) hall out with hc | hd
  · exact hnc hc
  · exact hnd hd

theorem promote_constOnS {S : List (Fin 6 × Bool)} {v : Fin 6} (hvS : ∀ p ∈ S, p.1 ≠ v)
    {f : (Fin 6 → Bool) → Bool}
    (hf : (constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f) ∨ noDepS S v f)
    {c : Bool} (hc : constOnS ((v, c) :: S) f) :
    constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f := by
  rcases hf with h2 | hnd
  · exact h2
  · obtain ⟨b, hb⟩ := hc
    have hsame : ∀ d : Bool, constOnS ((v, d) :: S) f := fun d =>
      ⟨b, fun x hx => by
        have hx' := agreeOn_upd hvS (agreeOn_tail hx) c
        rw [hnd x (fun u => if u = v then c else x u) (agreeOn_tail hx) (agreeOn_tail hx') (fun u hu => by simp [hu])]
        exact hb _ hx'⟩
    exact ⟨hsame false, hsame true⟩

theorem two_diff_step {S : List (Fin 6 × Bool)} {v : Fin 6} (hvS : ∀ p ∈ S, p.1 ≠ v)
    {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, (constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f) ∨ noDepS S v f)
    (g : Gate) (hlg : legal g) (hbin : isBinary g = true) (hnkS : ¬ killedGateS S wf g)
    (hk : killedGateS ((v, false) :: S) wf g ∨ killedGateS ((v, true) :: S) wf g) :
    ∃ c : Bool, killedGateS ((v, c) :: S) wf g ∧ (constOnS ((v, c) :: S) (evalF wf g) ∨ noDepS S v (evalF wf g)) := by
  have hw0 : ∀ f ∈ wf, constOnS ((v, false) :: S) f ∨ noDepS S v f := fun f hf =>
    (hw f hf).elim (fun h => Or.inl h.1) Or.inr
  have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnkS ⟨hbin, Or.inl hlt⟩
  have hcap := hlg.2
  cases hargs : g.inputs with
  | nil => rw [hargs] at hlen; simp at hlen
  | cons i r1 =>
    cases r1 with
    | nil => rw [hargs] at hlen; simp at hlen
    | cons j r2 =>
      cases r2 with
      | cons _ _ => rw [hargs] at hcap; simp at hcap
      | nil =>
        have hmem : (constOnS ((v, false) :: S) (wf.getD i (fun _ => false)) ∧ constOnS ((v, true) :: S) (wf.getD i (fun _ => false))) ∨
            (constOnS ((v, false) :: S) (wf.getD j (fun _ => false)) ∧ constOnS ((v, true) :: S) (wf.getD j (fun _ => false))) := by
          rcases hk with ⟨_, hlt | ⟨idx, hidx, hc⟩⟩ | ⟨_, hlt | ⟨idx, hidx, hc⟩⟩
          · rw [hargs] at hlt; simp at hlt
          · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
            rcases hidx with rfl | rfl
            · exact Or.inl (promote_constOnS hvS (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw idx) hc)
            · exact Or.inr (promote_constOnS hvS (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw idx) hc)
          · rw [hargs] at hlt; simp at hlt
          · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
            rcases hidx with rfl | rfl
            · exact Or.inl (promote_constOnS hvS (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw idx) hc)
            · exact Or.inr (promote_constOnS hvS (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw idx) hc)
        rcases hlg.1 with hop | hop | hop
        · rcases hmem with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩
          · cases b0
            · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨false, hb0⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx]; rfl⟩⟩
            · cases b1
              · refine ⟨true, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨false, hb1⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb1 x hx]; rfl⟩⟩
              · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨true, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOnS_false_fn _)) hw0 j with ⟨bj, hbj⟩ | hnd
                · exact Or.inl ⟨bj, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx, hbj x hx]; simp⟩
                · right; intro x y hxS hyS hxy
                  have hx : wf.getD i (fun _ => false) x = true := by
                    cases hxv : x v
                    · exact hb0 x (agreeOn_cons_of hxS hxv)
                    · exact hb1 x (agreeOn_cons_of hxS hxv)
                  have hy : wf.getD i (fun _ => false) y = true := by
                    cases hyv : y v
                    · exact hb0 y (agreeOn_cons_of hyS hyv)
                    · exact hb1 y (agreeOn_cons_of hyS hyv)
                  rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hx, hy, hnd x y hxS hyS hxy]
          · cases b0
            · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨false, hb0⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx]; simp⟩⟩
            · cases b1
              · refine ⟨true, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨false, hb1⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb1 x hx]; simp⟩⟩
              · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨true, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOnS_false_fn _)) hw0 i with ⟨bi, hbi⟩ | hnd
                · exact Or.inl ⟨bi, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx, hbi x hx]; simp⟩
                · right; intro x y hxS hyS hxy
                  have hx : wf.getD j (fun _ => false) x = true := by
                    cases hxv : x v
                    · exact hb0 x (agreeOn_cons_of hxS hxv)
                    · exact hb1 x (agreeOn_cons_of hxS hxv)
                  have hy : wf.getD j (fun _ => false) y = true := by
                    cases hyv : y v
                    · exact hb0 y (agreeOn_cons_of hyS hyv)
                    · exact hb1 y (agreeOn_cons_of hyS hyv)
                  rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hx, hy, hnd x y hxS hyS hxy]
        · rcases hmem with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩
          · cases b0
            · cases b1
              · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨false, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOnS_false_fn _)) hw0 j with ⟨bj, hbj⟩ | hnd
                · exact Or.inl ⟨bj, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx, hbj x hx]; simp⟩
                · right; intro x y hxS hyS hxy
                  have hx : wf.getD i (fun _ => false) x = false := by
                    cases hxv : x v
                    · exact hb0 x (agreeOn_cons_of hxS hxv)
                    · exact hb1 x (agreeOn_cons_of hxS hxv)
                  have hy : wf.getD i (fun _ => false) y = false := by
                    cases hyv : y v
                    · exact hb0 y (agreeOn_cons_of hyS hyv)
                    · exact hb1 y (agreeOn_cons_of hyS hyv)
                  rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hx, hy, hnd x y hxS hyS hxy]
              · refine ⟨true, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨true, hb1⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb1 x hx]; rfl⟩⟩
            · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨true, hb0⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx]; rfl⟩⟩
          · cases b0
            · cases b1
              · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨false, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOnS_false_fn _)) hw0 i with ⟨bi, hbi⟩ | hnd
                · exact Or.inl ⟨bi, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx, hbi x hx]; simp⟩
                · right; intro x y hxS hyS hxy
                  have hx : wf.getD j (fun _ => false) x = false := by
                    cases hxv : x v
                    · exact hb0 x (agreeOn_cons_of hxS hxv)
                    · exact hb1 x (agreeOn_cons_of hxS hxv)
                  have hy : wf.getD j (fun _ => false) y = false := by
                    cases hyv : y v
                    · exact hb0 y (agreeOn_cons_of hyS hyv)
                    · exact hb1 y (agreeOn_cons_of hyS hyv)
                  rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hx, hy, hnd x y hxS hyS hxy]
              · refine ⟨true, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨true, hb1⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb1 x hx]; simp⟩⟩
            · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨true, hb0⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx]; simp⟩⟩
        · simp [isBinary, hop] at hbin

theorem two_diff_killed (S : List (Fin 6 × Bool)) (v : Fin 6) (hvS : ∀ p ∈ S, p.1 ≠ v)
    (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)),
      (∀ f ∈ wf, (constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f) ∨ noDepS S v f) →
      ¬ constOnS ((v, false) :: S) ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)) →
      ¬ constOnS ((v, true) :: S) ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)) →
      ¬ noDepS S v ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)) →
      killedCountS S wf gs + 2 ≤ killedCountS ((v, false) :: S) wf gs ∨
      killedCountS S wf gs + 2 ≤ killedCountS ((v, true) :: S) wf gs := by
  induction gs with
  | nil =>
    intro wf hw hnc0 _ hnd
    rcases getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw out with ⟨h0, _⟩ | hd
    · exact False.elim (hnc0 h0)
    · exact False.elim (hnd hd)
  | cons g gs ih =>
    intro wf hw hnc0 hnc1 hnd
    have hlg := hg g (by simp)
    have hg' : ∀ t ∈ gs, legal t := fun t ht => hg t (by simp [ht])
    cases hbin : isBinary g
    · have hop : g.op = .not := by
        rcases hlg.1 with h | h | h
        · simp [isBinary, h] at hbin
        · simp [isBinary, h] at hbin
        · exact h
      have hnkS : ¬ killedGateS S wf g := fun hk => by have h1 := hk.1; rw [hbin] at h1; exact Bool.noConfusion h1
      have hnk0 : ¬ killedGateS ((v, false) :: S) wf g := fun hk => by have h1 := hk.1; rw [hbin] at h1; exact Bool.noConfusion h1
      have hnk1 : ¬ killedGateS ((v, true) :: S) wf g := fun hk => by have h1 := hk.1; rw [hbin] at h1; exact Bool.noConfusion h1
      rw [killedCountS_cons_of_neg hnkS, killedCountS_cons_of_neg hnk0, killedCountS_cons_of_neg hnk1]
      apply ih hg' (wf ++ [evalF wf g]) _ hnc0 hnc1 hnd
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hw f hf
      · exact (List.mem_singleton.mp hf) ▸ evalF_not_inv2_S hw g hop
    · by_cases hkS : killedGateS S wf g
      · rw [killedCountS_cons_of_pos hkS, killedCountS_cons_of_pos (killedGateS_cons hkS), killedCountS_cons_of_pos (killedGateS_cons hkS)]
        have hih := ih hg' (wf ++ [evalF wf g]) (by
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact hw f hf
          · exact (List.mem_singleton.mp hf) ▸ evalF_killedS_inv2 hw g hlg hkS) hnc0 hnc1 hnd
        rcases hih with h0 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · by_cases hk : killedGateS ((v, false) :: S) wf g ∨ killedGateS ((v, true) :: S) wf g
        · obtain ⟨c, hkc, hnew⟩ := two_diff_step hvS hw g hlg hbin hkS hk
          have hwc : ∀ f ∈ wf ++ [evalF wf g], constOnS ((v, c) :: S) f ∨ noDepS S v f := by
            intro f hf
            rcases List.mem_append.mp hf with hf | hf
            · exact (hw f hf).elim (fun h => Or.inl (by cases c; exact h.1; exact h.2)) Or.inr
            · exact (List.mem_singleton.mp hf) ▸ hnew
          have hncc : ¬ constOnS ((v, c) :: S) ((gs.foldl (fun w g => w ++ [evalF w g]) (wf ++ [evalF wf g])).getD out (fun _ => false)) := by
            cases c; exact hnc0; exact hnc1
          have htail := one_diff_killed hg' hwc hncc hnd
          have htot : killedCountS S wf (g :: gs) + 2 ≤ killedCountS ((v, c) :: S) wf (g :: gs) := by
            rw [killedCountS_cons_of_neg hkS, killedCountS_cons_of_pos hkc]; omega
          cases c
          · exact Or.inl htot
          · exact Or.inr htot
        · have hnk0 : ¬ killedGateS ((v, false) :: S) wf g := fun h => hk (Or.inl h)
          have hnk1 : ¬ killedGateS ((v, true) :: S) wf g := fun h => hk (Or.inr h)
          rw [killedCountS_cons_of_neg hkS, killedCountS_cons_of_neg hnk0, killedCountS_cons_of_neg hnk1]
          have hnew : noDepS S v (evalF wf g) := by
            rcases hlg.1 with hop | hop | hop
            · have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk0 ⟨hbin, Or.inl hlt⟩
              have hcap := hlg.2
              cases hargs : g.inputs with
              | nil => rw [hargs] at hlen; simp at hlen
              | cons i r1 =>
                cases r1 with
                | nil => rw [hargs] at hlen; simp at hlen
                | cons j r2 =>
                  cases r2 with
                  | nil =>
                    have hi_nd : noDepS S v (wf.getD i (fun _ => false)) :=
                      (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i).resolve_left
                        (fun h => hnk0 ⟨hbin, Or.inr ⟨i, by simp [hargs], h.1⟩⟩)
                    have hj_nd : noDepS S v (wf.getD j (fun _ => false)) :=
                      (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw j).resolve_left
                        (fun h => hnk0 ⟨hbin, Or.inr ⟨j, by simp [hargs], h.1⟩⟩)
                    intro x y hx hy hxy
                    rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hi_nd x y hx hy hxy, hj_nd x y hx hy hxy]
                  | cons _ _ => rw [hargs] at hcap; simp at hcap
            · have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk0 ⟨hbin, Or.inl hlt⟩
              have hcap := hlg.2
              cases hargs : g.inputs with
              | nil => rw [hargs] at hlen; simp at hlen
              | cons i r1 =>
                cases r1 with
                | nil => rw [hargs] at hlen; simp at hlen
                | cons j r2 =>
                  cases r2 with
                  | nil =>
                    have hi_nd : noDepS S v (wf.getD i (fun _ => false)) :=
                      (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw i).resolve_left
                        (fun h => hnk0 ⟨hbin, Or.inr ⟨i, by simp [hargs], h.1⟩⟩)
                    have hj_nd : noDepS S v (wf.getD j (fun _ => false)) :=
                      (getD_inv (Or.inl ⟨constOnS_false_fn _, constOnS_false_fn _⟩) hw j).resolve_left
                        (fun h => hnk0 ⟨hbin, Or.inr ⟨j, by simp [hargs], h.1⟩⟩)
                    intro x y hx hy hxy
                    rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hi_nd x y hx hy hxy, hj_nd x y hx hy hxy]
                  | cons _ _ => rw [hargs] at hcap; simp at hcap
            · simp [isBinary, hop] at hbin
          apply ih hg' (wf ++ [evalF wf g]) _ hnc0 hnc1 hnd
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact hw f hf
          · exact (List.mem_singleton.mp hf) ▸ Or.inr hnew

def initF : List ((Fin 6 → Bool) → Bool) := List.ofFn (fun i : Fin 6 => fun x => x i)

theorem initF_len : initF.length = 6 := by simp [initF]

theorem initF_inv_S2 (S : List (Fin 6 × Bool)) (v : Fin 6) :
    ∀ f ∈ initF, (constOnS ((v, false) :: S) f ∧ constOnS ((v, true) :: S) f) ∨ noDepS S v f := by
  intro f hf
  simp only [initF, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  by_cases h : i = v
  · subst h
    exact Or.inl ⟨⟨false, fun x hx => hx (i, false) List.mem_cons_self⟩,
                  ⟨true, fun x hx => hx (i, true) List.mem_cons_self⟩⟩
  · exact Or.inr (fun x y _ _ hxy => hxy i h)


theorem initF_agree (full : List W) (hlen : full.length = 6) : agreeW full initF full := by
  refine ⟨by rw [initF_len, hlen], fun i k => ?_⟩
  by_cases hi : i < 6
  · have hif : i < full.length := hlen ▸ hi
    have hgetF : initF.getD i (fun _ => false) = fun x => x ⟨i, hi⟩ := by
      unfold initF
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
    rw [hgetF]
  · have hif : full.length ≤ i := by omega
    have hifF : initF.length ≤ i := by rw [initF_len]; omega
    rw [List.getD_eq_default _ _ hif, List.getD_eq_default _ _ hifF]
    change (0#120)[k.val] = false; simp

theorem fold_out_eq (gs : List Gate) (o : ℕ)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    (gs.foldl (fun w g => w ++ [evalF w g]) initF).getD o (fun _ => false) = target := by
  funext x
  have hmap := evalF_fold_eval gs initF x
  have hget := congrArg (fun l : List Bool => l.getD o false) hmap
  have hinit : initF.map (fun f => f x) = List.ofFn x := by simp [initF]
  rw [hinit] at hget
  have hlhs : ((gs.foldl (fun w g => w ++ [evalF w g]) initF).map (fun f => f x)).getD o false =
      ((gs.foldl (fun w g => w ++ [evalF w g]) initF).getD o (fun _ => false)) x := by
    by_cases ho : o < (gs.foldl (fun w g => w ++ [evalF w g]) initF).length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ho]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt ho)]
  rw [hlhs] at hget
  exact hget.trans (he x)


def TreeBound (S : List (Fin 6 × Bool)) (B : ℕ) : Prop :=
  ∀ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, legal g) →
    (∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) →
    B < binaryCost gs - killedCountS S initF gs

theorem leaf_bound (S : List (Fin 6 × Bool)) (bsub : ℕ)
    (rows full : List W) (hf : full.length = 6) (hsmall : rows.length + bsub ≤ 256)
    (hnorm : ∀ u ∈ rows, isNorm u ∧ u ≠ 0)
    (hS : ∀ p ∈ S, full.getD p.1.val 0 = if p.2 then ~~~0 else 0)
    (hi : ∀ u ∈ full, holds rows.toFinset u) (nd : rows.Nodup)
    (rej : searchW bsub rows = false)
    (samp : ∀ k : Fin 120, target (fun i => (full.getD i.val 0)[k.val]) = (~~~goal)[k.val]) :
    TreeBound S bsub := by
  intro gs o hg he
  by_contra! low
  have lift {a b : ℕ} {av : Finset W} (h : a ≤ b) (hr : buildN goal a av) : buildN goal b av := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have evC (k : Fin 120) : (gs.foldl step (full.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (full.getD i.val 0)
    have same : List.ofFn x = full.map (bit k) := by
      apply List.ext_getElem
      · simp [hf]
      · intro i hi' hj'
        have hlt : i < full.length := by simpa using hj'
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (full.map (bit k)) = bit k (~~~goal)
    rw [← same, he]; exact samp k
  have hav : ∀ u ∈ rows.toFinset, isNorm u ∧ u ≠ 0 := fun u hu => hnorm u (List.mem_toFinset.mp hu)
  have run := compile_saved_S S full hS gs o hg initF full rows.toFinset hav (initF_agree full hf) hi evC
  exact Bool.noConfusion (rej.symm.trans (searchW_complete bsub rows nd hsmall (lift low run)))

theorem step_ge1 (S : List (Fin 6 × Bool)) (v : Fin 6) (c : Bool) (bsub : ℕ)
    (hnc : ¬ constOnS ((v, c) :: S) target)
    (hnd : ¬ noDepS S v target)
    (hchild : TreeBound ((v, c) :: S) bsub) :
    TreeBound S (bsub + 1) := by
  intro gs o hg he
  have hout := fold_out_eq gs o he
  have hwc : ∀ f ∈ initF, constOnS ((v, c) :: S) f ∨ noDepS S v f := fun f hf =>
    (initF_inv_S2 S v f hf).elim (fun h => Or.inl (by cases c; exact h.1; exact h.2)) Or.inr
  have h1 := one_diff_killed hg hwc (hout ▸ hnc) (hout ▸ hnd)
  have hc := hchild gs o hg he
  omega

theorem step_ge2 (S : List (Fin 6 × Bool)) (v : Fin 6) (bsub : ℕ)
    (hvS : ∀ p ∈ S, p.1 ≠ v)
    (hnc0 : ¬ constOnS ((v, false) :: S) target)
    (hnc1 : ¬ constOnS ((v, true) :: S) target)
    (hnd : ¬ noDepS S v target)
    (hc0 : TreeBound ((v, false) :: S) bsub)
    (hc1 : TreeBound ((v, true) :: S) bsub) :
    TreeBound S (bsub + 2) := by
  intro gs o hg he
  have hout := fold_out_eq gs o he
  have h2 := two_diff_killed S v hvS gs o hg initF (initF_inv_S2 S v) (hout ▸ hnc0) (hout ▸ hnc1) (hout ▸ hnd)
  rcases h2 with hk0 | hk1
  · have h := hc0 gs o hg he; omega
  · have h := hc1 gs o hg he; omega

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))





def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 16]⟩], 17⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

def w_3_0 : W := BitVec.ofNat 120 0x000000004b2d57200000000b8fc0f0
def w_3_1 : W := BitVec.ofNat 120 0xffffffffffa8b41000000000000000
def w_3_2 : W := BitVec.ofNat 120 0x00000000559a6d400000000b8fc0f0
def w_3_3 : W := BitVec.ofNat 120 0x0000000066e38e800000000b8fc0f0
def rows_3 : List W := [w_3_0, w_3_1, w_3_2, w_3_3]
def rowsN_3 : List ℕ := [0x000000004b2d57200000000b8fc0f0, 0xffffffffffa8b41000000000000000, 0x00000000559a6d400000000b8fc0f0, 0x0000000066e38e800000000b8fc0f0]
def full_3 : List W := [(~~~w_3_0), (~~~w_3_1), (0 : W), w_3_2, w_3_3, (0 : W)]
theorem rows_nat_3 : rows_3.map BitVec.toNat = rowsN_3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN_3 : searchC 5 rowsN_3 = false := by decide +kernel
theorem reject_3 : searchW 5 rows_3 = false :=
  searchW_of_fast 5 rows_3 (by rw [rows_nat_3]; exact rejectN_3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok_3 : ∀ k : Fin 120, target (fun i => (full_3.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel
theorem rows_norm_3 : ∀ u ∈ rows_3, isNorm u ∧ u ≠ 0 := by
  intro u hu
  simp only [rows_3, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
theorem full_holds_3 : ∀ u ∈ full_3, holds rows_3.toFinset u := by
  intro u hu
  simp only [full_3, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (by rw [norm_not, isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_3]))
  · exact Or.inr (by rw [norm_not, isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_3]))
  · exact Or.inl norm_zero
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_3]))
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_3]))
  · exact Or.inl norm_zero
theorem tb_3 : TreeBound [(⟨2, by decide⟩, false), (⟨5, by decide⟩, false)] 5 :=
  leaf_bound [(⟨2, by decide⟩, false), (⟨5, by decide⟩, false)] 5 rows_3 full_3 rfl (by decide) rows_norm_3 (by decide +kernel) full_holds_3 (by decide +kernel) reject_3 sample_ok_3

def w_4_0 : W := BitVec.ofNat 120 0x01000a028a0144406f759fe79b1e64
def w_4_1 : W := BitVec.ofNat 120 0x01a22b22cb09554064cc7c1e78f1dc
def w_4_2 : W := BitVec.ofNat 120 0xfdfe7f6fdfdbd7d0203c0381f80c3c
def w_4_3 : W := BitVec.ofNat 120 0x03e7ffb7ff6dfd6043c003fe000fc0
def rows_4 : List W := [w_4_0, w_4_1, w_4_2, w_4_3]
def rowsN_4 : List ℕ := [0x01000a028a0144406f759fe79b1e64, 0x01a22b22cb09554064cc7c1e78f1dc, 0xfdfe7f6fdfdbd7d0203c0381f80c3c, 0x03e7ffb7ff6dfd6043c003fe000fc0]
def full_4 : List W := [(~~~w_4_0), (~~~w_4_1), (~~~(0 : W)), w_4_2, w_4_3, (0 : W)]
theorem rows_nat_4 : rows_4.map BitVec.toNat = rowsN_4 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN_4 : searchC 5 rowsN_4 = false := by decide +kernel
theorem reject_4 : searchW 5 rows_4 = false :=
  searchW_of_fast 5 rows_4 (by rw [rows_nat_4]; exact rejectN_4)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok_4 : ∀ k : Fin 120, target (fun i => (full_4.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel
theorem rows_norm_4 : ∀ u ∈ rows_4, isNorm u ∧ u ≠ 0 := by
  intro u hu
  simp only [rows_4, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
theorem full_holds_4 : ∀ u ∈ full_4, holds rows_4.toFinset u := by
  intro u hu
  simp only [full_4, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (by rw [norm_not, isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_4]))
  · exact Or.inr (by rw [norm_not, isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_4]))
  · exact Or.inl norm_allOnes
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_4]))
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_4]))
  · exact Or.inl norm_zero
theorem tb_4 : TreeBound [(⟨2, by decide⟩, true), (⟨5, by decide⟩, false)] 5 :=
  leaf_bound [(⟨2, by decide⟩, true), (⟨5, by decide⟩, false)] 5 rows_4 full_4 rfl (by decide) rows_norm_4 (by decide +kernel) full_holds_4 (by decide +kernel) reject_4 sample_ok_4

theorem hnd_1 : ¬ noDepS [(⟨5, by decide⟩, false)] ⟨2, by decide⟩ target := by
  intro hd
  have heq := hd (fun i => Nat.testBit 0 i.val) (fun i => Nat.testBit 4 i.val) (by decide) (by decide) (by decide)
  have hne : target (fun i => Nat.testBit 0 i.val) ≠ target (fun i => Nat.testBit 4 i.val) := by decide +kernel
  exact hne heq
theorem hnc0_1 : ¬ constOnS ((⟨2, by decide⟩, false) :: [(⟨5, by decide⟩, false)]) target := by
  rintro ⟨b, hb⟩
  have h1 := hb (fun i => Nat.testBit 0 i.val) (by decide)
  have h2 := hb (fun i => Nat.testBit 3 i.val) (by decide)
  have hv1 : target (fun i => Nat.testBit 0 i.val) = false := by decide +kernel
  have hv2 : target (fun i => Nat.testBit 3 i.val) = true := by decide +kernel
  rw [hv1] at h1; rw [hv2] at h2; rw [← h1] at h2; exact Bool.noConfusion h2
theorem hnc1_1 : ¬ constOnS ((⟨2, by decide⟩, true) :: [(⟨5, by decide⟩, false)]) target := by
  rintro ⟨b, hb⟩
  have h1 := hb (fun i => Nat.testBit 15 i.val) (by decide)
  have h2 := hb (fun i => Nat.testBit 4 i.val) (by decide)
  have hv1 : target (fun i => Nat.testBit 15 i.val) = false := by decide +kernel
  have hv2 : target (fun i => Nat.testBit 4 i.val) = true := by decide +kernel
  rw [hv1] at h1; rw [hv2] at h2; rw [← h1] at h2; exact Bool.noConfusion h2
theorem tb_1 : TreeBound [(⟨5, by decide⟩, false)] 7 :=
  step_ge2 [(⟨5, by decide⟩, false)] ⟨2, by decide⟩ 5 (by decide) hnc0_1 hnc1_1 hnd_1 tb_3 tb_4

def w_2_0 : W := BitVec.ofNat 120 0x13725ac4abb647207f00fe01ffe470
def w_2_1 : W := BitVec.ofNat 120 0x4a5b7fa26a243f1000fffe000003f0
def w_2_2 : W := BitVec.ofNat 120 0x46cecd09186db60ffffffe0187fff0
def w_2_3 : W := BitVec.ofNat 120 0x60e8e991de8e924000000001f8e000
def w_2_4 : W := BitVec.ofNat 120 0x870f0e1e1f71248000000001ff0000
def rows_2 : List W := [w_2_0, w_2_1, w_2_2, w_2_3, w_2_4]
def rowsN_2 : List ℕ := [0x13725ac4abb647207f00fe01ffe470, 0x4a5b7fa26a243f1000fffe000003f0, 0x46cecd09186db60ffffffe0187fff0, 0x60e8e991de8e924000000001f8e000, 0x870f0e1e1f71248000000001ff0000]
def full_2 : List W := [(~~~w_2_0), (~~~w_2_1), w_2_2, w_2_3, w_2_4, (~~~(0 : W))]
theorem rows_nat_2 : rows_2.map BitVec.toNat = rowsN_2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN_2 : searchC 7 rowsN_2 = false := by decide +kernel
theorem reject_2 : searchW 7 rows_2 = false :=
  searchW_of_fast 7 rows_2 (by rw [rows_nat_2]; exact rejectN_2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok_2 : ∀ k : Fin 120, target (fun i => (full_2.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel
theorem rows_norm_2 : ∀ u ∈ rows_2, isNorm u ∧ u ≠ 0 := by
  intro u hu
  simp only [rows_2, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
theorem full_holds_2 : ∀ u ∈ full_2, holds rows_2.toFinset u := by
  intro u hu
  simp only [full_2, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (by rw [norm_not, isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_2]))
  · exact Or.inr (by rw [norm_not, isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_2]))
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_2]))
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_2]))
  · exact Or.inr (by rw [isNorm_eq_norm (by decide +kernel)]; exact List.mem_toFinset.mpr (by simp [rows_2]))
  · exact Or.inl norm_allOnes
theorem tb_2 : TreeBound [(⟨5, by decide⟩, true)] 7 :=
  leaf_bound [(⟨5, by decide⟩, true)] 7 rows_2 full_2 rfl (by decide) rows_norm_2 (by decide +kernel) full_holds_2 (by decide +kernel) reject_2 sample_ok_2

theorem hnd_0 : ¬ noDepS ([] : List (Fin 6 × Bool)) ⟨5, by decide⟩ target := by
  intro hd
  have heq := hd (fun i => Nat.testBit 12 i.val) (fun i => Nat.testBit 44 i.val) (by decide) (by decide) (by decide)
  have hne : target (fun i => Nat.testBit 12 i.val) ≠ target (fun i => Nat.testBit 44 i.val) := by decide +kernel
  exact hne heq
theorem hnc0_0 : ¬ constOnS ((⟨5, by decide⟩, false) :: ([] : List (Fin 6 × Bool))) target := by
  rintro ⟨b, hb⟩
  have h1 := hb (fun i => Nat.testBit 0 i.val) (by decide)
  have h2 := hb (fun i => Nat.testBit 3 i.val) (by decide)
  have hv1 : target (fun i => Nat.testBit 0 i.val) = false := by decide +kernel
  have hv2 : target (fun i => Nat.testBit 3 i.val) = true := by decide +kernel
  rw [hv1] at h1; rw [hv2] at h2; rw [← h1] at h2; exact Bool.noConfusion h2
theorem hnc1_0 : ¬ constOnS ((⟨5, by decide⟩, true) :: ([] : List (Fin 6 × Bool))) target := by
  rintro ⟨b, hb⟩
  have h1 := hb (fun i => Nat.testBit 32 i.val) (by decide)
  have h2 := hb (fun i => Nat.testBit 35 i.val) (by decide)
  have hv1 : target (fun i => Nat.testBit 32 i.val) = false := by decide +kernel
  have hv2 : target (fun i => Nat.testBit 35 i.val) = true := by decide +kernel
  rw [hv1] at h1; rw [hv2] at h2; rw [← h1] at h2; exact Bool.noConfusion h2
theorem tb_0 : TreeBound ([] : List (Fin 6 × Bool)) 9 :=
  step_ge2 ([] : List (Fin 6 × Bool)) ⟨5, by decide⟩ 7 (by decide) hnc0_0 hnc1_0 hnd_0 tb_1 tb_2


def p1 : Fin 6 → Bool := fun i => Nat.testBit 4 i.val
theorem v1 : target p1 = true := by decide +kernel
def p2 : Fin 6 → Bool := fun i => Nat.testBit 28 i.val
theorem v2 : target p2 = false := by decide +kernel
def p3 : Fin 6 → Bool := fun i => Nat.testBit 30 i.val
theorem v3 : target p3 = true := by decide +kernel
def p4 : Fin 6 → Bool := fun i => Nat.testBit 31 i.val
theorem v4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

theorem checked : HasCircuitSize 6 target 12 ∧ ∀ t : ℕ, HasCircuitSize 6 target t → 12 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo, witness], by decide, witness_ok⟩
  · rintro s ⟨C, fits, size, computes⟩
    have low : 9 < binaryCost C.gates := by
      have htb := tb_0 C.gates C.output fits computes
      omega
    have cap : binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
    change C.gates.length ≤ s at size
    rcases split_not C.gates fits with h0 | ⟨-, pre, g, post, e, hg, hpre, hpost⟩ | h2
    · have e := no_not C.gates C.output h0 p1 p2 le12 ((computes p1).trans v1)
      exact (Bool.false_ne_true (v2.symm.trans ((computes p2).symm.trans e))).elim
    · have val (x : Fin 6 → Bool) : Circuit.eval ⟨pre ++ g :: post, C.output⟩ (List.ofFn x) = target x := by
        rw [← e]; exact computes x
      exact (two_drops pre post g C.output hg hpre hpost p1 p2 p3 p4 le12 le23 le34
        ((val p1).trans v1) ((val p2).trans v2) ((val p3).trans v3) ((val p4).trans v4)).elim
    · omega

end PEqualNP.Outside.V_meta_129478__k12

theorem PEqualNP.Outside.V_meta_129478__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4918002228132868344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4918002228132868344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  PEqualNP.Outside.V_meta_129478__k12.checked
