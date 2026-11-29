import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3026_aux

def stepFee (n : Nat) (c : Fin (n + 3) → Fin 3) (u v : Fin (n + 3)) : Nat :=
  if c v = c u + 1 then 0 else 1

def stepPos (n : Nat) (u : Fin (n + 3)) (d : Bool) : Fin (n + 3) :=
  if d then u + 1 else u - 1

def pos (n : Nat) (i : Fin (n + 3)) (d : Bool) (a : Nat) : Fin (n + 3) :=
  if d then i + Fin.ofNat (n + 3) a else i - Fin.ofNat (n + 3) a

def fee (n : Nat) (c : Fin (n + 3) → Fin 3) (i : Fin (n + 3)) (d : Bool) (s : Nat) : Nat :=
  (Finset.range s).sum (fun j =>
    if c (pos n i d (j + 1)) = c (pos n i d j) + 1 then (0 : Nat) else 1)

def D (n : Nat) (c : Fin (n + 3) → Fin 3) : Nat → Fin (n + 3) → Nat :=
  Nat.rec (fun _ => 0) (fun _ prev v =>
    min (prev (v - 1) + stepFee n c (v - 1) v)
        (prev (v + 1) + stepFee n c (v + 1) v))

def walkEnd (n : Nat) (u : Fin (n + 3)) (steps : List Bool) : Fin (n + 3) :=
  steps.foldl (stepPos n) u

def walkState (n : Nat) (c : Fin (n + 3) → Fin 3) (st : Fin (n + 3) × Nat)
    (steps : List Bool) : Fin (n + 3) × Nat :=
  steps.foldl (fun p d => (stepPos n p.1 d, p.2 + stepFee n c p.1 (stepPos n p.1 d))) st

def listFee (n : Nat) (c : Fin (n + 3) → Fin 3) (u : Fin (n + 3)) (steps : List Bool) : Nat :=
  (walkState n c (u, 0) steps).2

lemma ofNat_succ_eq (n a : Nat) :
    Fin.ofNat (n + 3) (a + 1) = Fin.ofNat (n + 3) a + 1 := by
  ext
  simp [Fin.val_add, Fin.ofNat, Nat.add_mod]

lemma ofNat_add_m (n a : Nat) :
    Fin.ofNat (n + 3) (a + (n + 3)) = Fin.ofNat (n + 3) a := by
  ext
  simp [Fin.ofNat]

lemma pos_zero (n : Nat) (i : Fin (n + 3)) (d : Bool) : pos n i d 0 = i := by
  cases d <;> simp [pos, Fin.ofNat]

lemma pos_succ (n : Nat) (i : Fin (n + 3)) (d : Bool) (a : Nat) :
    pos n i d (a + 1) = stepPos n (pos n i d a) d := by
  cases d
  · simp only [pos, stepPos, Bool.false_eq_true, ↓reduceIte, ofNat_succ_eq, sub_add_eq_sub_sub]
  · simp only [pos, stepPos, ↓reduceIte, ofNat_succ_eq, add_assoc]

lemma pos_add_m (n : Nat) (i : Fin (n + 3)) (d : Bool) (a : Nat) :
    pos n i d (a + (n + 3)) = pos n i d a := by
  cases d <;> simp only [pos, Bool.false_eq_true, ↓reduceIte, ofNat_add_m]

lemma stepPos_cancel (n : Nat) (u : Fin (n + 3)) (d : Bool) :
    stepPos n (stepPos n u d) (!d) = u := by
  cases d <;> simp [stepPos]

lemma adj_neq (n : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (u : Fin (n + 3)) (d : Bool) : c u ≠ c (stepPos n u d) := by
  cases d
  · simp only [stepPos, Bool.false_eq_true, ↓reduceIte]
    have h := hc (u - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  · simp only [stepPos, ↓reduceIte]
    exact hc u

lemma stepFee_symm_sum (a b : Fin 3) (hab : a ≠ b) :
    (if b = a + 1 then (0 : Nat) else 1) + (if a = b + 1 then (0 : Nat) else 1) = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma stepFee_rev_sum (n : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (u : Fin (n + 3)) (d : Bool) :
    stepFee n c u (stepPos n u d) + stepFee n c (stepPos n u d) u = 1 :=
  stepFee_symm_sum (c u) (c (stepPos n u d)) (adj_neq n c hc u d)

lemma fee_succ (n : Nat) (c : Fin (n + 3) → Fin 3) (i : Fin (n + 3)) (d : Bool) (s : Nat) :
    fee n c i d (s + 1) = fee n c i d s + stepFee n c (pos n i d s) (pos n i d (s + 1)) := by
  simp [fee, stepFee, Finset.sum_range_succ]

lemma fee_add_m (n : Nat) (c : Fin (n + 3) → Fin 3) (i : Fin (n + 3)) (d : Bool) (a : Nat) :
    fee n c i d (a + (n + 3)) = fee n c i d a + fee n c i d (n + 3) := by
  induction a with
  | zero => simp [fee]
  | succ a ih =>
    have h1 : a + 1 + (n + 3) = a + (n + 3) + 1 := by omega
    have h2 := fee_succ n c i d (a + (n + 3))
    have h3 := fee_succ n c i d a
    have h4 := pos_add_m n i d a
    have h5 : pos n i d (a + (n + 3) + 1) = pos n i d (a + 1) := by
      rw [← h1]
      exact pos_add_m n i d (a + 1)
    rw [h1, h2, h3, ih, h4, h5]
    omega

lemma fee_mul_m_add (n : Nat) (c : Fin (n + 3) → Fin 3) (i : Fin (n + 3)) (d : Bool) (q s : Nat) :
    fee n c i d (q * (n + 3) + s) = q * fee n c i d (n + 3) + fee n c i d s := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (q + 1) * (n + 3) + s = (q * (n + 3) + s) + (n + 3) := by ring
    rw [h1, fee_add_m, ih]
    ring

lemma walkState_cons (n : Nat) (c : Fin (n + 3) → Fin 3) (st : Fin (n + 3) × Nat)
    (d : Bool) (tl : List Bool) :
    walkState n c st (d :: tl) =
      walkState n c (stepPos n st.1 d, st.2 + stepFee n c st.1 (stepPos n st.1 d)) tl := rfl

lemma walkState_fst (n : Nat) (c : Fin (n + 3) → Fin 3) (u : Fin (n + 3)) (a : Nat)
    (steps : List Bool) :
    (walkState n c (u, a) steps).1 = walkEnd n u steps := by
  induction steps generalizing u a with
  | nil => rfl
  | cons d tl ih =>
    rw [walkState_cons]
    exact ih (stepPos n u d) (a + stepFee n c u (stepPos n u d))

lemma walkState_snd_shift (n : Nat) (c : Fin (n + 3) → Fin 3) (u : Fin (n + 3)) (a : Nat)
    (steps : List Bool) :
    (walkState n c (u, a) steps).2 = a + (walkState n c (u, 0) steps).2 := by
  induction steps generalizing u a with
  | nil => simp [walkState]
  | cons d tl ih =>
    rw [walkState_cons, walkState_cons]
    rw [ih (stepPos n u d) (a + stepFee n c u (stepPos n u d))]
    rw [ih (stepPos n u d) (0 + stepFee n c u (stepPos n u d))]
    omega

lemma walkEnd_append (n : Nat) (u : Fin (n + 3)) (s₁ s₂ : List Bool) :
    walkEnd n u (s₁ ++ s₂) = walkEnd n (walkEnd n u s₁) s₂ := by
  simp [walkEnd, List.foldl_append]

lemma listFee_append (n : Nat) (c : Fin (n + 3) → Fin 3) (u : Fin (n + 3)) (s₁ s₂ : List Bool) :
    listFee n c u (s₁ ++ s₂) = listFee n c u s₁ + listFee n c (walkEnd n u s₁) s₂ := by
  have happ : walkState n c (u, 0) (s₁ ++ s₂) =
      walkState n c (walkState n c (u, 0) s₁) s₂ := by
    simp [walkState, List.foldl_append]
  have h1 : walkState n c (u, 0) s₁ =
      (walkEnd n u s₁, (walkState n c (u, 0) s₁).2) :=
    Prod.ext (walkState_fst n c u 0 s₁) rfl
  simp only [listFee]
  rw [happ, h1]
  exact walkState_snd_shift n c (walkEnd n u s₁) (walkState n c (u, 0) s₁).2 s₂

lemma walkEnd_replicate (n : Nat) (u : Fin (n + 3)) (d : Bool) (s : Nat) :
    walkEnd n u (List.replicate s d) = pos n u d s := by
  induction s with
  | zero => simp [walkEnd, pos_zero]
  | succ s ih =>
    rw [List.replicate_succ', walkEnd_append, ih, pos_succ]
    rfl

lemma listFee_replicate (n : Nat) (c : Fin (n + 3) → Fin 3) (u : Fin (n + 3)) (d : Bool) (s : Nat) :
    listFee n c u (List.replicate s d) = fee n c u d s := by
  induction s with
  | zero => simp [listFee, walkState, fee]
  | succ s ih =>
    rw [List.replicate_succ', listFee_append, ih, walkEnd_replicate, fee_succ, pos_succ]
    simp [listFee, walkState]

lemma walkEnd_pair_cancel (n : Nat) (u : Fin (n + 3)) (d : Bool) :
    walkEnd n u [d, !d] = u := by
  simp [walkEnd, stepPos_cancel]

lemma listFee_pair_cancel (n : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (u : Fin (n + 3)) (d : Bool) :
    listFee n c u [d, !d] = 1 := by
  simp only [listFee, walkState, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rw [stepPos_cancel]
  exact stepFee_rev_sum n c hc u d

lemma list_bool_const_or_adj (l : List Bool) :
    (∃ d : Bool, l = List.replicate l.length d) ∨
    (∃ (p s : List Bool) (d : Bool), l = p ++ [d, !d] ++ s) := by
  induction l with
  | nil => exact Or.inl ⟨true, rfl⟩
  | cons a tl ih =>
    rcases ih with ⟨d, hd⟩ | ⟨p, s, d, hps⟩
    · cases hlen : tl.length with
      | zero =>
        have htl : tl = [] := List.eq_nil_of_length_eq_zero hlen
        subst htl
        exact Or.inl ⟨a, rfl⟩
      | succ k =>
        rw [hlen, List.replicate_succ] at hd
        by_cases had : a = d
        · subst had
          refine Or.inl ⟨a, ?_⟩
          simp [hd, List.replicate_succ]
        · have hd' : d = !a := by cases a <;> cases d <;> simp_all
          subst hd'
          refine Or.inr ⟨[], List.replicate k (!a), a, ?_⟩
          simp [hd]
    · exact Or.inr ⟨a :: p, s, d, by simp [hps]⟩

lemma cancel_reversals (n : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (u : Fin (n + 3)) (steps : List Bool) :
    ∃ (d : Bool) (K p : Nat),
      steps.length = K + 2 * p ∧ listFee n c u steps = fee n c u d K + p := by
  suffices ∀ len : Nat, ∀ steps : List Bool, steps.length = len →
      ∃ (d : Bool) (K p : Nat),
        steps.length = K + 2 * p ∧ listFee n c u steps = fee n c u d K + p from
    this steps.length steps rfl
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro steps hlen
    rcases list_bool_const_or_adj steps with ⟨d, hd⟩ | ⟨pref, suff, d, hps⟩
    · refine ⟨d, steps.length, 0, by omega, ?_⟩
      conv_lhs => rw [hd]
      rw [listFee_replicate]
      omega
    · have hlen_sub : (pref ++ suff).length < len := by
        rw [← hlen, hps]
        simp
      rcases ih (pref ++ suff).length hlen_sub (pref ++ suff) rfl with ⟨d', K, p, hK, hF⟩
      refine ⟨d', K, p + 1, ?_, ?_⟩
      · rw [hps]
        simp only [List.length_append, List.length_cons, List.length_nil] at hK ⊢
        omega
      · rw [hps, List.append_assoc, listFee_append, listFee_append]
        rw [walkEnd_pair_cancel, listFee_pair_cancel n c hc]
        have hps2 : listFee n c u (pref ++ suff) =
            listFee n c u pref + listFee n c (walkEnd n u pref) suff :=
          listFee_append n c u pref suff
        omega

-- Properties of D

lemma D_zero (n : Nat) (c : Fin (n + 3) → Fin 3) (v : Fin (n + 3)) :
    D n c 0 v = 0 := rfl

lemma D_succ (n : Nat) (c : Fin (n + 3) → Fin 3) (t : Nat) (v : Fin (n + 3)) :
    D n c (t + 1) v =
      min (D n c t (v - 1) + stepFee n c (v - 1) v)
          (D n c t (v + 1) + stepFee n c (v + 1) v) := rfl

lemma D_mono (n : Nat) (c : Fin (n + 3) → Fin 3) (t : Nat) (v : Fin (n + 3)) :
    D n c t v ≤ D n c (t + 1) v := by
  induction t generalizing v with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    simp only [D_succ]
    exact min_le_min (Nat.add_le_add_right (ih _) _) (Nat.add_le_add_right (ih _) _)

lemma D_step_le (n : Nat) (c : Fin (n + 3) → Fin 3) (t : Nat) (u : Fin (n + 3)) (d : Bool) :
    D n c (t + 1) (stepPos n u d) ≤ D n c t u + stepFee n c u (stepPos n u d) := by
  cases d
  · simp only [stepPos, Bool.false_eq_true, ↓reduceIte, D_succ]
    rw [sub_add_cancel]
    exact min_le_right _ _
  · simp only [stepPos, ↓reduceIte, D_succ]
    rw [add_sub_cancel_right]
    exact min_le_left _ _

lemma D_adj_le (n : Nat) (c : Fin (n + 3) → Fin 3) (t : Nat) (u : Fin (n + 3)) (d : Bool) :
    D n c t (stepPos n u d) ≤ D n c t u + stepFee n c u (stepPos n u d) := by
  cases t with
  | zero => simp [D_zero]
  | succ t =>
    exact le_trans (D_step_le n c t u d) (Nat.add_le_add_right (D_mono n c t u) _)

lemma D_succ_le_add_one (n : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (t : Nat) (v : Fin (n + 3)) :
    D n c (t + 1) v ≤ D n c t v + 1 := by
  have h1 : D n c (t + 1) v ≤ D n c t (v + 1) + stepFee n c (v + 1) v := by
    simp only [D_succ]
    exact min_le_right _ _
  have h2 : D n c t (v + 1) ≤ D n c t v + stepFee n c v (v + 1) := by
    simpa [stepPos] using D_adj_le n c t v true
  have h3 : stepFee n c v (v + 1) + stepFee n c (v + 1) v = 1 := by
    simpa [stepPos] using stepFee_rev_sum n c hc v true
  omega

lemma D_no_adj_both_move (n : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (t : Nat) (i : Fin (n + 3)) :
    D n c (t + 1) i = D n c t i ∨ D n c (t + 1) (i + 1) = D n c t (i + 1) := by
  by_contra h
  push Not at h
  have hm1 := D_mono n c t i
  have hm2 := D_mono n c t (i + 1)
  have h1 : D n c (t + 1) (i + 1) ≤ D n c t i + stepFee n c i (i + 1) := by
    simpa [stepPos] using D_step_le n c t i true
  have h2 : D n c (t + 1) i ≤ D n c t (i + 1) + stepFee n c (i + 1) i := by
    simp only [D_succ]
    exact min_le_right _ _
  have h3 : stepFee n c i (i + 1) + stepFee n c (i + 1) i = 1 := by
    simpa [stepPos] using stepFee_rev_sum n c hc i true
  omega

lemma D_le_listFee (n : Nat) (c : Fin (n + 3) → Fin 3) (u : Fin (n + 3)) (steps : List Bool) :
    D n c steps.length (walkEnd n u steps) ≤ listFee n c u steps := by
  induction steps using List.reverseRecOn with
  | nil => simp [D_zero, walkEnd, listFee, walkState]
  | append_singleton s d ih =>
    rw [List.length_append, List.length_singleton, walkEnd_append, listFee_append]
    have h1 : walkEnd n (walkEnd n u s) [d] = stepPos n (walkEnd n u s) d := rfl
    have h2 : listFee n c (walkEnd n u s) [d] =
        stepFee n c (walkEnd n u s) (stepPos n (walkEnd n u s) d) := by
      simp [listFee, walkState]
    rw [h1, h2]
    exact le_trans (D_step_le n c s.length (walkEnd n u s) d) (Nat.add_le_add_right ih _)

lemma exists_walk_eq_D (n : Nat) (c : Fin (n + 3) → Fin 3) (t : Nat) (v : Fin (n + 3)) :
    ∃ (u : Fin (n + 3)) (steps : List Bool),
      steps.length = t ∧ walkEnd n u steps = v ∧ listFee n c u steps = D n c t v := by
  induction t generalizing v with
  | zero =>
    exact ⟨v, [], rfl, rfl, rfl⟩
  | succ t ih =>
    rw [D_succ]
    rcases min_choice (D n c t (v - 1) + stepFee n c (v - 1) v)
        (D n c t (v + 1) + stepFee n c (v + 1) v) with h | h
    · rw [h]
      rcases ih (v - 1) with ⟨u, steps, hlen, hend, hfee⟩
      refine ⟨u, steps ++ [true], by simp [hlen], ?_, ?_⟩
      · rw [walkEnd_append, hend]
        simp [walkEnd, stepPos]
      · rw [listFee_append, hfee, hend]
        simp [listFee, walkState, stepPos]
    · rw [h]
      rcases ih (v + 1) with ⟨u, steps, hlen, hend, hfee⟩
      refine ⟨u, steps ++ [false], by simp [hlen], ?_, ?_⟩
      · rw [walkEnd_append, hend]
        simp [walkEnd, stepPos]
      · rw [listFee_append, hfee, hend]
        simp [listFee, walkState, stepPos]

-- Mod 3 coloring vs bounded height difference

lemma mod3_of_diff_bounds (a b : Fin 3) (hab : a ≠ b) (x y : Int)
    (h1 : y ≤ x + (if b = a + 1 then (0 : Int) else 1))
    (h2 : x ≤ y + (if a = b + 1 then (0 : Int) else 1)) :
    ((a.val : Int) + 2 * x) % 3 ≠ ((b.val : Int) + 2 * y) % 3 := by
  fin_cases a <;> fin_cases b <;> simp_all <;> omega

lemma step_bound_aux (a b : Fin 3) (hab : a ≠ b) (x x' y y' : Int)
    (h1 : ((a.val : Int) + 2 * x') % 3 ≠ ((b.val : Int) + 2 * y') % 3)
    (hinv1 : y ≤ x + (if b = a + 1 then (0 : Int) else 1))
    (hinv2 : x ≤ y + (if a = b + 1 then (0 : Int) else 1))
    (hx : |x' - x| ≤ 1) (hy : |y' - y| ≤ 1)
    (hsep : x' = x ∨ y' = y) :
    (y' ≤ x' + (if b = a + 1 then (0 : Int) else 1) ∧
     x' ≤ y' + (if a = b + 1 then (0 : Int) else 1)) ∧
    y' ≤ x + (if b = a + 1 then (0 : Int) else 1) ∧
    x' ≤ y + (if a = b + 1 then (0 : Int) else 1) := by
  rw [abs_le] at hx hy
  rcases hsep with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp_all <;> omega

lemma z_le_D (n T : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (z : Fin (T + 1) → Fin (n + 3) → Int)
    (h0 : ∀ i, z 0 i = 0)
    (hcol : ∀ t i, ((c i).val + 2 * z t i) % 3 ≠ ((c (i + 1)).val + 2 * z t (i + 1)) % 3)
    (hstep : ∀ (t : Fin T) i, |z t.succ i - z t.castSucc i| ≤ 1)
    (hsep : ∀ (t : Fin T) i, z t.succ i = z t.castSucc i ∨ z t.succ (i + 1) = z t.castSucc (i + 1)) :
    ∀ (t : Fin (T + 1)),
      (∀ i, z t (i + 1) ≤ z t i + (stepFee n c i (i + 1) : Int) ∧
            z t i ≤ z t (i + 1) + (stepFee n c (i + 1) i : Int)) ∧
      (∀ i, z t i ≤ (D n c t.val i : Int)) := by
  intro t
  rcases t with ⟨tv, htv⟩
  induction tv with
  | zero =>
    constructor
    · intro i
      have hz0 : (⟨0, htv⟩ : Fin (T + 1)) = 0 := rfl
      rw [hz0, h0 i, h0 (i + 1)]
      omega
    · intro i
      have hz0 : (⟨0, htv⟩ : Fin (T + 1)) = 0 := rfl
      rw [hz0, h0 i]
      simp [D_zero]
  | succ tv ih =>
    have htv_lt : tv < T := Nat.lt_of_succ_lt_succ htv
    have htv_le : tv < T + 1 := Nat.lt_trans htv_lt (Nat.lt_succ_self T)
    rcases ih htv_le with ⟨hinv, hleD⟩
    let tfin : Fin T := ⟨tv, htv_lt⟩
    have htsucc : tfin.succ = ⟨tv + 1, htv⟩ := rfl
    have htcast : tfin.castSucc = ⟨tv, htv_le⟩ := rfl
    have htr : ∀ i,
        (z tfin.succ (i + 1) ≤ z tfin.succ i + (stepFee n c i (i + 1) : Int) ∧
         z tfin.succ i ≤ z tfin.succ (i + 1) + (stepFee n c (i + 1) i : Int)) ∧
        z tfin.succ (i + 1) ≤ z tfin.castSucc i + (stepFee n c i (i + 1) : Int) ∧
        z tfin.succ i ≤ z tfin.castSucc (i + 1) + (stepFee n c (i + 1) i : Int) := by
      intro i
      have haux := step_bound_aux (c i) (c (i + 1)) (hc i)
        (z tfin.castSucc i) (z tfin.succ i) (z tfin.castSucc (i + 1)) (z tfin.succ (i + 1))
        (hcol tfin.succ i)
        (by simpa [stepFee, htcast] using (hinv i).1)
        (by simpa [stepFee, htcast] using (hinv i).2)
        (hstep tfin i) (hstep tfin (i + 1)) (hsep tfin i)
      simpa [stepFee] using haux
    constructor
    · intro i
      rw [← htsucc]
      exact (htr i).1
    · intro i
      rw [← htsucc]
      change z tfin.succ i ≤ (D n c (tv + 1) i : Int)
      rw [D_succ]
      have hleft : z tfin.succ i ≤ (D n c tv (i - 1) + stepFee n c (i - 1) i : Nat) := by
        have h := (htr (i - 1)).2.1
        rw [sub_add_cancel] at h
        have hd : z tfin.castSucc (i - 1) ≤ (D n c tv (i - 1) : Int) := hleD (i - 1)
        omega
      have hright : z tfin.succ i ≤ (D n c tv (i + 1) + stepFee n c (i + 1) i : Nat) := by
        have h := (htr i).2.2
        have hd : z tfin.castSucc (i + 1) ≤ (D n c tv (i + 1) : Int) := hleD (i + 1)
        omega
      have hmin := le_min hleft hright
      exact_mod_cast hmin

-- Constructive direction from (∀ v, b < D T v)

lemma exists_z_of_D_gt (n b T : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (hD : ∀ v : Fin (n + 3), b < D n c T v) :
    ∃ z : Fin (T + 1) → Fin (n + 3) → Int,
      (∀ i, z 0 i = 0) ∧
      (∀ t i, ((c i).val + 2 * z t i) % 3 ≠ ((c (i + 1)).val + 2 * z t (i + 1)) % 3) ∧
      (∀ (t : Fin T) i, |z t.succ i - z t.castSucc i| ≤ 1) ∧
      (∀ (t : Fin T) i, z t.succ i = z t.castSucc i ∨ z t.succ (i + 1) = z t.castSucc (i + 1)) ∧
      (∀ i, z (Fin.last T) i = (b : Int) + 1) := by
  refine ⟨fun t i => ((min (D n c t.val i) (b + 1) : Nat) : Int), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [D_zero]
  · intro t i
    have h1 : D n c t.val (i + 1) ≤ D n c t.val i + stepFee n c i (i + 1) := by
      simpa [stepPos] using D_adj_le n c t.val i true
    have h2 : D n c t.val i ≤ D n c t.val (i + 1) + stepFee n c (i + 1) i := by
      have h := D_adj_le n c t.val (i + 1) false
      simpa [stepPos] using h
    apply mod3_of_diff_bounds (c i) (c (i + 1)) (hc i)
    · have : min (D n c t.val (i + 1)) (b + 1) ≤ min (D n c t.val i) (b + 1) + stepFee n c i (i + 1) := by
        omega
      simpa [stepFee] using (by exact_mod_cast this : ((min (D n c t.val (i + 1)) (b + 1) : Nat) : Int) ≤
        ((min (D n c t.val i) (b + 1) : Nat) : Int) + (stepFee n c i (i + 1) : Int))
    · have : min (D n c t.val i) (b + 1) ≤ min (D n c t.val (i + 1)) (b + 1) + stepFee n c (i + 1) i := by
        omega
      simpa [stepFee] using (by exact_mod_cast this : ((min (D n c t.val i) (b + 1) : Nat) : Int) ≤
        ((min (D n c t.val (i + 1)) (b + 1) : Nat) : Int) + (stepFee n c (i + 1) i : Int))
  · intro t i
    have hm := D_mono n c t.val i
    have hu := D_succ_le_add_one n c hc t.val i
    rw [abs_le]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · intro t i
    rcases D_no_adj_both_move n c hc t.val i with h | h
    · left
      simp only [Fin.val_succ, Fin.val_castSucc, h]
    · right
      simp only [Fin.val_succ, Fin.val_castSucc, h]
  · intro i
    have hi := hD i
    simp only [Fin.val_last]
    have hmin : min (D n c T i) (b + 1) = b + 1 := Nat.min_eq_right (by omega)
    rw [hmin]
    omega

-- Walk bound equivalence

lemma rhs_of_D_gt (n b T : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (hD : ∀ v : Fin (n + 3), b < D n c T v) :
    ∀ (i : Fin (n + 3)) (d : Bool) (s : Nat), s < n + 3 →
      let e := fee n c i d s
      let f := fee n c i d (n + 3)
      e ≤ b → 0 < f ∧
        s + 2 * (b - e) + ((b - e) / f) * ((n + 3) - 2 * f) < T := by
  intro i d s hs e f he
  have hf_pos : 0 < f := by
    by_contra hf0
    have hf_eq : fee n c i d (n + 3) = 0 := by omega
    let steps := List.replicate T d
    have hfee : listFee n c i steps = 0 := by
      rw [listFee_replicate]
      have hsub : T ≤ T * (n + 3) := Nat.le_mul_of_pos_right T (by omega)
      have hmono : fee n c i d T ≤ fee n c i d (T * (n + 3)) := by
        simp only [fee]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hsub)
      have hzero : fee n c i d (T * (n + 3)) = 0 := by
        have h := fee_mul_m_add n c i d T 0
        simp only [Nat.add_zero] at h
        rw [h, hf_eq]
        simp [fee]
      omega
    have hle := D_le_listFee n c i steps
    rw [List.length_replicate, hfee] at hle
    have hgt := hD (walkEnd n i steps)
    omega
  refine ⟨hf_pos, ?_⟩
  let q := if 2 * f < n + 3 then (b - e) / f else 0
  let r := (b - e) - q * f
  have hqf : q * f ≤ b - e := by
    dsimp [q]
    split_ifs
    · rw [Nat.mul_comm]
      exact Nat.mul_div_le (b - e) f
    · simp
  have hL : s + 2 * (b - e) + ((b - e) / f) * ((n + 3) - 2 * f) =
      q * (n + 3) + s + 2 * r := by
    dsimp [q, r]
    split_ifs with hprof
    · have h1 : ((b - e) / f) * (n + 3) =
          ((b - e) / f) * (2 * f) + ((b - e) / f) * ((n + 3) - 2 * f) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hprof)]
      have hqf' : ((b - e) / f) * f ≤ b - e := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (b - e) f
      have h2 : ((b - e) / f) * (2 * f) = 2 * (((b - e) / f) * f) := by ring
      omega
    · have hsub : (n + 3) - 2 * f = 0 := by omega
      rw [hsub]
      simp
  rw [hL]
  let seg := List.replicate (q * (n + 3) + s) d
  let rev := (List.replicate r [true, false]).flatten
  have hrev_len : rev.length = 2 * r := by
    dsimp [rev]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      simp
      omega
  have hrev_fee : ∀ u : Fin (n + 3), listFee n c u rev = r := by
    dsimp [rev]
    induction r with
    | zero => intro u; simp [listFee, walkState]
    | succ r ih =>
      intro u
      rw [List.replicate_succ, List.flatten_cons, listFee_append]
      have h1 : listFee n c u [true, false] = 1 := listFee_pair_cancel n c hc u true
      have h2 : walkEnd n u [true, false] = u := walkEnd_pair_cancel n u true
      rw [h1, h2, ih u]
      omega
  let full := seg ++ rev
  have hfull_len : full.length = q * (n + 3) + s + 2 * r := by
    simp [full, seg, hrev_len]
  have hfull_fee : listFee n c i full ≤ b := by
    rw [listFee_append, listFee_replicate, fee_mul_m_add, hrev_fee]
    change q * f + e + r ≤ b
    omega
  by_contra hnot
  have hT_le : T ≤ full.length := by omega
  let pref := full.take T
  have hpref_len : pref.length = T := List.length_take_of_le hT_le
  have hpref_fee : listFee n c i pref ≤ b := by
    have hsplit : full = pref ++ full.drop T := (List.take_append_drop T full).symm
    have hsum : listFee n c i full =
        listFee n c i pref + listFee n c (walkEnd n i pref) (full.drop T) := by
      conv_lhs => rw [hsplit]
      exact listFee_append n c i pref (full.drop T)
    omega
  have hle := D_le_listFee n c i pref
  rw [hpref_len] at hle
  have hgt := hD (walkEnd n i pref)
  omega

lemma D_gt_of_rhs (n b T : Nat) (c : Fin (n + 3) → Fin 3) (hc : ∀ i, c i ≠ c (i + 1))
    (hrhs : ∀ (i : Fin (n + 3)) (d : Bool) (s : Nat), s < n + 3 →
      let e := fee n c i d s
      let f := fee n c i d (n + 3)
      e ≤ b → 0 < f ∧
        s + 2 * (b - e) + ((b - e) / f) * ((n + 3) - 2 * f) < T) :
    ∀ v : Fin (n + 3), b < D n c T v := by
  intro v
  by_contra hle
  have hDb : D n c T v ≤ b := by omega
  rcases exists_walk_eq_D n c T v with ⟨u, steps, hlen, _, hfee⟩
  rcases cancel_reversals n c hc u steps with ⟨d, K, p, hK, hF⟩
  have hm : 0 < n + 3 := by omega
  let q := K / (n + 3)
  let s := K % (n + 3)
  have hKm : K = q * (n + 3) + s := by
    dsimp [q, s]
    have h := Nat.div_add_mod K (n + 3)
    linarith
  have hs : s < n + 3 := Nat.mod_lt K hm
  have hfeeK : fee n c u d K = q * fee n c u d (n + 3) + fee n c u d s := by
    rw [hKm]
    exact fee_mul_m_add n c u d q s
  set e := fee n c u d s
  set f := fee n c u d (n + 3)
  have hbudget : e + q * f + p ≤ b := by omega
  have he : e ≤ b := by omega
  rcases hrhs u d s hs he with ⟨hf_pos, hlt⟩
  change 0 < f at hf_pos
  change s + 2 * (b - e) + ((b - e) / f) * ((n + 3) - 2 * f) < T at hlt
  have hqf_le : q * f ≤ b - e := by omega
  have hq_le : q ≤ (b - e) / f := (Nat.le_div_iff_mul_le hf_pos).2 hqf_le
  have hT_eq : T = s + q * (n + 3) + 2 * p := by omega
  by_cases hprof : 2 * f < n + 3
  · have hqm : q * (n + 3) = 2 * (q * f) + q * ((n + 3) - 2 * f) := by
      have h1 : n + 3 = 2 * f + ((n + 3) - 2 * f) := by omega
      calc q * (n + 3) = q * (2 * f + ((n + 3) - 2 * f)) := by rw [← h1]
        _ = 2 * (q * f) + q * ((n + 3) - 2 * f) := by ring
    have hmul : q * ((n + 3) - 2 * f) ≤ ((b - e) / f) * ((n + 3) - 2 * f) :=
      Nat.mul_le_mul_right ((n + 3) - 2 * f) hq_le
    omega
  · have hqm : q * (n + 3) ≤ 2 * (q * f) := by
      have h1 : n + 3 ≤ 2 * f := by omega
      calc q * (n + 3) ≤ q * (2 * f) := Nat.mul_le_mul_left q h1
        _ = 2 * (q * f) := by ring
    omega

theorem main :
    ∀ n b T : Nat,
      let m := n+3
      let V := Fin m
      ∀ c : V → Fin 3, (∀ i, c i ≠ c (i+1)) →
      let pos := fun (i : V) (d : Bool) (a : Nat) =>
        if d then i + (Fin.ofNat m a) else i - (Fin.ofNat m a)
      let fee := fun (i : V) (d : Bool) (s : Nat) => (Finset.range s).sum
        (fun j => if c (pos i d (j+1)) = c (pos i d j) + 1 then (0 : Nat) else 1)
      (∃ z : Fin (T+1) → V → Int, (∀ i, z 0 i = 0) ∧
        (∀ t i, ((c i).val + 2*z t i) % 3 ≠
          ((c (i+1)).val + 2*z t (i+1)) % 3) ∧
        (∀ (t : Fin T) i, |z t.succ i - z t.castSucc i| ≤ 1) ∧
        (∀ (t : Fin T) i,
          z t.succ i = z t.castSucc i ∨ z t.succ (i+1) = z t.castSucc (i+1)) ∧
        (∀ i, z (Fin.last T) i = (b : Int)+1)) ↔
      ∀ (i : V) (d : Bool) (s : Nat), s < m →
        let e := fee i d s
        let f := fee i d m
        e ≤ b → 0 < f ∧
          s + 2*(b-e) + ((b-e)/f)*(m-2*f) < T := by
  intro n b T m V c hc pos' fee'
  constructor
  · rintro ⟨z, h0, hcol, hstep, hsep, hlast⟩
    have hD : ∀ v : Fin (n + 3), b < D n c T v := by
      intro v
      have hle := (z_le_D n T c hc z h0 hcol hstep hsep (Fin.last T)).2 v
      rw [hlast v, Fin.val_last] at hle
      omega
    exact rhs_of_D_gt n b T c hc hD
  · intro hrhs
    have hD := D_gt_of_rhs n b T c hc hrhs
    exact exists_z_of_D_gt n b T c hc hD

end PEqualNP.Outside.L_lib_3026_aux

theorem PEqualNP.Outside.L_lib_3026 :
∀ n b T : Nat,
  let m := n+3
  let V := Fin m
  ∀ c : V → Fin 3, (∀ i, c i ≠ c (i+1)) →
  let pos := fun (i : V) (d : Bool) (a : Nat) =>
    if d then i + (Fin.ofNat m a) else i - (Fin.ofNat m a)
  let fee := fun (i : V) (d : Bool) (s : Nat) => (Finset.range s).sum
    (fun j => if c (pos i d (j+1)) = c (pos i d j) + 1 then (0 : Nat) else 1)
  (∃ z : Fin (T+1) → V → Int, (∀ i, z 0 i = 0) ∧
    (∀ t i, ((c i).val + 2*z t i) % 3 ≠
      ((c (i+1)).val + 2*z t (i+1)) % 3) ∧
    (∀ (t : Fin T) i, |z t.succ i - z t.castSucc i| ≤ 1) ∧
    (∀ (t : Fin T) i,
      z t.succ i = z t.castSucc i ∨ z t.succ (i+1) = z t.castSucc (i+1)) ∧
    (∀ i, z (Fin.last T) i = (b : Int)+1)) ↔
  ∀ (i : V) (d : Bool) (s : Nat), s < m →
    let e := fee i d s
    let f := fee i d m
    e ≤ b → 0 < f ∧
      s + 2*(b-e) + ((b-e)/f)*(m-2*f) < T :=
  PEqualNP.Outside.L_lib_3026_aux.main
