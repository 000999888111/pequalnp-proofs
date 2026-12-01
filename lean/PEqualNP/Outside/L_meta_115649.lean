import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115649

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem getD_snoc (l : List Nat) (x : Nat) (i : Nat) :
    (l ++ [x]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then x else 0 := by
  by_cases h1 : i < l.length
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append _ _ _ _ h1]
  · simp only [h1, ↓reduceIte]
    have h2 : l.length ≤ i := by omega
    rw [List.getD_append_right _ _ _ _ h2]
    by_cases h3 : i = l.length
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      have h4 : [x].length ≤ i - l.length := by
        simp
        omega
      exact List.getD_eq_default _ _ h4

theorem getD_zeros (l : List Rule) (i : Nat) : ((l.map fun _ => 0).getD i 0) = 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp

theorem testBit_orFold (N : Nat) (f : Nat → Nat) (c : Nat) :
    ((List.range N).foldl (fun acc v => acc ||| (1 <<< f v)) 0).testBit c =
      (List.range N).any (fun v => f v == c) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.any_append]
    simp only [List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : f N = c <;> simp [h]

def g1 : Nat := 18428729623526219256
def g2 : Nat := 9196332846668038080

def pc (g u v : Nat) : Nat := if u == v then 0 else if adj g u v then 2 else 1

def ty (g t : Nat) : Nat :=
  pc g (dig 12 t 1) (dig 12 t 2) + 3 * pc g (dig 12 t 1) (dig 12 t 3) + 9 * pc g (dig 12 t 2) (dig 12 t 3)

def atomE (c a b : Nat) : Bool := if a == b then false else (c / 3 ^ (a + b - 1)) % 3 == 2
def atomQ (c a b : Nat) : Bool := if a == b then true else (c / 3 ^ (a + b - 1)) % 3 == 0

def reach (g t a : Nat) : Nat :=
  (List.range 12).foldl (fun acc v => acc ||| (1 <<< ty g (setDig 12 t a v))) 0

def rep1 (c : Nat) : Nat := [0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 12, 0, 13, 14, 0, 0, 0, 15, 0, 0, 36, 0, 0, 37, 39, 40, 42].getD c 0
def rep2 (c : Nat) : Nat := [0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 12, 0, 13, 14, 0, 0, 0, 16, 0, 0, 48, 0, 0, 49, 52, 53, 56].getD c 0

def chk (lo len : Nat) : Bool := (List.range' lo len).all fun t =>
    decide (∀ a : Nat, a < 3 → ∀ b : Nat, b < 3 → adj g1 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = atomE (ty g1 t) a b) &&
    decide (∀ a : Nat, a < 3 → ∀ b : Nat, b < 3 → adj g2 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = atomE (ty g2 t) a b) &&
    decide (∀ a : Nat, a < 3 → ∀ b : Nat, b < 3 → (dig 12 t (a + 1) == dig 12 t (b + 1)) = atomQ (ty g1 t) a b) &&
    decide (∀ a : Nat, a < 3 → ∀ b : Nat, b < 3 → (dig 12 t (a + 1) == dig 12 t (b + 1)) = atomQ (ty g2 t) a b) &&
    decide (∀ a : Nat, a < 3 → reach g1 t (a + 1) = reach g1 (rep1 (ty g1 t)) (a + 1)) &&
    decide (∀ a : Nat, a < 3 → reach g2 t (a + 1) = reach g1 (rep1 (ty g2 t)) (a + 1)) &&
    decide (rep2 (ty g1 t) < 1728 ∧ ty g2 (rep2 (ty g1 t)) = ty g1 t) &&
    decide (rep1 (ty g2 t) < 1728 ∧ ty g1 (rep1 (ty g2 t)) = ty g2 t) &&
    decide (∀ a : Nat, a < 3 → ∀ v : Nat, v < 12 → setDig 12 t (a + 1) v < 1728)

theorem joinChk {a b c : Nat} (h1 : chk a b = true) (h2 : chk (a + b) c = true) : chk a (b + c) = true := by
  unfold chk at *
  rw [List.all_eq_true] at *
  intro m hm
  rw [List.mem_range'_1] at hm
  by_cases h : m < a + b
  · exact h1 m (List.mem_range'_1.mpr ⟨hm.1, h⟩)
  · exact h2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

noncomputable def k0 : { _u : Unit // chk 0 72 = true } := ⟨(), by decide +kernel⟩

noncomputable def k1 : { _u : Unit // chk 0 144 = true } :=
  ⟨(), joinChk (a := 0) (b := 72) (c := 72) k0.2 (by decide +kernel)⟩

noncomputable def k2 : { _u : Unit // chk 0 216 = true } :=
  ⟨(), joinChk (a := 0) (b := 144) (c := 72) k1.2 (by decide +kernel)⟩

noncomputable def k3 : { _u : Unit // chk 0 288 = true } :=
  ⟨(), joinChk (a := 0) (b := 216) (c := 72) k2.2 (by decide +kernel)⟩

noncomputable def k4 : { _u : Unit // chk 0 360 = true } :=
  ⟨(), joinChk (a := 0) (b := 288) (c := 72) k3.2 (by decide +kernel)⟩

noncomputable def k5 : { _u : Unit // chk 0 432 = true } :=
  ⟨(), joinChk (a := 0) (b := 360) (c := 72) k4.2 (by decide +kernel)⟩

noncomputable def k6 : { _u : Unit // chk 0 504 = true } :=
  ⟨(), joinChk (a := 0) (b := 432) (c := 72) k5.2 (by decide +kernel)⟩

noncomputable def k7 : { _u : Unit // chk 0 576 = true } :=
  ⟨(), joinChk (a := 0) (b := 504) (c := 72) k6.2 (by decide +kernel)⟩

noncomputable def k8 : { _u : Unit // chk 0 648 = true } :=
  ⟨(), joinChk (a := 0) (b := 576) (c := 72) k7.2 (by decide +kernel)⟩

noncomputable def k9 : { _u : Unit // chk 0 720 = true } :=
  ⟨(), joinChk (a := 0) (b := 648) (c := 72) k8.2 (by decide +kernel)⟩

noncomputable def k10 : { _u : Unit // chk 0 792 = true } :=
  ⟨(), joinChk (a := 0) (b := 720) (c := 72) k9.2 (by decide +kernel)⟩

noncomputable def k11 : { _u : Unit // chk 0 864 = true } :=
  ⟨(), joinChk (a := 0) (b := 792) (c := 72) k10.2 (by decide +kernel)⟩

noncomputable def k12 : { _u : Unit // chk 0 936 = true } :=
  ⟨(), joinChk (a := 0) (b := 864) (c := 72) k11.2 (by decide +kernel)⟩

noncomputable def k13 : { _u : Unit // chk 0 1008 = true } :=
  ⟨(), joinChk (a := 0) (b := 936) (c := 72) k12.2 (by decide +kernel)⟩

noncomputable def k14 : { _u : Unit // chk 0 1080 = true } :=
  ⟨(), joinChk (a := 0) (b := 1008) (c := 72) k13.2 (by decide +kernel)⟩

noncomputable def k15 : { _u : Unit // chk 0 1152 = true } :=
  ⟨(), joinChk (a := 0) (b := 1080) (c := 72) k14.2 (by decide +kernel)⟩

noncomputable def k16 : { _u : Unit // chk 0 1224 = true } :=
  ⟨(), joinChk (a := 0) (b := 1152) (c := 72) k15.2 (by decide +kernel)⟩

noncomputable def k17 : { _u : Unit // chk 0 1296 = true } :=
  ⟨(), joinChk (a := 0) (b := 1224) (c := 72) k16.2 (by decide +kernel)⟩

noncomputable def k18 : { _u : Unit // chk 0 1368 = true } :=
  ⟨(), joinChk (a := 0) (b := 1296) (c := 72) k17.2 (by decide +kernel)⟩

noncomputable def k19 : { _u : Unit // chk 0 1440 = true } :=
  ⟨(), joinChk (a := 0) (b := 1368) (c := 72) k18.2 (by decide +kernel)⟩

noncomputable def k20 : { _u : Unit // chk 0 1512 = true } :=
  ⟨(), joinChk (a := 0) (b := 1440) (c := 72) k19.2 (by decide +kernel)⟩

noncomputable def k21 : { _u : Unit // chk 0 1584 = true } :=
  ⟨(), joinChk (a := 0) (b := 1512) (c := 72) k20.2 (by decide +kernel)⟩

noncomputable def k22 : { _u : Unit // chk 0 1656 = true } :=
  ⟨(), joinChk (a := 0) (b := 1584) (c := 72) k21.2 (by decide +kernel)⟩

noncomputable def k23 : { _u : Unit // chk 0 1728 = true } :=
  ⟨(), joinChk (a := 0) (b := 1656) (c := 72) k22.2 (by decide +kernel)⟩

theorem allP : ∀ t < 1728,
    (∀ a < 3, ∀ b < 3, adj g1 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = atomE (ty g1 t) a b) ∧
    (∀ a < 3, ∀ b < 3, adj g2 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = atomE (ty g2 t) a b) ∧
    (∀ a < 3, ∀ b < 3, (dig 12 t (a + 1) == dig 12 t (b + 1)) = atomQ (ty g1 t) a b) ∧
    (∀ a < 3, ∀ b < 3, (dig 12 t (a + 1) == dig 12 t (b + 1)) = atomQ (ty g2 t) a b) ∧
    (∀ a < 3, reach g1 t (a + 1) = reach g1 (rep1 (ty g1 t)) (a + 1)) ∧
    (∀ a < 3, reach g2 t (a + 1) = reach g1 (rep1 (ty g2 t)) (a + 1)) ∧
    (rep2 (ty g1 t) < 1728 ∧ ty g2 (rep2 (ty g1 t)) = ty g1 t) ∧
    (rep1 (ty g2 t) < 1728 ∧ ty g1 (rep1 (ty g2 t)) = ty g2 t) ∧
    (∀ a < 3, ∀ v < 12, setDig 12 t (a + 1) v < 1728) := by
  intro t ht
  have h := k23.2
  unfold chk at h
  rw [List.all_eq_true] at h
  have h2 := h t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem hE1 : ∀ t < 1728, ∀ a < 3, ∀ b < 3,
    adj g1 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = atomE (ty g1 t) a b := fun t ht => (allP t ht).1
theorem hE2 : ∀ t < 1728, ∀ a < 3, ∀ b < 3,
    adj g2 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = atomE (ty g2 t) a b := fun t ht => (allP t ht).2.1
theorem hQ1 : ∀ t < 1728, ∀ a < 3, ∀ b < 3,
    (dig 12 t (a + 1) == dig 12 t (b + 1)) = atomQ (ty g1 t) a b := fun t ht => (allP t ht).2.2.1
theorem hQ2 : ∀ t < 1728, ∀ a < 3, ∀ b < 3,
    (dig 12 t (a + 1) == dig 12 t (b + 1)) = atomQ (ty g2 t) a b := fun t ht => (allP t ht).2.2.2.1
theorem hR1 : ∀ t < 1728, ∀ a < 3, reach g1 t (a + 1) = reach g1 (rep1 (ty g1 t)) (a + 1) :=
  fun t ht => (allP t ht).2.2.2.2.1
theorem hR2 : ∀ t < 1728, ∀ a < 3, reach g2 t (a + 1) = reach g1 (rep1 (ty g2 t)) (a + 1) :=
  fun t ht => (allP t ht).2.2.2.2.2.1
theorem hT1 : ∀ t < 1728, rep2 (ty g1 t) < 1728 ∧ ty g2 (rep2 (ty g1 t)) = ty g1 t :=
  fun t ht => (allP t ht).2.2.2.2.2.2.1
theorem hT2 : ∀ t < 1728, rep1 (ty g2 t) < 1728 ∧ ty g1 (rep1 (ty g2 t)) = ty g2 t :=
  fun t ht => (allP t ht).2.2.2.2.2.2.2.1
theorem hS : ∀ t < 1728, ∀ a < 3, ∀ v < 12, setDig 12 t (a + 1) v < 1728 :=
  fun t ht => (allP t ht).2.2.2.2.2.2.2.2

def rel (t t' : Nat) : Bool := decide (t < 1728) && decide (t' < 1728) && (ty g1 t == ty g2 t')

theorem rel_lt : ∀ t t', rel t t' = true → t < 1728 ∧ t' < 1728 := by
  intro t t' h
  unfold rel at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem rel_ty : ∀ t t', rel t t' = true → ty g1 t = ty g2 t' := by
  intro t t' h
  unfold rel at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem rel_mk (t t' : Nat) (h1 : t < 1728) (h2 : t' < 1728) (h : ty g1 t = ty g2 t') : rel t t' = true := by
  unfold rel
  simp [h1, h2, h]

theorem relE : ∀ t < 1728, ∀ t' < 1728, rel t t' = true → ∀ a < 3, ∀ b < 3,
    adj g1 (dig 12 t (a + 1)) (dig 12 t (b + 1)) = adj g2 (dig 12 t' (a + 1)) (dig 12 t' (b + 1)) := by
  intro t ht t' ht' hr a ha b hb
  rw [hE1 t ht a ha b hb, hE2 t' ht' a ha b hb, rel_ty t t' hr]

theorem relEq : ∀ t < 1728, ∀ t' < 1728, rel t t' = true → ∀ a < 3, ∀ b < 3,
    (dig 12 t (a + 1) == dig 12 t (b + 1)) = (dig 12 t' (a + 1) == dig 12 t' (b + 1)) := by
  intro t ht t' ht' hr a ha b hb
  rw [hQ1 t ht a ha b hb, hQ2 t' ht' a ha b hb, rel_ty t t' hr]

theorem reach_eq : ∀ t < 1728, ∀ t' < 1728, rel t t' = true → ∀ a < 3,
    reach g1 t (a + 1) = reach g2 t' (a + 1) := by
  intro t ht t' ht' hr a ha
  rw [hR1 t ht a ha, hR2 t' ht' a ha, rel_ty t t' hr]

theorem relForth : ∀ t < 1728, ∀ t' < 1728, rel t t' = true → ∀ a < 3, ∀ v < 12,
    ∃ v' < 12, rel (setDig 12 t (a + 1) v) (setDig 12 t' (a + 1) v') = true := by
  intro t ht t' ht' hr a ha v hv
  have h1 : (reach g1 t (a + 1)).testBit (ty g1 (setDig 12 t (a + 1) v)) = true := by
    unfold reach
    rw [testBit_orFold, List.any_eq_true]
    exact ⟨v, List.mem_range.mpr hv, by simp⟩
  rw [reach_eq t ht t' ht' hr a ha] at h1
  unfold reach at h1
  rw [testBit_orFold, List.any_eq_true] at h1
  obtain ⟨v', hv', he⟩ := h1
  rw [beq_iff_eq] at he
  have hv'' := List.mem_range.mp hv'
  exact ⟨v', hv'', rel_mk _ _ (hS t ht a ha v hv) (hS t' ht' a ha v' hv'') he.symm⟩

theorem relBack : ∀ t < 1728, ∀ t' < 1728, rel t t' = true → ∀ a < 3, ∀ v' < 12,
    ∃ v < 12, rel (setDig 12 t (a + 1) v) (setDig 12 t' (a + 1) v') = true := by
  intro t ht t' ht' hr a ha v' hv'
  have h1 : (reach g2 t' (a + 1)).testBit (ty g2 (setDig 12 t' (a + 1) v')) = true := by
    unfold reach
    rw [testBit_orFold, List.any_eq_true]
    exact ⟨v', List.mem_range.mpr hv', by simp⟩
  rw [← reach_eq t ht t' ht' hr a ha] at h1
  unfold reach at h1
  rw [testBit_orFold, List.any_eq_true] at h1
  obtain ⟨v, hv, he⟩ := h1
  rw [beq_iff_eq] at he
  have hv'' := List.mem_range.mp hv
  exact ⟨v, hv'', rel_mk _ _ (hS t ht a ha v hv'') (hS t' ht' a ha v' hv') he⟩

theorem relTot1 : ∀ t < 1728, ∃ t' < 1728, rel t t' = true := by
  intro t ht
  have h := hT1 t ht
  exact ⟨rep2 (ty g1 t), h.1, rel_mk _ _ ht h.1 h.2.symm⟩

theorem relTot2 : ∀ t' < 1728, ∃ t < 1728, rel t t' = true := by
  intro t' ht'
  have h := hT2 t' ht'
  exact ⟨rep1 (ty g2 t'), h.1, rel_mk _ _ h.1 ht' h.2⟩

def Sim (x y : Nat) : Prop :=
  (∀ t t', rel t t' = true → x.testBit t = y.testBit t') ∧
  (∀ t, 1728 ≤ t → x.testBit t = false) ∧ (∀ t, 1728 ≤ t → y.testBit t = false)

def Inv (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim (s1.getD i 0) (s2.getD i 0)

theorem sim_zero : Sim 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

def okRule : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem ok_of_wf (d : Nat) : ∀ (rules : List Rule) (j : Nat), wfAux 3 d false j rules = true →
    ∀ rl ∈ rules, okRule rl = true := by
  intro rules
  induction rules with
  | nil => intro j _ rl hrl; simp at hrl
  | cons r rest ih =>
    intro j h rl hrl
    unfold wfAux at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrl with rfl | hin
    · have h1 := h.1
      cases rl <;> simp_all [okRule]
    · exact ih (j + 1) h.2 rl hin

theorem sim_mask (p q : Nat → Bool) (h : ∀ t t', rel t t' = true → p t = q t') :
    Sim (maskOf 1728 p) (maskOf 1728 q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := rel_lt t t' hr
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, hl.2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 1728 := by omega
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 1728 := by omega
    simp [h1]

theorem sim_step (p1 p2 c1 c2 : List Nat) (hp : Inv p1 p2) (hc : Inv c1 c2) (rl : Rule)
    (hok : okRule rl = true) : Sim (evalRule 12 3 g1 p1 c1 rl) (evalRule 12 3 g2 p2 c2 rl) := by
  cases rl with
  | E a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask
    intro t t' hr
    have hl := rel_lt t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact relE t hl.1 t' hl.2 hr a' (by omega) b' (by omega)
  | eq a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask
    intro t t' hr
    have hl := rel_lt t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact relEq t hl.1 t' hl.2 hr a' (by omega) b' (by omega)
  | lt a b => simp [okRule] at hok
  | and i k =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hk := hc.2 (k - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_and, Nat.testBit_and, hi.1 t t' hr, hk.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_and, hi.2.1 t ht, hk.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_and, hi.2.2 t ht, hk.2.2 t ht]
      rfl
  | or i k =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hk := hc.2 (k - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_or, Nat.testBit_or, hi.1 t t' hr, hk.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_or, hi.2.1 t ht, hk.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_or, hi.2.2 t ht, hk.2.2 t ht]
      rfl
  | not i =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      have hl := rel_lt t t' hr
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        hi.1 t t' hr]
      simp [hl.1, hl.2]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.1 t ht]
      have h1 : ¬ t < 1728 := by omega
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < 1728 := by omega
      simp [h1]
  | ex a i =>
    simp only [okRule, decide_eq_true_eq] at hok
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    apply sim_mask
    intro t t' hr
    have hl := rel_lt t t' hr
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨v', hv', hr'⟩ := relForth t hl.1 t' hl.2 hr a' (by omega) v (List.mem_range.mp hv)
      exact ⟨v', List.mem_range.mpr hv', by rw [← hi.1 _ _ hr']; exact hb⟩
    · rintro ⟨v', hv', hb⟩
      obtain ⟨v, hv, hr'⟩ := relBack t hl.1 t' hl.2 hr a' (by omega) v' (List.mem_range.mp hv')
      exact ⟨v, List.mem_range.mpr hv, by rw [hi.1 _ _ hr']; exact hb⟩
  | prev i =>
    unfold evalRule getRel
    exact hp.2 (i - 1)

theorem inv_snoc (c1 c2 : List Nat) (x y : Nat) (hc : Inv c1 c2) (hxy : Sim x y) :
    Inv (c1 ++ [x]) (c2 ++ [y]) := by
  refine ⟨by simp [hc.1], ?_⟩
  intro i
  rw [getD_snoc, getD_snoc, ← hc.1]
  by_cases h1 : i < c1.length
  · simp only [h1, ↓reduceIte]
    exact hc.2 i
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = c1.length
    · simp only [h2, ↓reduceIte]
      exact hxy
    · simp only [h2, ↓reduceIte]
      exact sim_zero

theorem inv_fold (p1 p2 : List Nat) (hp : Inv p1 p2) : ∀ (rules : List Rule),
    (∀ rl ∈ rules, okRule rl = true) → ∀ c1 c2 : List Nat, Inv c1 c2 →
    Inv (rules.foldl (fun cur rl => cur ++ [evalRule 12 3 g1 p1 cur rl]) c1)
      (rules.foldl (fun cur rl => cur ++ [evalRule 12 3 g2 p2 cur rl]) c2) := by
  intro rules
  induction rules with
  | nil => intro _ c1 c2 hc; exact hc
  | cons r rest ih =>
    intro hok c1 c2 hc
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    exact inv_snoc c1 c2 _ _ hc (sim_step p1 p2 c1 c2 hp hc r (hok r (List.mem_cons_self ..)))

theorem inv_nil : Inv [] [] := ⟨rfl, fun i => by simpa using sim_zero⟩

theorem inv_iter (rules : List Rule) (hok : ∀ rl ∈ rules, okRule rl = true) : ∀ (k : Nat)
    (s1 s2 : List Nat), Inv s1 s2 → Inv (iter 12 3 g1 rules k s1) (iter 12 3 g2 rules k s2) := by
  intro k
  induction k with
  | zero => intro s1 s2 h; exact h
  | succ k ih =>
    intro s1 s2 h
    unfold iter
    apply ih
    unfold PEqualNP.UniformTemplate.round
    exact inv_fold s1 s2 h rules hok [] [] inv_nil

theorem full_iff (x : Nat) (hx : ∀ t, 1728 ≤ t → x.testBit t = false) :
    (x == 2 ^ 12 ^ 3 - 1) = true ↔ ∀ t, t < 1728 → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < 1728
    · rw [h t h1]
      simp [h1]
    · rw [hx t (by omega)]
      simp [h1]

theorem same_answer (rules : List Rule) (hok : ∀ rl ∈ rules, okRule rl = true) :
    answer 12 3 g1 rules = answer 12 3 g2 rules := by
  unfold answer
  have hz : Inv (rules.map fun _ => 0) (rules.map fun _ => 0) :=
    ⟨rfl, fun i => by rw [getD_zeros]; exact sim_zero⟩
  have hI := inv_iter rules hok (rules.length * 12 ^ 3) _ _ hz
  have hs := hI.2 (rules.length - 1)
  simp only [getRel]
  rw [Bool.eq_iff_iff, full_iff _ hs.2.1, full_iff _ hs.2.2]
  constructor
  · intro h t' ht'
    obtain ⟨t, ht, hr⟩ := relTot2 t' ht'
    rw [← hs.1 t t' hr]
    exact h t ht
  · intro h t ht
    obtain ⟨t', ht', hr⟩ := relTot1 t ht
    rw [hs.1 t t' hr]
    exact h t' ht'

theorem col1 : threeCol 12 g1 = false := by
  unfold threeCol
  rw [List.any_eq_false]
  intro c _ hp
  rw [List.all_eq_true] at hp
  have key : ∀ u v : Nat, u < 12 → v < 12 → adj g1 u v = true → dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
    intro u v hu hv ha he
    have h1 := hp u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    rw [ha, he] at h2
    simp at h2
  have b0 : dig 3 c (0 + 1) < 3 := Nat.mod_lt _ (by decide)
  have b3 : dig 3 c (3 + 1) < 3 := Nat.mod_lt _ (by decide)
  have b6 : dig 3 c (6 + 1) < 3 := Nat.mod_lt _ (by decide)
  have b9 : dig 3 c (9 + 1) < 3 := Nat.mod_lt _ (by decide)
  have h03 := key 0 3 (by decide) (by decide) (by decide)
  have h06 := key 0 6 (by decide) (by decide) (by decide)
  have h09 := key 0 9 (by decide) (by decide) (by decide)
  have h36 := key 3 6 (by decide) (by decide) (by decide)
  have h39 := key 3 9 (by decide) (by decide) (by decide)
  have h69 := key 6 9 (by decide) (by decide) (by decide)
  omega

theorem col2 : threeCol 12 g2 = true := by
  unfold threeCol
  rw [List.any_eq_true]
  exact ⟨3320, List.mem_range.mpr (by norm_num), by decide +kernel⟩

theorem main (N : Nat) (hN : 12 ≤ N) (rules : List Rule) (hwf : WellFormed 3 false rules = true) :
    rightTo N 3 rules = false := by
  have hok : ∀ rl ∈ rules, okRule rl = true := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact ok_of_wf rules.length rules 0 hwf.2
  have hsame := same_answer rules hok
  by_contra hne
  have hr : rightTo N 3 rules = true := by simpa using hne
  unfold rightTo at hr
  rw [List.all_eq_true] at hr
  have h4 := hr 11 (List.mem_range.mpr (by omega))
  simp only at h4
  rw [List.all_eq_true] at h4
  have ha := h4 g1 (List.mem_range.mpr (by decide))
  have hb := h4 g2 (List.mem_range.mpr (by decide))
  rw [beq_iff_eq] at ha hb
  rw [col1] at ha
  rw [col2] at hb
  rw [hsame, hb] at ha
  exact Bool.noConfusion ha

end PEqualNP.Outside.L_meta_115649

theorem PEqualNP.Outside.L_meta_115649 : (¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ PEqualNP.UniformTemplate.rightTo 12 3 rules = true) := by
  rintro ⟨rules, hwf, hr⟩
  have h := PEqualNP.Outside.L_meta_115649.main 12 (by omega) rules hwf
  rw [h] at hr
  exact Bool.noConfusion hr
