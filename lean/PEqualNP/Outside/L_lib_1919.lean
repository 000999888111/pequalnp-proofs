import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1919_aux

def intMod3 (z : Int) : Fin 3 :=
  ⟨(z % 3).toNat, by omega⟩

lemma intMod3_eq_iff (a b : Int) : intMod3 a = intMod3 b ↔ a % 3 = b % 3 := by
  constructor
  · intro h
    have hv : (intMod3 a).val = (intMod3 b).val := congrArg Fin.val h
    simp [intMod3] at hv
    omega
  · intro h
    apply Fin.ext
    simp [intMod3, h]

lemma intMod3_of_fin (c : Fin 3) : intMod3 (c.val : Int) = c := by
  apply Fin.ext
  simp [intMod3]
  omega

lemma intMod3_ne_of_step {a b : Int} (h : a - b = 1 ∨ b - a = 1) : intMod3 a ≠ intMod3 b := by
  intro heq
  rw [intMod3_eq_iff] at heq
  omega

lemma intMod3_add_left_mod (a b : Int) :
    intMod3 (((intMod3 a).val : Int) + b) = intMod3 (a + b) := by
  rw [intMod3_eq_iff]
  simp [intMod3]
  omega

lemma intMod3_add_right_mod (a b : Int) :
    intMod3 (a + ((intMod3 b).val : Int)) = intMod3 (a + b) := by
  rw [intMod3_eq_iff]
  simp [intMod3]
  omega

def riseN (A : Nat → Fin 3) (j : Nat) : Nat :=
  ((Finset.range j).filter (fun i => ((A i).val + 1) % 3 = (A (i + 1)).val)).card

lemma filter_card_eq_dec {p : Nat → Prop} (d1 d2 : DecidablePred p) (j : Nat) :
    (@Finset.filter _ p d1 (Finset.range j)).card =
      (@Finset.filter _ p d2 (Finset.range j)).card := by
  congr 1
  ext x
  simp

lemma riseN_zero (A : Nat → Fin 3) : riseN A 0 = 0 := by
  simp [riseN]

lemma riseN_succ (A : Nat → Fin 3) (j : Nat) :
    riseN A (j + 1) = riseN A j + if ((A j).val + 1) % 3 = (A (j + 1)).val then 1 else 0 := by
  unfold riseN
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma riseN_step_int (A : Nat → Fin 3) (j : Nat) :
    (riseN A (j + 1) : Int) = (riseN A j : Int) ∨
      (riseN A (j + 1) : Int) = (riseN A j : Int) + 1 := by
  rw [riseN_succ]
  split_ifs <;> omega

lemma riseN_lipschitz (A : Nat → Fin 3) {i j : Nat} (hij : i ≤ j) :
    riseN A i ≤ riseN A j ∧ riseN A j ≤ riseN A i + (j - i) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    omega
  | succ k ih =>
    by_cases hle : i ≤ k
    · obtain ⟨h1, h2⟩ := ih hle
      have hs := riseN_succ A k
      split_ifs at hs <;> omega
    · have hi : i = k + 1 := by omega
      subst hi
      omega

lemma riseN_close_of_le (A B : Nat → Fin 3) (b : Nat) {i j : Nat} (hi : i ≤ b) (hj : j ≤ b) :
    (riseN B i : Int) - (riseN A i : Int) - (riseN B j : Int) + (riseN A j : Int) ≤ (b : Int) := by
  by_cases hij : i ≤ j
  · have hA := riseN_lipschitz A hij
    have hB := riseN_lipschitz B hij
    omega
  · have hji : j ≤ i := by omega
    have hA := riseN_lipschitz A hji
    have hB := riseN_lipschitz B hji
    omega

lemma intMod3_riseN_eq (A : Nat → Fin 3) (b : Nat)
    (hleg : ∀ i < b, A i ≠ A (i + 1)) :
    ∀ t ≤ b, intMod3 (2 * (riseN A t : Int) - (t : Int) + ((A 0).val : Int)) = A t := by
  intro t ht
  induction t with
  | zero =>
    simp [riseN_zero, intMod3_of_fin]
  | succ k ih =>
    have hk : k < b := by omega
    have hih := ih (by omega)
    have hmod : (2 * (riseN A k : Int) - (k : Int) + ((A 0).val : Int)) % 3 =
        ((A k).val : Int) % 3 := by
      have h1 : intMod3 (2 * (riseN A k : Int) - (k : Int) + ((A 0).val : Int)) =
          intMod3 ((A k).val : Int) := by
        rw [hih, intMod3_of_fin]
      exact (intMod3_eq_iff _ _).mp h1
    have hne : (A k).val ≠ (A (k + 1)).val := fun heq => hleg k hk (Fin.ext heq)
    have ha1 : (A k).val < 3 := (A k).isLt
    have ha2 : (A (k + 1)).val < 3 := (A (k + 1)).isLt
    have hs := riseN_succ A k
    have hstep : (2 * (riseN A (k + 1) : Int) - ((k + 1 : Nat) : Int) + ((A 0).val : Int)) % 3 =
        ((A (k + 1)).val : Int) % 3 := by
      split_ifs at hs with hc <;> omega
    have h2 : intMod3 (2 * (riseN A (k + 1) : Int) - ((k + 1 : Nat) : Int) + ((A 0).val : Int)) =
        intMod3 ((A (k + 1)).val : Int) := (intMod3_eq_iff _ _).mpr hstep
    rw [h2, intMod3_of_fin]

def minPrefix (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => min (minPrefix f n) (f (n + 1))

def maxPrefix (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => max (maxPrefix f n) (f (n + 1))

lemma minPrefix_le (f : Nat → Int) : ∀ {n i : Nat}, i ≤ n → minPrefix f n ≤ f i
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this
    exact le_refl _
  | n + 1, i, hi => by
    by_cases hle : i ≤ n
    · exact le_trans (min_le_left _ _) (minPrefix_le f hle)
    · have : i = n + 1 := by omega
      subst this
      exact min_le_right _ _

lemma exists_eq_minPrefix (f : Nat → Int) : ∀ n : Nat, ∃ i ≤ n, f i = minPrefix f n
  | 0 => ⟨0, le_refl 0, rfl⟩
  | n + 1 => by
    obtain ⟨i, hi, hfi⟩ := exists_eq_minPrefix f n
    by_cases hle : minPrefix f n ≤ f (n + 1)
    · refine ⟨i, by omega, ?_⟩
      simp [minPrefix, min_eq_left hle, hfi]
    · refine ⟨n + 1, le_refl _, ?_⟩
      simp [minPrefix, min_eq_right (le_of_not_ge hle)]

lemma le_maxPrefix (f : Nat → Int) : ∀ {n i : Nat}, i ≤ n → f i ≤ maxPrefix f n
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this
    exact le_refl _
  | n + 1, i, hi => by
    by_cases hle : i ≤ n
    · exact le_trans (le_maxPrefix f hle) (le_max_left _ _)
    · have : i = n + 1 := by omega
      subst this
      exact le_max_right _ _

lemma exists_eq_maxPrefix (f : Nat → Int) : ∀ n : Nat, ∃ i ≤ n, f i = maxPrefix f n
  | 0 => ⟨0, le_refl 0, rfl⟩
  | n + 1 => by
    obtain ⟨i, hi, hfi⟩ := exists_eq_maxPrefix f n
    by_cases hle : f (n + 1) ≤ maxPrefix f n
    · refine ⟨i, by omega, ?_⟩
      simp [maxPrefix, max_eq_left hle, hfi]
    · refine ⟨n + 1, le_refl _, ?_⟩
      simp [maxPrefix, max_eq_right (le_of_not_ge hle)]

def clampThresh (s l k : Nat) : Int :=
  if k < s then (k : Int) * ((l : Int) - 1) else ((s * (l - 1) - 1 : Nat) : Int)

lemma r_decomp {s l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) :
    s * (l - 1) - 1 = (s - 1) * (l - 1) + (l - 2) := by
  have hs1 : s = (s - 1) + 1 := by omega
  have hmul : s * (l - 1) = (s - 1) * (l - 1) + (l - 1) := by
    conv_lhs => rw [hs1]
    rw [Nat.add_mul, Nat.one_mul]
  omega

lemma clampThresh_step_lt {s l k : Nat} (hk : k + 1 < s) :
    clampThresh s l (k + 1) - clampThresh s l k = (l : Int) - 1 := by
  have hk0 : k < s := by omega
  simp only [clampThresh, hk, hk0, ite_true]
  push_cast
  ring

lemma clampThresh_step_last {s l k : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) (hk : k + 1 = s) :
    clampThresh s l (k + 1) - clampThresh s l k = (l : Int) - 2 := by
  have hk0 : k < s := by omega
  have hk1 : ¬ (k + 1 < s) := by omega
  simp only [clampThresh, hk0, hk1, ite_true, ite_false]
  rw [r_decomp hs hl]
  have hks : k = s - 1 := by omega
  subst hks
  have h1 : (((s - 1) * (l - 1) + (l - 2) : Nat) : Int) =
      ((s - 1 : Nat) : Int) * ((l : Int) - 1) + ((l : Int) - 2) := by
    have hge1 : 1 ≤ l := by omega
    have hge2 : 2 ≤ l := hl
    push_cast [hge1, hge2]
    ring
  omega

def clampRise (R_A R_B : Nat → Int) (s b l k t : Nat) : Int :=
  let d := fun u => R_B u - R_A u
  let m := minPrefix d b
  R_A t + min (d t - m) (clampThresh s l k) - min (d 0 - m) (clampThresh s l k)

lemma clampRise_zero_t (R_A R_B : Nat → Int) (s b l k : Nat) (hA0 : R_A 0 = 0) :
    clampRise R_A R_B s b l k 0 = 0 := by
  simp [clampRise, hA0]

lemma clampRise_k_zero (R_A R_B : Nat → Int) {s b l t : Nat} (hs : 2 ≤ s) (ht : t ≤ b) :
    clampRise R_A R_B s b l 0 t = R_A t := by
  have h0s : 0 < s := by omega
  have hT0 : clampThresh s l 0 = 0 := by simp [clampThresh, h0s]
  have hmt : minPrefix (fun u => R_B u - R_A u) b ≤ R_B t - R_A t :=
    minPrefix_le _ ht
  have hm0 : minPrefix (fun u => R_B u - R_A u) b ≤ R_B 0 - R_A 0 :=
    minPrefix_le _ (Nat.zero_le b)
  simp only [clampRise, hT0]
  omega

lemma clampRise_k_s (R_A R_B : Nat → Int) {s b l t : Nat}
    (hA0 : R_A 0 = 0) (hB0 : R_B 0 = 0)
    (hclose : ∀ i ≤ b, ∀ j ≤ b, R_B i - R_A i - R_B j + R_A j ≤ ((s * (l - 1) - 1 : Nat) : Int))
    (ht : t ≤ b) :
    clampRise R_A R_B s b l s t = R_B t := by
  have hTs : clampThresh s l s = ((s * (l - 1) - 1 : Nat) : Int) := by
    simp [clampThresh]
  obtain ⟨j0, hj0, hmj0⟩ := exists_eq_minPrefix (fun u => R_B u - R_A u) b
  have hdt : R_B t - R_A t - minPrefix (fun u => R_B u - R_A u) b ≤ ((s * (l - 1) - 1 : Nat) : Int) := by
    rw [← hmj0]
    have hc := hclose t ht j0 hj0
    omega
  have hd0 : R_B 0 - R_A 0 - minPrefix (fun u => R_B u - R_A u) b ≤ ((s * (l - 1) - 1 : Nat) : Int) := by
    rw [← hmj0]
    have hc := hclose 0 (Nat.zero_le b) j0 hj0
    omega
  simp only [clampRise, hTs]
  omega

lemma clampRise_step (R_A R_B : Nat → Int) {s b l k t : Nat}
    (hstepA : R_A (t + 1) = R_A t ∨ R_A (t + 1) = R_A t + 1)
    (hstepB : R_B (t + 1) = R_B t ∨ R_B (t + 1) = R_B t + 1) :
    clampRise R_A R_B s b l k (t + 1) = clampRise R_A R_B s b l k t ∨
      clampRise R_A R_B s b l k (t + 1) = clampRise R_A R_B s b l k t + 1 := by
  simp only [clampRise]
  omega

lemma clampRise_diff_le (R_A R_B : Nat → Int) {s b l k : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l)
    (hk : k < s) (u v : Nat) :
    (clampRise R_A R_B s b l (k + 1) u - clampRise R_A R_B s b l k u) -
      (clampRise R_A R_B s b l (k + 1) v - clampRise R_A R_B s b l k v) ≤
      clampThresh s l (k + 1) - clampThresh s l k := by
  have hmono : clampThresh s l k ≤ clampThresh s l (k + 1) := by
    by_cases hlt : k + 1 < s
    · have hd := clampThresh_step_lt (l := l) hlt
      omega
    · have heq : k + 1 = s := by omega
      have hd := clampThresh_step_last hs hl heq
      omega
  simp only [clampRise]
  omega

def baseShift (R_L R_R : Nat → Int) (b l : Nat) : Int :=
  -(l : Int) - 2 * minPrefix (fun t => R_R t - R_L t) b

def forbidColor (R_L R_R : Nat → Int) (b l : Nat) (α : Fin 3) : Fin 3 :=
  intMod3 (baseShift R_L R_R b l + 4 + (α.val : Int))

def pickShift (R_L R_R : Nat → Int) (b l : Nat) (α β : Fin 3) : Int :=
  if intMod3 (baseShift R_L R_R b l + (α.val : Int)) = β then baseShift R_L R_R b l
  else if intMod3 (baseShift R_L R_R b l + 2 + (α.val : Int)) = β then baseShift R_L R_R b l + 2
  else baseShift R_L R_R b l + 4

lemma pickShift_parity (R_L R_R : Nat → Int) (b l : Nat) (α β : Fin 3) :
    pickShift R_L R_R b l α β % 2 = (l : Int) % 2 := by
  unfold pickShift baseShift
  split_ifs <;> omega

lemma pickShift_mod3 (R_L R_R : Nat → Int) (b l : Nat) (α β : Fin 3) :
    intMod3 (pickShift R_L R_R b l α β + (α.val : Int)) = β := by
  unfold pickShift
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · apply Fin.ext
    have h1' : (baseShift R_L R_R b l + (α.val : Int)) % 3 ≠ (β.val : Int) % 3 := by
      intro heq
      apply h1
      rw [← intMod3_of_fin β]
      exact (intMod3_eq_iff _ _).mpr heq
    have h2' : (baseShift R_L R_R b l + 2 + (α.val : Int)) % 3 ≠ (β.val : Int) % 3 := by
      intro heq
      apply h2
      rw [← intMod3_of_fin β]
      exact (intMod3_eq_iff _ _).mpr heq
    have hb : β.val < 3 := β.isLt
    simp [intMod3]
    omega

lemma pickShift_bounds_two (R_L R_R : Nat → Int) {b l : Nat} {α β : Fin 3}
    (hdiff : ∀ u ≤ b, ∀ v ≤ b, (R_R u - R_L u) - (R_R v - R_L v) ≤ (l : Int) - 1)
    (hne : β ≠ forbidColor R_L R_R b l α) :
    ∀ t ≤ b, -(l : Int) ≤ 2 * (R_R t - R_L t) + pickShift R_L R_R b l α β ∧
      2 * (R_R t - R_L t) + pickShift R_L R_R b l α β ≤ (l : Int) := by
  obtain ⟨v0, hv0, hmv0⟩ := exists_eq_minPrefix (fun u => R_R u - R_L u) b
  have hle2 : pickShift R_L R_R b l α β ≤ baseShift R_L R_R b l + 2 := by
    unfold pickShift
    split_ifs with h1 h2
    · omega
    · omega
    · exfalso
      apply hne
      have hm := pickShift_mod3 R_L R_R b l α β
      simp only [pickShift, h1, h2, ite_false] at hm
      rw [← hm]
      rfl
  have hge0 : baseShift R_L R_R b l ≤ pickShift R_L R_R b l α β := by
    unfold pickShift
    split_ifs <;> omega
  intro t ht
  have hmt : minPrefix (fun u => R_R u - R_L u) b ≤ R_R t - R_L t := minPrefix_le _ ht
  have hdt : (R_R t - R_L t) - minPrefix (fun u => R_R u - R_L u) b ≤ (l : Int) - 1 := by
    rw [← hmv0]
    exact hdiff t ht v0 hv0
  unfold baseShift at hle2 hge0
  omega

lemma pickShift_bounds_all (R_L R_R : Nat → Int) {b l : Nat} {α β : Fin 3}
    (hdiff : ∀ u ≤ b, ∀ v ≤ b, (R_R u - R_L u) - (R_R v - R_L v) ≤ (l : Int) - 2) :
    ∀ t ≤ b, -(l : Int) ≤ 2 * (R_R t - R_L t) + pickShift R_L R_R b l α β ∧
      2 * (R_R t - R_L t) + pickShift R_L R_R b l α β ≤ (l : Int) := by
  obtain ⟨v0, hv0, hmv0⟩ := exists_eq_minPrefix (fun u => R_R u - R_L u) b
  have hle4 : pickShift R_L R_R b l α β ≤ baseShift R_L R_R b l + 4 := by
    unfold pickShift
    split_ifs <;> omega
  have hge0 : baseShift R_L R_R b l ≤ pickShift R_L R_R b l α β := by
    unfold pickShift
    split_ifs <;> omega
  intro t ht
  have hmt : minPrefix (fun u => R_R u - R_L u) b ≤ R_R t - R_L t := minPrefix_le _ ht
  have hdt : (R_R t - R_L t) - minPrefix (fun u => R_R u - R_L u) b ≤ (l : Int) - 2 := by
    rw [← hmv0]
    exact hdiff t ht v0 hv0
  unfold baseShift at hle4 hge0
  omega

def bridgeH (R_L R_R : Nat → Int) (l : Nat) (α : Fin 3) (d : Int) (x t : Nat) : Int :=
  min (2 * R_L t - (t : Int) + (α.val : Int) + (x : Int))
    (2 * R_R t - (t : Int) + (α.val : Int) + d + ((l : Int) - (x : Int)))

def bridgeC (R_L R_R : Nat → Int) (l : Nat) (α : Fin 3) (d : Int) (x t : Nat) : Fin 3 :=
  intMod3 (bridgeH R_L R_R l α d x t)

lemma bridgeC_left (R_L R_R : Nat → Int) {l : Nat} {α : Fin 3} {d : Int} {t : Nat}
    (hbnd : -(l : Int) ≤ 2 * (R_R t - R_L t) + d) :
    bridgeC R_L R_R l α d 0 t = intMod3 (2 * R_L t - (t : Int) + (α.val : Int)) := by
  unfold bridgeC bridgeH
  congr 1
  omega

lemma bridgeC_right (R_L R_R : Nat → Int) {l : Nat} {α β : Fin 3} {d : Int} {t : Nat}
    (hbnd : 2 * (R_R t - R_L t) + d ≤ (l : Int))
    (hmod : intMod3 (d + (α.val : Int)) = β) :
    bridgeC R_L R_R l α d l t = intMod3 (2 * R_R t - (t : Int) + (β.val : Int)) := by
  unfold bridgeC bridgeH
  have hmin :
      min (2 * R_L t - (t : Int) + (α.val : Int) + (l : Int))
        (2 * R_R t - (t : Int) + (α.val : Int) + d + ((l : Int) - (l : Int))) =
      2 * R_R t - (t : Int) + (d + (α.val : Int)) := by
    omega
  rw [hmin, ← intMod3_add_right_mod, hmod]

lemma bridgeC_adj_x (R_L R_R : Nat → Int) {l : Nat} {α : Fin 3} {d : Int} {x t : Nat}
    (hpar : d % 2 = (l : Int) % 2) :
    bridgeC R_L R_R l α d x t ≠ bridgeC R_L R_R l α d (x + 1) t := by
  apply intMod3_ne_of_step
  unfold bridgeH
  omega

lemma bridgeC_adj_t (R_L R_R : Nat → Int) {l : Nat} {α : Fin 3} {d : Int} {x t : Nat}
    (hpar : d % 2 = (l : Int) % 2)
    (hL : R_L (t + 1) = R_L t ∨ R_L (t + 1) = R_L t + 1)
    (hR : R_R (t + 1) = R_R t ∨ R_R (t + 1) = R_R t + 1) :
    bridgeC R_L R_R l α d x t ≠ bridgeC R_L R_R l α d x (t + 1) := by
  apply intMod3_ne_of_step
  unfold bridgeH
  omega

def avoidTwo (f1 f2 : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ f1 ∧ (0 : Fin 3) ≠ f2 then 0
  else if (1 : Fin 3) ≠ f1 ∧ (1 : Fin 3) ≠ f2 then 1
  else 2

lemma avoidTwo_ne (f1 f2 : Fin 3) : avoidTwo f1 f2 ≠ f1 ∧ avoidTwo f1 f2 ≠ f2 := by
  fin_cases f1 <;> fin_cases f2 <;> decide

def chooseC (B : Nat → Nat → Fin 3) (b l : Nat) (Rhor Rver : Nat → Nat → Nat → Int) :
    Nat → Nat → Fin 3
  | 0, _ => 0
  | _, 0 => 0
  | k + 1, j + 1 =>
    let p := b + l
    let leftAlpha : Fin 3 :=
      if k = 0 then B b ((j + 1) * p)
      else intMod3 (2 * Rver k (j + 1) b - (b : Int) +
        ((chooseC B b l Rhor Rver k (j + 1)).val : Int))
    let botAlpha : Fin 3 :=
      if j = 0 then B ((k + 1) * p) b
      else intMod3 (2 * Rhor j (k + 1) b - (b : Int) +
        ((chooseC B b l Rhor Rver (k + 1) j).val : Int))
    let f1 := forbidColor (Rhor (j + 1) k) (Rhor (j + 1) (k + 1)) b l leftAlpha
    let f2 := forbidColor (Rver (k + 1) j) (Rver (k + 1) (j + 1)) b l botAlpha
    avoidTwo f1 f2

lemma chooseC_ne_left (B : Nat → Nat → Fin 3) (b l : Nat) (Rhor Rver : Nat → Nat → Nat → Int)
    (k j : Nat) :
    chooseC B b l Rhor Rver (k + 1) (j + 1) ≠
      forbidColor (Rhor (j + 1) k) (Rhor (j + 1) (k + 1)) b l
        (if k = 0 then B b ((j + 1) * (b + l))
         else intMod3 (2 * Rver k (j + 1) b - (b : Int) +
           ((chooseC B b l Rhor Rver k (j + 1)).val : Int))) := by
  simp only [chooseC]
  exact (avoidTwo_ne _ _).1

lemma chooseC_ne_bot (B : Nat → Nat → Fin 3) (b l : Nat) (Rhor Rver : Nat → Nat → Nat → Int)
    (k j : Nat) :
    chooseC B b l Rhor Rver (k + 1) (j + 1) ≠
      forbidColor (Rver (k + 1) j) (Rver (k + 1) (j + 1)) b l
        (if j = 0 then B ((k + 1) * (b + l)) b
         else intMod3 (2 * Rhor j (k + 1) b - (b : Int) +
           ((chooseC B b l Rhor Rver (k + 1) j).val : Int))) := by
  simp only [chooseC]
  exact (avoidTwo_ne _ _).2

lemma mul_add_div_mod {p k r : Nat} (hr : r < p) :
    (k * p + r) / p = k ∧ (k * p + r) % p = r := by
  have hp : 0 < p := by omega
  have h1 : (k * p + r) / p = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (k * p + r) % p = r := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact ⟨h1, h2⟩

lemma border_imp_band {s b l x : Nat} (hl : 2 ≤ l)
    (hxD : x ≤ s * (b + l) + b) (hbx : x ≤ b ∨ s * (b + l) ≤ x) :
    x % (b + l) ≤ b := by
  set p := b + l
  rcases hbx with hle | hge
  · have hlt : x < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact hle
  · have hrem : x - s * p ≤ b := by omega
    have hlt : x - s * p < p := by omega
    have heq : x = s * p + (x - s * p) := by omega
    have hmod := (mul_add_div_mod (k := s) hlt).2
    rw [← heq] at hmod
    omega

lemma mul_lt_mul_of_lt {a b p : Nat} (hab : a < b) (hp : 0 < p) : a * p < b * p := by
  exact Nat.mul_lt_mul_of_pos_right hab hp

lemma mul_le_mul_of_le {a b p : Nat} (hab : a ≤ b) : a * p ≤ b * p := by
  exact Nat.mul_le_mul_right p hab

lemma add_lt_mul_succ {k p r : Nat} (hr : r < p) : k * p + r < (k + 1) * p := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

lemma div_lt_of_lt_mul {x s p : Nat} (h : x < s * p) : x / p < s := by
  have hp : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, Nat.mul_zero] at h
    omega
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

lemma pos_div_of_gt {x p : Nat} (h : p ≤ x) (hp : 0 < p) : 0 < x / p := by
  exact Nat.div_pos h hp

lemma part1_core (s b l : Nat) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (B : Nat → Nat → Fin 3)
    (hleg : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      ((x ≤ b ∨ s * (b + l) ≤ x) ∨ (y ≤ b ∨ s * (b + l) ≤ y)) →
      (x < s * (b + l) + b →
        ((x + 1 ≤ b ∨ s * (b + l) ≤ x + 1) ∨ (y ≤ b ∨ s * (b + l) ≤ y)) →
        B x y ≠ B (x + 1) y) ∧
      (y < s * (b + l) + b →
        ((x ≤ b ∨ s * (b + l) ≤ x) ∨ (y + 1 ≤ b ∨ s * (b + l) ≤ y + 1)) →
        B x y ≠ B x (y + 1)))
    (hfit : ∀ j : Nat, 0 < j → j < s →
      (∀ i ≤ b, ∀ m ≤ b,
        (riseN (fun t => B (s * (b + l)) (j * (b + l) + t)) i : Int) -
          (riseN (fun t => B b (j * (b + l) + t)) i : Int) -
          (riseN (fun t => B (s * (b + l)) (j * (b + l) + t)) m : Int) +
          (riseN (fun t => B b (j * (b + l) + t)) m : Int) ≤
          ((s * (l - 1) - 1 : Nat) : Int)) ∧
      (∀ i ≤ b, ∀ m ≤ b,
        (riseN (fun t => B (j * (b + l) + t) (s * (b + l))) i : Int) -
          (riseN (fun t => B (j * (b + l) + t) b) i : Int) -
          (riseN (fun t => B (j * (b + l) + t) (s * (b + l))) m : Int) +
          (riseN (fun t => B (j * (b + l) + t) b) m : Int) ≤
          ((s * (l - 1) - 1 : Nat) : Int))) :
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
        (x < s * (b + l) + b →
          ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
        (y < s * (b + l) + b →
          (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
      (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        ((x ≤ b ∨ s * (b + l) ≤ x) ∨ (y ≤ b ∨ s * (b + l) ≤ y)) → f x y = B x y) := by
  set p := b + l with hp_def
  set D := s * p + b with hD_def
  have hp_pos : 0 < p := by omega
  have hb_lt_p : b < p := by omega
  let Rhor : Nat → Nat → Nat → Int := fun j k t =>
    clampRise (fun u => (riseN (fun w => B b (j * p + w)) u : Int))
      (fun u => (riseN (fun w => B (s * p) (j * p + w)) u : Int)) s b l k t
  let Rver : Nat → Nat → Nat → Int := fun k j t =>
    clampRise (fun u => (riseN (fun w => B (k * p + w) b) u : Int))
      (fun u => (riseN (fun w => B (k * p + w) (s * p)) u : Int)) s b l j t
  let c : Nat → Nat → Fin 3 := chooseC B b l Rhor Rver
  let juncC : Nat → Nat → Nat → Nat → Fin 3 := fun k j u v =>
    intMod3 ((2 * Rver k j u - (u : Int)) + (2 * Rhor j k v - (v : Int)) + ((c k j).val : Int))
  let hAlpha : Nat → Nat → Fin 3 := fun k j =>
    if k = 0 then B b (j * p)
    else intMod3 (2 * Rver k j b - (b : Int) + ((c k j).val : Int))
  let hBeta : Nat → Nat → Fin 3 := fun k j =>
    if k + 1 < s then c (k + 1) j else B (s * p) (j * p)
  let hShift : Nat → Nat → Int := fun k j =>
    pickShift (Rhor j k) (Rhor j (k + 1)) b l (hAlpha k j) (hBeta k j)
  let hBridgeC : Nat → Nat → Nat → Nat → Fin 3 := fun k j dx v =>
    bridgeC (Rhor j k) (Rhor j (k + 1)) l (hAlpha k j) (hShift k j) dx v
  let vAlpha : Nat → Nat → Fin 3 := fun k j =>
    if j = 0 then B (k * p) b
    else intMod3 (2 * Rhor j k b - (b : Int) + ((c k j).val : Int))
  let vBeta : Nat → Nat → Fin 3 := fun k j =>
    if j + 1 < s then c k (j + 1) else B (k * p) (s * p)
  let vShift : Nat → Nat → Int := fun k j =>
    pickShift (Rver k j) (Rver k (j + 1)) b l (vAlpha k j) (vBeta k j)
  let vBridgeC : Nat → Nat → Nat → Nat → Fin 3 := fun k j u dy =>
    bridgeC (Rver k j) (Rver k (j + 1)) l (vAlpha k j) (vShift k j) dy u
  let f : Nat → Nat → Fin 3 := fun x y =>
    if (x ≤ b ∨ s * p ≤ x) ∨ (y ≤ b ∨ s * p ≤ y) then B x y
    else if x % p ≤ b ∧ y % p ≤ b then juncC (x / p) (y / p) (x % p) (y % p)
    else if y % p ≤ b then hBridgeC (x / p) (y / p) (x % p - b) (y % p)
    else vBridgeC (x / p) (y / p) (x % p) (y % p - b)

  have hRhor0 : ∀ j k, Rhor j k 0 = 0 := fun j k =>
    clampRise_zero_t _ _ s b l k (by simp [riseN_zero])
  have hRver0 : ∀ k j, Rver k j 0 = 0 := fun k j =>
    clampRise_zero_t _ _ s b l j (by simp [riseN_zero])
  have hRhor_step : ∀ j k t, Rhor j k (t + 1) = Rhor j k t ∨ Rhor j k (t + 1) = Rhor j k t + 1 :=
    fun j k t => clampRise_step _ _ (riseN_step_int _ t) (riseN_step_int _ t)
  have hRver_step : ∀ k j t, Rver k j (t + 1) = Rver k j t ∨ Rver k j (t + 1) = Rver k j t + 1 :=
    fun k j t => clampRise_step _ _ (riseN_step_int _ t) (riseN_step_int _ t)

  have hB_left_eq : ∀ j, 0 < j → j < s → ∀ v ≤ b,
      intMod3 (2 * Rhor j 0 v - (v : Int) + ((B b (j * p)).val : Int)) = B b (j * p + v) := by
    intro j hj0 hjs v hv
    have hR0 : Rhor j 0 v = (riseN (fun w => B b (j * p + w)) v : Int) :=
      clampRise_k_zero _ _ hs hv
    rw [hR0]
    have hleg1 : ∀ i < b, B b (j * p + i) ≠ B b (j * p + (i + 1)) := by
      intro i hi
      have hsp_le : (j + 1) * p ≤ s * p := mul_le_mul_of_le (by omega)
      have hy_lt : j * p + i < s * p := lt_of_lt_of_le (add_lt_mul_succ (by omega)) hsp_le
      have h1 := hleg b (by omega) (j * p + i) (by omega) (Or.inl (Or.inl (le_refl b)))
      exact h1.2 (by omega) (Or.inl (Or.inl (le_refl b)))
    simpa using intMod3_riseN_eq (fun w => B b (j * p + w)) b hleg1 v hv

  have hB_right_eq : ∀ j, 0 < j → j < s → ∀ v ≤ b,
      intMod3 (2 * Rhor j s v - (v : Int) + ((B (s * p) (j * p)).val : Int)) =
        B (s * p) (j * p + v) := by
    intro j hj0 hjs v hv
    have hRs : Rhor j s v = (riseN (fun w => B (s * p) (j * p + w)) v : Int) :=
      clampRise_k_s _ _ (by simp [riseN_zero]) (by simp [riseN_zero]) (hfit j hj0 hjs).1 hv
    rw [hRs]
    have hleg1 : ∀ i < b, B (s * p) (j * p + i) ≠ B (s * p) (j * p + (i + 1)) := by
      intro i hi
      have hsp_le : (j + 1) * p ≤ s * p := mul_le_mul_of_le (by omega)
      have hy_lt : j * p + i < s * p := lt_of_lt_of_le (add_lt_mul_succ (by omega)) hsp_le
      have h1 := hleg (s * p) (by omega) (j * p + i) (by omega)
        (Or.inl (Or.inr (le_refl (s * p))))
      exact h1.2 (by omega) (Or.inl (Or.inr (le_refl (s * p))))
    simpa using intMod3_riseN_eq (fun w => B (s * p) (j * p + w)) b hleg1 v hv

  have hB_bot_eq : ∀ k, 0 < k → k < s → ∀ u ≤ b,
      intMod3 (2 * Rver k 0 u - (u : Int) + ((B (k * p) b).val : Int)) = B (k * p + u) b := by
    intro k hk0 hks u hu
    have hR0 : Rver k 0 u = (riseN (fun w => B (k * p + w) b) u : Int) :=
      clampRise_k_zero _ _ hs hu
    rw [hR0]
    have hleg1 : ∀ i < b, B (k * p + i) b ≠ B (k * p + (i + 1)) b := by
      intro i hi
      have hsp_le : (k + 1) * p ≤ s * p := mul_le_mul_of_le (by omega)
      have hx_lt : k * p + i < s * p := lt_of_lt_of_le (add_lt_mul_succ (by omega)) hsp_le
      have h1 := hleg (k * p + i) (by omega) b (by omega) (Or.inr (Or.inl (le_refl b)))
      exact h1.1 (by omega) (Or.inr (Or.inl (le_refl b)))
    simpa using intMod3_riseN_eq (fun w => B (k * p + w) b) b hleg1 u hu

  have hB_top_eq : ∀ k, 0 < k → k < s → ∀ u ≤ b,
      intMod3 (2 * Rver k s u - (u : Int) + ((B (k * p) (s * p)).val : Int)) =
        B (k * p + u) (s * p) := by
    intro k hk0 hks u hu
    have hRs : Rver k s u = (riseN (fun w => B (k * p + w) (s * p)) u : Int) :=
      clampRise_k_s _ _ (by simp [riseN_zero]) (by simp [riseN_zero]) (hfit k hk0 hks).2 hu
    rw [hRs]
    have hleg1 : ∀ i < b, B (k * p + i) (s * p) ≠ B (k * p + (i + 1)) (s * p) := by
      intro i hi
      have hsp_le : (k + 1) * p ≤ s * p := mul_le_mul_of_le (by omega)
      have hx_lt : k * p + i < s * p := lt_of_lt_of_le (add_lt_mul_succ (by omega)) hsp_le
      have h1 := hleg (k * p + i) (by omega) (s * p) (by omega)
        (Or.inr (Or.inr (le_refl (s * p))))
      exact h1.1 (by omega) (Or.inr (Or.inr (le_refl (s * p))))
    simpa using intMod3_riseN_eq (fun w => B (k * p + w) (s * p)) b hleg1 u hu

  have hhShift_bnds : ∀ k j, k < s → 0 < j → j < s → ∀ v ≤ b,
      -(l : Int) ≤ 2 * (Rhor j (k + 1) v - Rhor j k v) + hShift k j ∧
        2 * (Rhor j (k + 1) v - Rhor j k v) + hShift k j ≤ (l : Int) := by
    intro k j hks hj0 hjs v hv
    by_cases hlt : k + 1 < s
    · have hdiff : ∀ u ≤ b, ∀ w ≤ b,
          (Rhor j (k + 1) u - Rhor j k u) - (Rhor j (k + 1) w - Rhor j k w) ≤ (l : Int) - 1 := by
        intro u _ w _
        have hd := clampRise_diff_le (R_A := fun z => (riseN (fun t => B b (j * p + t)) z : Int))
          (R_B := fun z => (riseN (fun t => B (s * p) (j * p + t)) z : Int)) (b := b) hs hl hks u w
        rw [clampThresh_step_lt hlt] at hd
        exact hd
      have hne : hBeta k j ≠ forbidColor (Rhor j k) (Rhor j (k + 1)) b l (hAlpha k j) := by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simp only [hBeta, hlt, ite_true]
        exact chooseC_ne_left B b l Rhor Rver k j'
      exact pickShift_bounds_two (Rhor j k) (Rhor j (k + 1)) hdiff hne v hv
    · have heq : k + 1 = s := by omega
      have hdiff : ∀ u ≤ b, ∀ w ≤ b,
          (Rhor j (k + 1) u - Rhor j k u) - (Rhor j (k + 1) w - Rhor j k w) ≤ (l : Int) - 2 := by
        intro u _ w _
        have hd := clampRise_diff_le (R_A := fun z => (riseN (fun t => B b (j * p + t)) z : Int))
          (R_B := fun z => (riseN (fun t => B (s * p) (j * p + t)) z : Int)) (b := b) hs hl hks u w
        rw [clampThresh_step_last hs hl heq] at hd
        exact hd
      exact pickShift_bounds_all (Rhor j k) (Rhor j (k + 1)) hdiff v hv

  have hvShift_bnds : ∀ k j, 0 < k → k < s → j < s → ∀ u ≤ b,
      -(l : Int) ≤ 2 * (Rver k (j + 1) u - Rver k j u) + vShift k j ∧
        2 * (Rver k (j + 1) u - Rver k j u) + vShift k j ≤ (l : Int) := by
    intro k j hk0 hks hjs u hu
    by_cases hlt : j + 1 < s
    · have hdiff : ∀ w1 ≤ b, ∀ w2 ≤ b,
          (Rver k (j + 1) w1 - Rver k j w1) - (Rver k (j + 1) w2 - Rver k j w2) ≤ (l : Int) - 1 := by
        intro w1 _ w2 _
        have hd := clampRise_diff_le (R_A := fun z => (riseN (fun t => B (k * p + t) b) z : Int))
          (R_B := fun z => (riseN (fun t => B (k * p + t) (s * p)) z : Int)) (b := b) hs hl hjs w1 w2
        rw [clampThresh_step_lt hlt] at hd
        exact hd
      have hne : vBeta k j ≠ forbidColor (Rver k j) (Rver k (j + 1)) b l (vAlpha k j) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp only [vBeta, hlt, ite_true]
        exact chooseC_ne_bot B b l Rhor Rver k' j
      exact pickShift_bounds_two (Rver k j) (Rver k (j + 1)) hdiff hne u hu
    · have heq : j + 1 = s := by omega
      have hdiff : ∀ w1 ≤ b, ∀ w2 ≤ b,
          (Rver k (j + 1) w1 - Rver k j w1) - (Rver k (j + 1) w2 - Rver k j w2) ≤ (l : Int) - 2 := by
        intro w1 _ w2 _
        have hd := clampRise_diff_le (R_A := fun z => (riseN (fun t => B (k * p + t) b) z : Int))
          (R_B := fun z => (riseN (fun t => B (k * p + t) (s * p)) z : Int)) (b := b) hs hl hjs w1 w2
        rw [clampThresh_step_last hs hl heq] at hd
        exact hd
      exact pickShift_bounds_all (Rver k j) (Rver k (j + 1)) hdiff u hu

  have hf_junc : ∀ k j u v, 0 < k → k < s → 0 < j → j < s → u ≤ b → v ≤ b →
      f (k * p + u) (j * p + v) = juncC k j u v := by
    intro k j u v hk0 hks hj0 hjs hu hv
    have hx_gt : b < k * p + u := by
      have : p ≤ k * p := by simpa using mul_le_mul_of_le (p := p) (by omega : 1 ≤ k)
      omega
    have hx_lt : k * p + u < s * p :=
      lt_of_lt_of_le (add_lt_mul_succ (by omega)) (mul_le_mul_of_le (by omega))
    have hy_gt : b < j * p + v := by
      have : p ≤ j * p := by simpa using mul_le_mul_of_le (p := p) (by omega : 1 ≤ j)
      omega
    have hy_lt : j * p + v < s * p :=
      lt_of_lt_of_le (add_lt_mul_succ (by omega)) (mul_le_mul_of_le (by omega))
    have hdm_x := mul_add_div_mod (k := k) (p := p) (r := u) (by omega)
    have hdm_y := mul_add_div_mod (k := j) (p := p) (r := v) (by omega)
    have hnf : ¬ ((k * p + u ≤ b ∨ s * p ≤ k * p + u) ∨ (j * p + v ≤ b ∨ s * p ≤ j * p + v)) := by
      omega
    simp only [f, hnf, ite_false, hdm_x.1, hdm_x.2, hdm_y.1, hdm_y.2, hu, hv, and_self, ite_true]

  have hf_hBridge : ∀ k j dx v, k < s → 0 < j → j < s → dx ≤ l → v ≤ b →
      f (k * p + b + dx) (j * p + v) = hBridgeC k j dx v := by
    intro k j dx v hks hj0 hjs hdx hv
    have hy_gt : b < j * p + v := by
      have : p ≤ j * p := by simpa using mul_le_mul_of_le (p := p) (by omega : 1 ≤ j)
      omega
    have hy_lt : j * p + v < s * p :=
      lt_of_lt_of_le (add_lt_mul_succ (by omega)) (mul_le_mul_of_le (by omega))
    have hdm_y := mul_add_div_mod (k := j) (p := p) (r := v) (by omega)
    by_cases hdx0 : dx = 0
    · subst hdx0
      have hbl := bridgeC_left (Rhor j k) (Rhor j (k + 1)) (α := hAlpha k j)
        (hhShift_bnds k j hks hj0 hjs v hv).1
      by_cases hk0 : k = 0
      · subst hk0
        have hfr : (0 * p + b + 0 ≤ b ∨ s * p ≤ 0 * p + b + 0) ∨
            (j * p + v ≤ b ∨ s * p ≤ j * p + v) := Or.inl (Or.inl (by omega))
        simp only [f, hfr, ite_true, hBridgeC]
        rw [hbl]
        simp only [hAlpha, ite_true, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        exact (hB_left_eq j hj0 hjs v hv).symm
      · have hkp : k * p + b + 0 = k * p + b := by omega
        rw [hkp, hf_junc k j b v (by omega) hks hj0 hjs (le_refl b) hv]
        simp only [hBridgeC]
        rw [hbl]
        simp only [hAlpha, hk0, ite_false, juncC]
        rw [intMod3_add_right_mod]
        congr 1
        ring
    · by_cases hdxl : dx = l
      · rw [hdxl]
        have hbr := bridgeC_right (Rhor j k) (Rhor j (k + 1))
          (hhShift_bnds k j hks hj0 hjs v hv).2 (pickShift_mod3 _ _ _ _ _ _)
        have hx_eq : k * p + b + l = (k + 1) * p := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        by_cases hlt : k + 1 < s
        · have hx0 : k * p + b + l = (k + 1) * p + 0 := by omega
          rw [hx0, hf_junc (k + 1) j 0 v (by omega) hlt hj0 hjs (Nat.zero_le b) hv]
          simp only [hBridgeC]
          rw [hbr]
          simp only [hBeta, hlt, ite_true, juncC, hRver0]
          congr 1
          ring
        · have hks_eq : k + 1 = s := by omega
          have hx_s : k * p + b + l = s * p := by rw [hx_eq, hks_eq]
          rw [hx_s]
          have hfr : (s * p ≤ b ∨ s * p ≤ s * p) ∨ (j * p + v ≤ b ∨ s * p ≤ j * p + v) :=
            Or.inl (Or.inr (le_refl _))
          simp only [f, hfr, ite_true, hBridgeC]
          rw [hbr]
          simp only [hBeta, hks_eq, lt_self_iff_false, ite_false]
          exact (hB_right_eq j hj0 hjs v hv).symm
      · have hdx_lt : b + dx < p := by omega
        have hx_eq : k * p + b + dx = k * p + (b + dx) := by omega
        have hx_lt : k * p + (b + dx) < s * p :=
          lt_of_lt_of_le (add_lt_mul_succ hdx_lt) (mul_le_mul_of_le (by omega))
        have hdm_x := mul_add_div_mod (k := k) (p := p) (r := b + dx) hdx_lt
        rw [hx_eq]
        have hnf : ¬ ((k * p + (b + dx) ≤ b ∨ s * p ≤ k * p + (b + dx)) ∨
            (j * p + v ≤ b ∨ s * p ≤ j * p + v)) := by omega
        have hnb' : ¬ (b + dx ≤ b) := by omega
        simp only [f, hnf, hdm_x.1, hdm_x.2, hdm_y.1, hdm_y.2, hnb', false_and, hv, ite_false, ite_true]
        have hsub : b + dx - b = dx := by omega
        rw [hsub]

  have hf_vBridge : ∀ k j u dy, 0 < k → k < s → j < s → u ≤ b → dy ≤ l →
      f (k * p + u) (j * p + b + dy) = vBridgeC k j u dy := by
    intro k j u dy hk0 hks hjs hu hdy
    have hx_gt : b < k * p + u := by
      have : p ≤ k * p := by simpa using mul_le_mul_of_le (p := p) (by omega : 1 ≤ k)
      omega
    have hx_lt : k * p + u < s * p :=
      lt_of_lt_of_le (add_lt_mul_succ (by omega)) (mul_le_mul_of_le (by omega))
    have hdm_x := mul_add_div_mod (k := k) (p := p) (r := u) (by omega)
    by_cases hdy0 : dy = 0
    · subst hdy0
      have hbl := bridgeC_left (Rver k j) (Rver k (j + 1)) (α := vAlpha k j)
        (hvShift_bnds k j hk0 hks hjs u hu).1
      by_cases hj0 : j = 0
      · subst hj0
        have hfr : (k * p + u ≤ b ∨ s * p ≤ k * p + u) ∨
            (0 * p + b + 0 ≤ b ∨ s * p ≤ 0 * p + b + 0) := Or.inr (Or.inl (by omega))
        simp only [f, hfr, ite_true, vBridgeC]
        rw [hbl]
        simp only [vAlpha, ite_true, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        exact (hB_bot_eq k hk0 hks u hu).symm
      · have hjp : j * p + b + 0 = j * p + b := by omega
        rw [hjp, hf_junc k j u b hk0 hks (by omega) hjs hu (le_refl b)]
        simp only [vBridgeC]
        rw [hbl]
        simp only [vAlpha, hj0, ite_false, juncC]
        rw [intMod3_add_right_mod]
        congr 1
        ring
    · by_cases hdyl : dy = l
      · rw [hdyl]
        have hbr := bridgeC_right (Rver k j) (Rver k (j + 1))
          (hvShift_bnds k j hk0 hks hjs u hu).2 (pickShift_mod3 _ _ _ _ _ _)
        have hy_eq : j * p + b + l = (j + 1) * p := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        by_cases hlt : j + 1 < s
        · have hy0 : j * p + b + l = (j + 1) * p + 0 := by omega
          rw [hy0, hf_junc k (j + 1) u 0 hk0 hks (by omega) hlt hu (Nat.zero_le b)]
          simp only [vBridgeC]
          rw [hbr]
          simp only [vBeta, hlt, ite_true, juncC, hRhor0]
          congr 1
          ring
        · have hjs_eq : j + 1 = s := by omega
          have hy_s : j * p + b + l = s * p := by rw [hy_eq, hjs_eq]
          rw [hy_s]
          have hfr : (k * p + u ≤ b ∨ s * p ≤ k * p + u) ∨ (s * p ≤ b ∨ s * p ≤ s * p) :=
            Or.inr (Or.inr (le_refl _))
          simp only [f, hfr, ite_true, vBridgeC]
          rw [hbr]
          simp only [vBeta, hjs_eq, lt_self_iff_false, ite_false]
          exact (hB_top_eq k hk0 hks u hu).symm
      · have hdy_lt : b + dy < p := by omega
        have hy_eq : j * p + b + dy = j * p + (b + dy) := by omega
        have hy_lt : j * p + (b + dy) < s * p :=
          lt_of_lt_of_le (add_lt_mul_succ hdy_lt) (mul_le_mul_of_le (by omega))
        have hdm_y := mul_add_div_mod (k := j) (p := p) (r := b + dy) hdy_lt
        rw [hy_eq]
        have hnf : ¬ ((k * p + u ≤ b ∨ s * p ≤ k * p + u) ∨
            (j * p + (b + dy) ≤ b ∨ s * p ≤ j * p + (b + dy))) := by omega
        have hny' : ¬ (b + dy ≤ b) := by omega
        simp only [f, hnf, hdm_x.1, hdm_x.2, hdm_y.1, hdm_y.2, hny', and_false, ite_false]
        have hsub : b + dy - b = dy := by omega
        rw [hsub]

  refine ⟨f, ?_, ?_⟩
  · intro x hxD y hyD hmxy
    constructor
    · intro hxlt hm1
      by_cases hby : y ≤ b ∨ s * p ≤ y
      · have hf1 : f x y = B x y := by simp only [f, Or.inr hby, ite_true]
        have hf2 : f (x + 1) y = B (x + 1) y := by simp only [f, Or.inr hby, ite_true]
        rw [hf1, hf2]
        exact (hleg x hxD y hyD (Or.inr hby)).1 hxlt (Or.inr hby)
      · have hy_gt : b < y := by omega
        have hy_lt : y < s * p := by omega
        set j := y / p with hj_def
        set v := y % p with hv_def
        have hy_decomp : y = j * p + v := by
          have := Nat.div_add_mod y p
          rw [Nat.mul_comm, ← hj_def, ← hv_def] at this
          exact this.symm
        have hv_lt : v < p := Nat.mod_lt y hp_pos
        have hjs : j < s := div_lt_of_lt_mul hy_lt
        by_cases hvy : v ≤ b
        · have hj0 : 0 < j :=
            Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_add] at hy_decomp; omega)
          by_cases hbx : x < b ∨ s * p ≤ x
          · have hbx1 : x ≤ b ∨ s * p ≤ x := by omega
            have hbx2 : x + 1 ≤ b ∨ s * p ≤ x + 1 := by omega
            have hf1 : f x y = B x y := by simp only [f, Or.inl hbx1, ite_true]
            have hf2 : f (x + 1) y = B (x + 1) y := by simp only [f, Or.inl hbx2, ite_true]
            rw [hf1, hf2]
            exact (hleg x hxD y hyD (Or.inl hbx1)).1 hxlt (Or.inl hbx2)
          · have hx_ge : b ≤ x := by omega
            have hx_lt : x < s * p := by omega
            set k := x / p with hk_def
            set u := x % p with hu_def
            have hx_decomp : x = k * p + u := by
              have := Nat.div_add_mod x p
              rw [Nat.mul_comm, ← hk_def, ← hu_def] at this
              exact this.symm
            have hu_lt : u < p := Nat.mod_lt x hp_pos
            have hks : k < s := div_lt_of_lt_mul hx_lt
            by_cases hub : u < b
            · have hk0 : 0 < k :=
                Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_add] at hx_decomp; omega)
              have hx1_decomp : x + 1 = k * p + (u + 1) := by omega
              rw [hy_decomp, hx_decomp, hf_junc k j u v hk0 hks hj0 hjs (by omega) hvy]
              rw [← hx_decomp, hx1_decomp, hf_junc k j (u + 1) v hk0 hks hj0 hjs (by omega) hvy]
              apply intMod3_ne_of_step
              have hst := hRver_step k j u
              omega
            · set dx := u - b
              have hdx_lt : dx < l := by omega
              have hx_b : x = k * p + b + dx := by omega
              have hx1_b : x + 1 = k * p + b + (dx + 1) := by omega
              rw [hy_decomp, hx_b, hf_hBridge k j dx v hks hj0 hjs (by omega) hvy]
              rw [← hx_b, hx1_b, hf_hBridge k j (dx + 1) v hks hj0 hjs (by omega) hvy]
              exact bridgeC_adj_x (Rhor j k) (Rhor j (k + 1)) (pickShift_parity _ _ _ _ _ _)
        · have hx_b : x % p ≤ b := by omega
          have hx1_b : (x + 1) % p ≤ b := by omega
          set k := x / p with hk_def
          set u := x % p with hu_def
          have hx_decomp : x = k * p + u := by
            have := Nat.div_add_mod x p
            rw [Nat.mul_comm, ← hk_def, ← hu_def] at this
            exact this.symm
          have hu_lt : u < b := by
            by_contra hge
            have hu_eq : u = b := by omega
            have hsum : x + 1 = k * p + (b + 1) := by omega
            have hmod1 : (x + 1) % p = b + 1 := by
              rw [hsum]
              exact (mul_add_div_mod (k := k) (p := p) (by omega : b + 1 < p)).2
            omega
          by_cases hbx : x ≤ b ∨ s * p ≤ x
          · have hbx2 : x + 1 ≤ b ∨ s * p ≤ x + 1 := by
              rcases hbx with hle | hge
              · have : u = x := Nat.mod_eq_of_lt (by omega)
                omega
              · omega
            have hf1 : f x y = B x y := by simp only [f, Or.inl hbx, ite_true]
            have hf2 : f (x + 1) y = B (x + 1) y := by simp only [f, Or.inl hbx2, ite_true]
            rw [hf1, hf2]
            exact (hleg x hxD y hyD (Or.inl hbx)).1 hxlt (Or.inl hbx2)
          · have hk0 : 0 < k :=
              Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_add] at hx_decomp; omega)
            have hks : k < s := div_lt_of_lt_mul (by omega)
            set dy := v - b
            have hdy_le : dy ≤ l := by omega
            have hy_b : y = j * p + b + dy := by omega
            have hx1_decomp : x + 1 = k * p + (u + 1) := by omega
            rw [hy_b, hx_decomp, hf_vBridge k j u dy hk0 hks hjs (by omega) hdy_le]
            rw [← hx_decomp, hx1_decomp, hf_vBridge k j (u + 1) dy hk0 hks hjs (by omega) hdy_le]
            exact bridgeC_adj_t (Rver k j) (Rver k (j + 1)) (pickShift_parity _ _ _ _ _ _)
              (hRver_step k j u) (hRver_step k (j + 1) u)
    · intro hylt hm1
      by_cases hbx : x ≤ b ∨ s * p ≤ x
      · have hf1 : f x y = B x y := by simp only [f, Or.inl hbx, ite_true]
        have hf2 : f x (y + 1) = B x (y + 1) := by simp only [f, Or.inl hbx, ite_true]
        rw [hf1, hf2]
        exact (hleg x hxD y hyD (Or.inl hbx)).2 hylt (Or.inl hbx)
      · have hx_gt : b < x := by omega
        have hx_lt : x < s * p := by omega
        set k := x / p with hk_def
        set u := x % p with hu_def
        have hx_decomp : x = k * p + u := by
          have := Nat.div_add_mod x p
          rw [Nat.mul_comm, ← hk_def, ← hu_def] at this
          exact this.symm
        have hu_lt : u < p := Nat.mod_lt x hp_pos
        have hks : k < s := div_lt_of_lt_mul hx_lt
        by_cases hux : u ≤ b
        · have hk0 : 0 < k :=
            Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_add] at hx_decomp; omega)
          by_cases hby : y < b ∨ s * p ≤ y
          · have hby1 : y ≤ b ∨ s * p ≤ y := by omega
            have hby2 : y + 1 ≤ b ∨ s * p ≤ y + 1 := by omega
            have hf1 : f x y = B x y := by simp only [f, Or.inr hby1, ite_true]
            have hf2 : f x (y + 1) = B x (y + 1) := by simp only [f, Or.inr hby2, ite_true]
            rw [hf1, hf2]
            exact (hleg x hxD y hyD (Or.inr hby1)).2 hylt (Or.inr hby2)
          · have hy_ge : b ≤ y := by omega
            have hy_lt : y < s * p := by omega
            set j := y / p with hj_def
            set v := y % p with hv_def
            have hy_decomp : y = j * p + v := by
              have := Nat.div_add_mod y p
              rw [Nat.mul_comm, ← hj_def, ← hv_def] at this
              exact this.symm
            have hv_lt : v < p := Nat.mod_lt y hp_pos
            have hjs : j < s := div_lt_of_lt_mul hy_lt
            by_cases hvb : v < b
            · have hj0 : 0 < j :=
                Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_add] at hy_decomp; omega)
              have hy1_decomp : y + 1 = j * p + (v + 1) := by omega
              rw [hx_decomp, hy_decomp, hf_junc k j u v hk0 hks hj0 hjs hux (by omega)]
              rw [← hy_decomp, hy1_decomp, hf_junc k j u (v + 1) hk0 hks hj0 hjs hux (by omega)]
              apply intMod3_ne_of_step
              have hst := hRhor_step j k v
              omega
            · set dy := v - b
              have hdy_lt : dy < l := by omega
              have hy_b : y = j * p + b + dy := by omega
              have hy1_b : y + 1 = j * p + b + (dy + 1) := by omega
              rw [hx_decomp, hy_b, hf_vBridge k j u dy hk0 hks hjs hux (by omega)]
              rw [← hy_b, hy1_b, hf_vBridge k j u (dy + 1) hk0 hks hjs hux (by omega)]
              exact bridgeC_adj_x (Rver k j) (Rver k (j + 1)) (pickShift_parity _ _ _ _ _ _)
        · have hy_b : y % p ≤ b := by omega
          have hy1_b : (y + 1) % p ≤ b := by omega
          set j := y / p with hj_def
          set v := y % p with hv_def
          have hy_decomp : y = j * p + v := by
            have := Nat.div_add_mod y p
            rw [Nat.mul_comm, ← hj_def, ← hv_def] at this
            exact this.symm
          have hv_lt : v < b := by
            by_contra hge
            have hv_eq : v = b := by omega
            have hsum : y + 1 = j * p + (b + 1) := by omega
            have hmod1 : (y + 1) % p = b + 1 := by
              rw [hsum]
              exact (mul_add_div_mod (k := j) (p := p) (by omega : b + 1 < p)).2
            omega
          by_cases hby : y ≤ b ∨ s * p ≤ y
          · have hby2 : y + 1 ≤ b ∨ s * p ≤ y + 1 := by
              rcases hby with hle | hge
              · have : v = y := Nat.mod_eq_of_lt (by omega)
                omega
              · omega
            have hf1 : f x y = B x y := by simp only [f, Or.inr hby, ite_true]
            have hf2 : f x (y + 1) = B x (y + 1) := by simp only [f, Or.inr hby2, ite_true]
            rw [hf1, hf2]
            exact (hleg x hxD y hyD (Or.inr hby)).2 hylt (Or.inr hby2)
          · have hj0 : 0 < j :=
              Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_add] at hy_decomp; omega)
            have hjs : j < s := div_lt_of_lt_mul (by omega)
            set dx := u - b
            have hdx_le : dx ≤ l := by omega
            have hx_b : x = k * p + b + dx := by omega
            have hy1_decomp : y + 1 = j * p + (v + 1) := by omega
            rw [hx_b, hy_decomp, hf_hBridge k j dx v hks hj0 hjs hdx_le (by omega)]
            rw [← hy_decomp, hy1_decomp, hf_hBridge k j dx (v + 1) hks hj0 hjs hdx_le (by omega)]
            exact bridgeC_adj_t (Rhor j k) (Rhor j (k + 1)) (pickShift_parity _ _ _ _ _ _)
              (hRhor_step j k v) (hRhor_step j (k + 1) v)
  · intro x _ y _ hfr
    simp only [f, hfr, ite_true]

lemma main_core :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
      let p := b+l
      let D := s*p+b
      let C := Nat → Nat → Fin 3
      let band := fun (x : Nat) => x % p ≤ b
      let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
      let mesh := fun (x y : Nat) => band x ∨ band y
      let frame := fun (x y : Nat) => border x ∨ border y
      let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
        (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
      let agrees := fun (f B : C) => ∀ x ≤ D, ∀ y ≤ D, frame x y → f x y = B x y
      let W := Nat → Fin 3
      let rise := fun (A : W) (j : Nat) => ((Finset.range j).filter (fun i =>
        ((A i).val+1)%3 = (A (i+1)).val)).card
      let close := fun (A B : W) (r : Nat) => ∀ i ≤ b, ∀ j ≤ b,
        (rise B i : Int) - (rise A i : Int) - (rise B j : Int) + (rise A j : Int) ≤ (r : Int)
      let facesFit := fun (B : C) (r : Nat) => ∀ j : Nat, 0 < j → j < s →
        close (fun t => B b (j*p+t)) (fun t => B (s*p) (j*p+t)) r ∧
        close (fun t => B (j*p+t) b) (fun t => B (j*p+t) (s*p)) r
      let r := s*(l-1)-1
      (∀ B : C, legal frame B → facesFit B r → ∃ f : C, legal mesh f ∧ agrees f B) ∧
        (b ≤ r → ∀ A : Nat → Nat → Fin 3 → Bool,
          let allowed := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D,
            (x = 0 ∨ y = 0 ∨ x = D ∨ y = D) → A x y (f x y) = true
          (∃ f : C, legal mesh f ∧ allowed f) ↔ ∃ B : C, legal frame B ∧ allowed B) := by
  intro s b l hs hb hl
  dsimp only
  have hrise_eq : ∀ (A : Nat → Fin 3) (j : Nat),
      (@Finset.filter Nat (fun i => ((A i).val + 1) % 3 = (A (i + 1)).val)
        (fun i => Classical.propDecidable _) (Finset.range j)).card = riseN A j := by
    intro A j
    exact filter_card_eq_dec _ _ j
  refine ⟨?_, ?_⟩
  · intro B hleg hfit
    refine part1_core s b l hs hb hl B hleg ?_
    intro j hj0 hjs
    obtain ⟨hf1, hf2⟩ := hfit j hj0 hjs
    constructor
    · intro i hi m hm
      have h := hf1 i hi m hm
      simpa only [hrise_eq] using h
    · intro i hi m hm
      have h := hf2 i hi m hm
      simpa only [hrise_eq] using h
  · intro hbr A
    constructor
    · rintro ⟨f, hfleg, hfall⟩
      refine ⟨f, ?_, hfall⟩
      intro x hxD y hyD hfr
      have hm : x % (b + l) ≤ b ∨ y % (b + l) ≤ b := by
        rcases hfr with hbx | hby
        · exact Or.inl (border_imp_band hl hxD hbx)
        · exact Or.inr (border_imp_band hl hyD hby)
      obtain ⟨h1, h2⟩ := hfleg x hxD y hyD hm
      constructor
      · intro hxlt hfr1
        apply h1 hxlt
        rcases hfr1 with hbx1 | hby1
        · exact Or.inl (border_imp_band hl (by omega) hbx1)
        · exact Or.inr (border_imp_band hl hyD hby1)
      · intro hylt hfr1
        apply h2 hylt
        rcases hfr1 with hbx1 | hby1
        · exact Or.inl (border_imp_band hl hxD hbx1)
        · exact Or.inr (border_imp_band hl (by omega) hby1)
    · rintro ⟨B, hBleg, hBall⟩
      have hfit : ∀ j : Nat, 0 < j → j < s →
          (∀ i ≤ b, ∀ m ≤ b,
            (riseN (fun t => B (s * (b + l)) (j * (b + l) + t)) i : Int) -
              (riseN (fun t => B b (j * (b + l) + t)) i : Int) -
              (riseN (fun t => B (s * (b + l)) (j * (b + l) + t)) m : Int) +
              (riseN (fun t => B b (j * (b + l) + t)) m : Int) ≤
              ((s * (l - 1) - 1 : Nat) : Int)) ∧
          (∀ i ≤ b, ∀ m ≤ b,
            (riseN (fun t => B (j * (b + l) + t) (s * (b + l))) i : Int) -
              (riseN (fun t => B (j * (b + l) + t) b) i : Int) -
              (riseN (fun t => B (j * (b + l) + t) (s * (b + l))) m : Int) +
              (riseN (fun t => B (j * (b + l) + t) b) m : Int) ≤
              ((s * (l - 1) - 1 : Nat) : Int)) := by
        intro j _ _
        constructor
        · intro i hi m hm
          have h := riseN_close_of_le (fun t => B b (j * (b + l) + t))
            (fun t => B (s * (b + l)) (j * (b + l) + t)) b hi hm
          omega
        · intro i hi m hm
          have h := riseN_close_of_le (fun t => B (j * (b + l) + t) b)
            (fun t => B (j * (b + l) + t) (s * (b + l))) b hi hm
          omega
      obtain ⟨f, hfleg, hfag⟩ := part1_core s b l hs hb hl B hBleg hfit
      refine ⟨f, hfleg, ?_⟩
      intro x hxD y hyD hperim
      have hfr : (x ≤ b ∨ s * (b + l) ≤ x) ∨ (y ≤ b ∨ s * (b + l) ≤ y) := by
        rcases hperim with h0 | h0 | hD | hD
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr (Or.inr (by omega))
      rw [hfag x hxD y hyD hfr]
      exact hBall x hxD y hyD hperim

end PEqualNP.Outside.L_lib_1919_aux

theorem PEqualNP.Outside.L_lib_1919 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
      let p := b+l
      let D := s*p+b
      let C := Nat → Nat → Fin 3
      let band := fun (x : Nat) => x % p ≤ b
      let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
      let mesh := fun (x y : Nat) => band x ∨ band y
      let frame := fun (x y : Nat) => border x ∨ border y
      let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
        (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
      let agrees := fun (f B : C) => ∀ x ≤ D, ∀ y ≤ D, frame x y → f x y = B x y
      let W := Nat → Fin 3
      let rise := fun (A : W) (j : Nat) => ((Finset.range j).filter (fun i =>
        ((A i).val+1)%3 = (A (i+1)).val)).card
      let close := fun (A B : W) (r : Nat) => ∀ i ≤ b, ∀ j ≤ b,
        (rise B i : Int) - (rise A i : Int) - (rise B j : Int) + (rise A j : Int) ≤ (r : Int)
      let facesFit := fun (B : C) (r : Nat) => ∀ j : Nat, 0 < j → j < s →
        close (fun t => B b (j*p+t)) (fun t => B (s*p) (j*p+t)) r ∧
        close (fun t => B (j*p+t) b) (fun t => B (j*p+t) (s*p)) r
      let r := s*(l-1)-1
      (∀ B : C, legal frame B → facesFit B r → ∃ f : C, legal mesh f ∧ agrees f B) ∧
        (b ≤ r → ∀ A : Nat → Nat → Fin 3 → Bool,
          let allowed := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D,
            (x = 0 ∨ y = 0 ∨ x = D ∨ y = D) → A x y (f x y) = true
          (∃ f : C, legal mesh f ∧ allowed f) ↔ ∃ B : C, legal frame B ∧ allowed B) :=
  PEqualNP.Outside.L_lib_1919_aux.main_core
