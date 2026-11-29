import Mathlib
import PEqualNP.Defs



namespace PEqualNP.Outside.L_meta_61191_aux
variable {A : Type*}
def med [LinearOrder A] (a b c : A) : A := max (min a b) (min (max a b) c)

lemma med_anchor_le [LinearOrder A] (a b t : A) :
    med a b t ≤ t ↔ a ≤ t ∨ b ≤ t := by
  simp [med, max_le_iff, min_le_iff]

lemma le_med_anchor [LinearOrder A] (a b t : A) :
    t ≤ med a b t ↔ t ≤ a ∨ t ≤ b := by
  simp only [med, le_max_iff, le_min_iff, le_refl, and_true]
  tauto

lemma med_repeated [LinearOrder A] (a b : A) :
    med a a b = a ∧ med a b a = a ∧ med b a a = a := by
  simp [med]

lemma med_interval [LinearOrder A] (a b c lo hi : A)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    lo ≤ med a b c ∧ med a b c ≤ hi := by
  constructor
  · exact le_trans (le_min ha.1 hb.1) (le_max_left _ _)
  · exact max_le (min_le_left _ _ |>.trans ha.2)
      ((min_le_left _ _).trans (max_le ha.2 hb.2))

lemma fold_med_le [LinearOrder A] (xs : List A) (a t : A) :
    xs.foldl (fun x y => med x y t) a ≤ t ↔ a ≤ t ∨ ∃ b ∈ xs, b ≤ t := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih => simp [List.foldl, ih, med_anchor_le, or_assoc]

lemma le_fold_med [LinearOrder A] (xs : List A) (a t : A) :
    t ≤ xs.foldl (fun x y => med x y t) a ↔ t ≤ a ∨ ∃ b ∈ xs, t ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih => simp [List.foldl, ih, le_med_anchor, or_assoc]

lemma fold_med_eq [LinearOrder A] (xs : List A) (a t : A)
    (lo : a ≤ t ∨ ∃ b ∈ xs, b ≤ t)
    (hi : t ≤ a ∨ ∃ b ∈ xs, t ≤ b) :
    xs.foldl (fun x y => med x y t) a = t :=
  le_antisymm ((fold_med_le xs a t).mpr lo) ((le_fold_med xs a t).mpr hi)

lemma fold_projection {B : Type*} [LinearOrder A]
    (merge : B → B → B) (proj : B → A) (t : A)
    (h : ∀ a b, proj (merge a b) = med (proj a) (proj b) t)
    (xs : List B) (a : B) :
    proj (xs.foldl merge a) = (xs.map proj).foldl (fun x y => med x y t) (proj a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [List.foldl, ih, h]

lemma med_swap [LinearOrder A] (a b c : A) : med a b c = med a c b := by
  simp only [med, min_max_distrib_right]
  ac_rfl

lemma med_swap_first [LinearOrder A] (a b c : A) : med a b c = med b a c := by
  simp only [med, min_comm a b, max_comm a b]

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

def one {n : Nat} (u i : Fin n) : Bool := decide (u = i)
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma one_ne_zero {n : Nat} (u : Fin n) : one u ≠ fun _ => false := by
  intro h
  have := congrFun h u
  simp [one] at this

lemma triple_one_zero {n : Nat} (u v w : Fin n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (fun i => maj (one u i) (one v i) (one w i)) = fun _ => false := by
  funext i
  by_cases hu : u = i
  · subst i
    simp [one, maj, Ne.symm huv, Ne.symm huw]
  · by_cases hv : v = i
    · subst i
      simp [one, maj, hu, Ne.symm hvw]
    · simp [one, maj, hu, hv]

lemma phase_no_three {n p : Nat} {S : Type*}
    (sm : S → S → S → S)
    (A : Fin p → S → (Fin n → Bool) → Prop)
    (B : S → (Fin n → Bool) → Prop)
    (hA : ∀ f a b c x y z, A f a x → A f b y → A f c z →
      A f (sm a b c) (fun i => maj (x i) (y i) (z i)))
    (hB : ∀ a b c x y z, B a x → B b y → B c z →
      B (sm a b c) (fun i => maj (x i) (y i) (z i)))
    (sound : ∀ f t x, A f t x → B t x → ∃ u, one u = x)
    (f : Fin p) (u v w : Fin n)
    (hu : ∃ t, A f t (one u) ∧ B t (one u))
    (hv : ∃ t, A f t (one v) ∧ B t (one v))
    (hw : ∃ t, A f t (one w) ∧ B t (one w)) :
    u = v ∨ u = w ∨ v = w := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, ba⟩ := hu
  obtain ⟨b, hb, bb⟩ := hv
  obtain ⟨c, hc, bc⟩ := hw
  obtain ⟨q, hq⟩ := sound f (sm a b c) _
    (hA f a b c _ _ _ ha hb hc) (hB a b c _ _ _ ba bb bc)
  have hz := triple_one_zero u v w h.1 h.2.1 h.2.2
  exact one_ne_zero q (hq.trans hz)

lemma card_le_two_of_triples {X : Type*} [DecidableEq X] (F : Finset X)
    (h : ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, u = v ∨ u = w ∨ v = w) : F.card ≤ 2 := by
  classical
  by_cases he : F = ∅
  · simp [he]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr he
  by_cases hall : ∀ v ∈ F, v = u
  · have hs : F ⊆ {u} := by
      intro v hv
      simpa only [Finset.mem_singleton] using hall v hv
    have := Finset.card_le_card hs
    simpa using (le_trans this (by simp : ({u} : Finset X).card ≤ 2))
  push Not at hall
  obtain ⟨v, hv, hne⟩ := hall
  have hs : F ⊆ {u,v} := by
    intro w hw
    rcases h u hu v hv w hw with huv | huw | hvw
    · exact (hne huv.symm).elim
    · simp [huw]
    · simp [hvw]
  exact (Finset.card_le_card hs).trans Finset.card_le_two

lemma phase_count_bound {n p : Nat} (F : Fin p → Finset (Fin n))
    (cover : ∀ u, ∃ f, u ∈ F f)
    (two : ∀ f, (F f).card ≤ 2) : n ≤ 2*p := by
  classical
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion F := by
    intro u _
    obtain ⟨f, hf⟩ := cover u
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hf⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum : (∑ f : Fin p, (F f).card) ≤ ∑ _f : Fin p, 2 :=
    Finset.sum_le_sum (fun f _ => two f)
  have h := hcard.trans hsum
  simpa [Nat.mul_comm] using h

lemma hard_phase_bound {n p : Nat} {S : Type*}
    (sm : S → S → S → S)
    (A : Fin p → S → (Fin n → Bool) → Prop)
    (B : S → (Fin n → Bool) → Prop)
    (hA : ∀ f a b c x y z, A f a x → A f b y → A f c z →
      A f (sm a b c) (fun i => maj (x i) (y i) (z i)))
    (hB : ∀ a b c x y z, B a x → B b y → B c z →
      B (sm a b c) (fun i => maj (x i) (y i) (z i)))
    (sem : ∀ x y, (∃ f t, A f t x ∧ B t y) ↔ (∃ u, one u = x) ∧ x = y) :
    n ≤ 2*p := by
  classical
  let F : Fin p → Finset (Fin n) := fun f => Finset.univ.filter
    (fun u => ∃ t, A f t (one u) ∧ B t (one u))
  apply phase_count_bound F
  · intro u
    obtain ⟨f, t, ha, hb⟩ := (sem (one u) (one u)).mpr ⟨⟨u, rfl⟩, rfl⟩
    exact ⟨f, by simp [F]; exact ⟨t, ha, hb⟩⟩
  · intro f
    apply card_le_two_of_triples
    intro u hu v hv w hw
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw
    exact phase_no_three sm A B hA hB
      (fun f t x ha hb => ((sem x x).mp ⟨f,t,ha,hb⟩).1) f u v w hu hv hw

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

lemma anchor_fill {N I : Type*} [Fintype N] [DecidableEq N]
    {A : I → Type*} [∀ j, LinearOrder (A j)]
    (code : N → (j : I) → A j) (u a₀ : N) (ha₀ : a₀ ≠ u)
    (R : ((j : I) → A j) → Bool → Prop)
    (stable : ∀ a b c x y z, R a x → R b y → R c z →
      R (fun j => med (a j) (b j) (c j)) ((x && y) || (x && z) || (y && z)))
    (yes : R (code u) true)
    (no : ∀ a, a ≠ u → R (code a) false)
    (bounds : ∀ j, (∃ a, a ≠ u ∧ code a j ≤ code u j) ∧
                   (∃ b, b ≠ u ∧ code u j ≤ code b j)) :
    R (code u) false := by
  classical
  let S := (j : I) → A j
  let merge : S → S → S := fun a b j => med (a j) (b j) (code u j)
  let xs : List S := (Finset.univ.erase u).toList.map code
  have mem_xs (a : N) (ha : a ≠ u) : code a ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨a, by simp [ha], rfl⟩
  have allR : ∀ s ∈ xs, R s false := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact no a (by simpa using (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1)
  have mergeR : ∀ a b, R a false → R b false → R (merge a b) false := by
    intro a b ha hb
    simpa [merge] using stable a b (code u) false false true ha hb yes
  have foldR : ∀ (ys : List S) (a : S), (∀ b ∈ ys, R b false) →
      R a false → R (ys.foldl merge a) false := by
    intro ys
    induction ys with
    | nil => intro a _ ha; exact ha
    | cons b ys ih =>
      intro a hys ha
      exact ih (merge a b) (fun s hs => hys s (by simp [hs]))
        (mergeR a b ha (hys b (by simp)))
  have eq : xs.foldl merge (code a₀) = code u := by
    funext j
    rw [fold_projection merge (fun a => a j) (code u j) (by intros; rfl)]
    apply fold_med_eq
    · obtain ⟨a, ha, hle⟩ := (bounds j).1
      exact Or.inr ⟨code a j, List.mem_map.mpr ⟨code a, mem_xs a ha, rfl⟩, hle⟩
    · obtain ⟨a, ha, hle⟩ := (bounds j).2
      exact Or.inr ⟨code a j, List.mem_map.mpr ⟨code a, mem_xs a ha, rfl⟩, hle⟩
  rw [← eq]
  exact foldR xs (code a₀) allR (no a₀ ha₀)

lemma private_extremum {N I : Type*} [Fintype N] [DecidableEq N]
    {A : I → Type*} [∀ j, LinearOrder (A j)]
    (code : N → (j : I) → A j) (u a₀ : N) (ha₀ : a₀ ≠ u)
    (R : ((j : I) → A j) → Bool → Prop)
    (stable : ∀ a b c x y z, R a x → R b y → R c z →
      R (fun j => med (a j) (b j) (c j)) ((x && y) || (x && z) || (y && z)))
    (yes : R (code u) true)
    (no : ∀ a, a ≠ u → R (code a) false)
    (unique : ¬ R (code u) false) :
    ∃ j, (∀ a, a ≠ u → code u j < code a j) ∨
         (∀ a, a ≠ u → code a j < code u j) := by
  by_contra h
  push Not at h
  apply unique
  apply anchor_fill code u a₀ ha₀ R stable yes no
  intro j
  have hj := h j
  simpa only [not_lt] using hj

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

def extremal {n d : Nat} (f : Fin n → Fin d) (u : Fin n) : Prop :=
  (∀ a, a ≠ u → f u < f a) ∨ (∀ a, a ≠ u → f a < f u)

instance {n d : Nat} (f : Fin n → Fin d) (u : Fin n) : Decidable (extremal f u) := by
  unfold extremal
  infer_instance

lemma third_name {n : Nat} (hn : 3 ≤ n) (u v : Fin n) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  by_contra h
  push Not at h
  have hab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have hac : a ≠ c := by intro e; have := congrArg Fin.val e; simp [a,c] at this
  have hbc : b ≠ c := by intro e; have := congrArg Fin.val e; simp [b,c] at this
  by_cases au : a = u
  · have bu : b ≠ u := fun e => hab (au.trans e.symm)
    have cu : c ≠ u := fun e => hac (au.trans e.symm)
    exact hbc ((h b bu).trans (h c cu).symm)
  · by_cases bu : b = u
    · have cu : c ≠ u := fun e => hbc (bu.trans e.symm)
      exact hac ((h a au).trans (h c cu).symm)
    · exact hab ((h a au).trans (h b bu).symm)

lemma extrema_triples {n d : Nat} (f : Fin n → Fin d) (u v w : Fin n)
    (hu : extremal f u) (hv : extremal f v) (hw : extremal f w) :
    u = v ∨ u = w ∨ v = w := by
  by_contra h
  push Not at h
  obtain ⟨huv, huw, hvw⟩ := h
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
  all_goals first
    | exact (lt_asymm (hu v (Ne.symm huv)) (hv u huv))
    | exact (lt_asymm (hu w (Ne.symm huw)) (hw u huw))
    | exact (lt_asymm (hv w (Ne.symm hvw)) (hw v hvw))

lemma binary_extrema_unique {n : Nat} (hn : 3 ≤ n) (f : Fin n → Fin 2)
    (u v : Fin n) (hu : extremal f u) (hv : extremal f v) : u = v := by
  by_contra huv
  obtain ⟨w, hwu, hwv⟩ := third_name hn u v
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact lt_asymm (hu v (Ne.symm huv)) (hv u huv)
  · have h1 := hu w hwu
    have h2 := hv w hwv
    have h3 := (f v).isLt
    change (f u).val < (f w).val at h1
    change (f w).val < (f v).val at h2
    omega
  · have h1 := hu w hwu
    have h2 := hv w hwv
    have h3 := (f u).isLt
    change (f w).val < (f u).val at h1
    change (f v).val < (f w).val at h2
    omega
  · exact lt_asymm (hu v (Ne.symm huv)) (hv u huv)

lemma extrema_card {n d : Nat} (hn : 3 ≤ n) (f : Fin n → Fin d) :
    (Finset.univ.filter (extremal f)).card ≤
      (if d ≤ 1 then 0 else if d = 2 then 1 else 2) := by
  classical
  split_ifs with hd hd2
  · have he : Finset.univ.filter (extremal f) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨v,hvu,_⟩ := third_name hn u u
      have euv : f u = f v := Fin.ext (by have := (f u).isLt; have := (f v).isLt; omega)
      rcases (Finset.mem_filter.mp hu).2 with h | h
      · simpa [euv] using h v hvu
      · simpa [euv] using h v hvu
    simp [he]
  · subst d
    let F := Finset.univ.filter (extremal f)
    by_cases he : F = ∅
    · change F.card ≤ 1; simp [he]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hs : F ⊆ {u} := by
      intro v hv
      simp only [Finset.mem_singleton]
      exact binary_extrema_unique hn f v u (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hu).2
    simpa using Finset.card_le_card hs
  · apply card_le_two_of_triples
    intro u hu v hv w hw
    exact extrema_triples f u v w (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

lemma capacity_bound {n c : Nat} (hn : 3 ≤ n) (d : Fin c → Nat)
    (code : Fin n → (j : Fin c) → Fin (d j))
    (cover : ∀ u, ∃ j, extremal (fun a => code a j) u) :
    n ≤ ∑ j : Fin c, (if d j ≤ 1 then 0 else if d j = 2 then 1 else 2) := by
  classical
  let F := fun j => Finset.univ.filter (extremal (fun a => code a j))
  have hc : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion F := by
    intro u _
    obtain ⟨j,hj⟩ := cover u
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,by simp [F,hj]⟩
  have h := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  have hcount : n ≤ ∑ j : Fin c, (F j).card := by simpa using h
  exact hcount.trans (Finset.sum_le_sum (fun j _ => extrema_card hn (fun a => code a j)))

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

def cap (d : Nat) : Nat := if d ≤ 1 then 0 else if d = 2 then 1 else 2

lemma cap_le_two (d : Nat) : cap d ≤ 2 := by
  unfold cap
  split_ifs <;> omega

lemma sigma_eq_of_val {c : Nat} {d : Fin c → Nat}
    (s t : (j : Fin c) × Fin (cap (d j)))
    (h : s.1 = t.1) (hv : s.2.val = t.2.val) : s = t := by
  cases s with
  | mk i a =>
    cases t with
    | mk j b =>
      dsimp at h hv
      subst j
      congr 1
      exact Fin.ext hv

def slotNat {c : Nat} (d : Fin c → Nat)
    (s : (j : Fin c) × Fin (cap (d j))) (j : Fin c) : Nat :=
  if s.1 = j then
    if s.2.val = 0 then (if d j = 2 then 1 else 0) else 2
  else if 2 < d j then 1 else 0

lemma slotNat_lt {c : Nat} (d : Fin c → Nat) (hd : ∀ j, 0 < d j)
    (s : (j : Fin c) × Fin (cap (d j))) (j : Fin c) : slotNat d s j < d j := by
  have hs := s.2.isLt
  by_cases hj : s.1 = j
  · have hs' : s.2.val < cap (d j) := by simpa only [hj] using hs
    by_cases hz : s.2.val = 0
    · by_cases htwo : d j = 2
      · simp [slotNat,hj,hz,htwo]
      · simpa [slotNat,hj,hz,htwo] using hd j
    · have hc : 1 < cap (d j) := by omega
      have hlarge : 2 < d j := by
        by_contra h
        have hcases : d j ≤ 1 ∨ d j = 2 := by omega
        rcases hcases with hsmall | htwo
        · simp [cap,hsmall] at hc
        · simp [cap,htwo] at hc
      simpa [slotNat,hj,hz] using hlarge
  · by_cases hlarge : 2 < d j
    · simp only [slotNat,if_neg hj,if_pos hlarge]
      omega
    · simpa [slotNat,hj,hlarge] using hd j

def slotCode {c : Nat} (d : Fin c → Nat) (hd : ∀ j, 0 < d j)
    (s : (j : Fin c) × Fin (cap (d j))) (j : Fin c) : Fin (d j) :=
  ⟨slotNat d s j,slotNat_lt d hd s j⟩

lemma slot_extremum {c : Nat} (d : Fin c → Nat) (hd : ∀ j, 0 < d j)
    (s : (j : Fin c) × Fin (cap (d j))) :
    (∀ t, t ≠ s → slotCode d hd s s.1 < slotCode d hd t s.1) ∨
    (∀ t, t ≠ s → slotCode d hd t s.1 < slotCode d hd s s.1) := by
  have hs := s.2.isLt
  have hds : 2 ≤ d s.1 := by
    by_contra h
    have hc : cap (d s.1) = 0 := by simp [cap,show d s.1 ≤ 1 by omega]
    omega
  by_cases hbin : d s.1 = 2
  · right
    have hz : s.2.val = 0 := by simp [cap,hbin] at hs; omega
    intro t hne
    have ht := t.2.isLt
    have hv : t.1 = s.1 → t.2.val ≠ s.2.val := by
      intro he hv
      exact hne (sigma_eq_of_val t s he hv)
    change slotNat d t s.1 < slotNat d s s.1
    by_cases he : t.1 = s.1
    · have htv : t.2.val = 0 := by simpa [cap,he,hbin] using ht
      exact (hv he (htv.trans hz.symm)).elim
    · simp [slotNat,he,hbin,hz]
  · by_cases hz : s.2.val = 0
    · left
      intro t hne
      have ht := t.2.isLt
      have hv : t.1 = s.1 → t.2.val ≠ 0 := by
        intro he hv
        exact hne (sigma_eq_of_val t s he (hv.trans hz.symm))
      change slotNat d s s.1 < slotNat d t s.1
      by_cases he : t.1 = s.1
      · simp [slotNat,he,hz,hv he,hbin]
      · simp [slotNat,he,hz,hbin,show 2 < d s.1 by omega]
    · right
      have hs1 : s.2.val = 1 := by
        simp only [cap] at hs
        split_ifs at hs <;> omega
      intro t hne
      have ht := t.2.isLt
      have hv : t.1 = s.1 → t.2.val = 0 := by
        intro he
        have hn : t.2.val ≠ s.2.val := fun hv => hne (sigma_eq_of_val t s he hv)
        have ht2 := ht.trans_le (cap_le_two (d t.1))
        omega
      change slotNat d t s.1 < slotNat d s s.1
      by_cases he : t.1 = s.1
      · simp [slotNat,he,hz,hv he,hbin]
      · simp [slotNat,he,hz,show 2 < d s.1 by omega]

lemma code_exists {n c : Nat} (d : Fin c → Nat) (hd : ∀ j, 0 < d j)
    (budget : n ≤ ∑ j : Fin c, cap (d j)) :
    ∃ code : Fin n → (j : Fin c) → Fin (d j),
      ∀ u, ∃ j, (∀ a, a ≠ u → code u j < code a j) ∨
        (∀ a, a ≠ u → code a j < code u j) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ((j : Fin c) × Fin (cap (d j)))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using budget)
  refine ⟨fun u => slotCode d hd (e u), ?_⟩
  intro u
  refine ⟨(e u).1, ?_⟩
  rcases slot_extremum d hd (e u) with h | h
  · exact Or.inl (fun a ha => h (e a) (fun he => ha (e.injective he)))
  · exact Or.inr (fun a ha => h (e a) (fun he => ha (e.injective he)))

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

def decoder {N I : Type*} {D : I → Type*} [∀ j, LinearOrder (D j)]
    (code : N → (j : I) → D j) {k : Nat} (g : N → Fin k → Bool)
    (t : (j : I) → D j) (y : Fin k → Bool) : Prop :=
  ∀ i j, ∃ a b, g a i = y i ∧ g b i = y i ∧ code a j ≤ t j ∧ t j ≤ code b j

lemma decoder_sample {N I : Type*} {D : I → Type*} [∀ j, LinearOrder (D j)]
    (code : N → (j : I) → D j) {k : Nat} (g : N → Fin k → Bool) (u : N) :
    decoder code g (code u) (g u) := by
  intro i j
  exact ⟨u,u,rfl,rfl,le_rfl,le_rfl⟩

lemma decoder_exact {N I : Type*} {D : I → Type*} [∀ j, LinearOrder (D j)]
    (code : N → (j : I) → D j)
    (sep : ∀ u, ∃ j, (∀ a, a ≠ u → code u j < code a j) ∨
      (∀ a, a ≠ u → code a j < code u j))
    {k : Nat} (g : N → Fin k → Bool) (u : N) (y : Fin k → Bool) :
    decoder code g (code u) y ↔ y = g u := by
  constructor
  · intro h
    funext i
    obtain ⟨j,hj⟩ := sep u
    obtain ⟨a,b,ha,hb,la,lb⟩ := h i j
    rcases hj with hj | hj
    · have hau : a = u := by
        by_contra hne
        exact (not_le_of_gt (hj a hne)) la
      simpa [hau] using ha.symm
    · have hbu : b = u := by
        by_contra hne
        exact (not_le_of_gt (hj b hne)) lb
      simpa [hbu] using hb.symm
  · rintro rfl
    exact decoder_sample code g u

lemma bracket_merge {N D : Type*} [LinearOrder D] (f : N → D) (P : N → Prop)
    (a b c : D)
    (ha : ∃ x y, P x ∧ P y ∧ f x ≤ a ∧ a ≤ f y)
    (hb : ∃ x y, P x ∧ P y ∧ f x ≤ b ∧ b ≤ f y) :
    ∃ x y, P x ∧ P y ∧ f x ≤ med a b c ∧ med a b c ≤ f y := by
  obtain ⟨x,y,hx,hy,lx,ly⟩ := ha
  obtain ⟨z,w,hz,hw,lz,lw⟩ := hb
  have hmed := med_interval a b c (min (f x) (f z)) (max (f y) (f w))
    ⟨(min_le_left _ _).trans lx,ly.trans (le_max_left _ _)⟩
    ⟨(min_le_right _ _).trans lz,lw.trans (le_max_right _ _)⟩
  by_cases hxz : f x ≤ f z <;> by_cases hyw : f y ≤ f w
  · exact ⟨x,w,hx,hw,by simpa [min_eq_left hxz] using hmed.1,
      by simpa [max_eq_right hyw] using hmed.2⟩
  · exact ⟨x,y,hx,hy,by simpa [min_eq_left hxz] using hmed.1,
      by simpa [max_eq_left (le_of_not_ge hyw)] using hmed.2⟩
  · exact ⟨z,w,hz,hw,by simpa [min_eq_right (le_of_not_ge hxz)] using hmed.1,
      by simpa [max_eq_right hyw] using hmed.2⟩
  · exact ⟨z,y,hz,hy,by simpa [min_eq_right (le_of_not_ge hxz)] using hmed.1,
      by simpa [max_eq_left (le_of_not_ge hyw)] using hmed.2⟩

lemma decoder_stable {N I : Type*} {D : I → Type*} [∀ j, LinearOrder (D j)]
    (code : N → (j : I) → D j) {k : Nat} (g : N → Fin k → Bool)
    (a b c : (j : I) → D j) (x y z : Fin k → Bool)
    (ha : decoder code g a x) (hb : decoder code g b y) (hc : decoder code g c z) :
    decoder code g (fun j => med (a j) (b j) (c j)) (fun i => maj (x i) (y i) (z i)) := by
  intro i j
  have ax := ha i j
  have bx := hb i j
  have cz := hc i j
  cases hx : x i <;> cases hy : y i <;> cases hz : z i
  all_goals simp only [hx,hy,hz,maj,Bool.false_and,Bool.true_and,Bool.and_false,
    Bool.and_true,Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true] at ax bx cz ⊢
  all_goals first
    | exact bracket_merge (fun u => code u j) (fun u => g u i = false) _ _ _ ax bx
    | exact bracket_merge (fun u => code u j) (fun u => g u i = true) _ _ _ ax bx
    | simpa only [med_swap] using bracket_merge (fun u => code u j) (fun u => g u i = false) (a j) (c j) (b j) ax cz
    | simpa only [med_swap] using bracket_merge (fun u => code u j) (fun u => g u i = true) (a j) (c j) (b j) ax cz
    | simpa only [med_swap, med_swap_first] using bracket_merge (fun u => code u j) (fun u => g u i = false) (b j) (c j) (a j) bx cz
    | simpa only [med_swap, med_swap_first] using bracket_merge (fun u => code u j) (fun u => g u i = true) (b j) (c j) (a j) bx cz

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

lemma pair_triples {n : Nat} (u v w : Fin n)
    (huv : u.val / 2 = v.val / 2) (huw : u.val / 2 = w.val / 2) :
    u = v ∨ u = w ∨ v = w := by
  by_cases h : u = v
  · exact Or.inl h
  by_cases h' : u = w
  · exact Or.inr (Or.inl h')
  right; right
  apply Fin.ext
  have h1 : u.val ≠ v.val := fun e => h (Fin.ext e)
  have h2 : u.val ≠ w.val := fun e => h' (Fin.ext e)
  omega

def pairPhase {n p : Nat} (h : n ≤ 2*p) (u : Fin n) : Fin p :=
  ⟨u.val/2, by have := u.isLt; omega⟩

def sender {n p k : Nat} {I : Type*} {D : I → Type*}
    (h : n ≤ 2*p) (code : Fin n → (j : I) → D j)
    (g : Fin n → Fin k → Bool) (M : Finset (Fin n))
    (f : Fin p) (t : (j : I) → D j) (x : Fin k → Bool) : Prop :=
  ∃ u ∈ M, pairPhase h u = f ∧ t = code u ∧ x = g u

lemma sender_stable {n p k : Nat} {I : Type*} {D : I → Type*}
    [∀ j, LinearOrder (D j)]
    (h : n ≤ 2*p) (code : Fin n → (j : I) → D j)
    (g : Fin n → Fin k → Bool) (M : Finset (Fin n))
    (f : Fin p) (a b c : (j : I) → D j) (x y z : Fin k → Bool)
    (ha : sender h code g M f a x) (hb : sender h code g M f b y)
    (hc : sender h code g M f c z) :
    sender h code g M f (fun j => med (a j) (b j) (c j))
      (fun i => maj (x i) (y i) (z i)) := by
  obtain ⟨u,hu,huf,rfl,rfl⟩ := ha
  obtain ⟨v,hv,hvf,rfl,rfl⟩ := hb
  obtain ⟨w,hw,hwf,rfl,rfl⟩ := hc
  have huv := congrArg Fin.val (huf.trans hvf.symm)
  have huw := congrArg Fin.val (huf.trans hwf.symm)
  rcases pair_triples u v w huv huw with e | e | e
  · subst v
    refine ⟨u,hu,huf,?_,?_⟩
    · funext j; exact (med_repeated _ _).1
    · funext i; cases g u i <;> cases g w i <;> rfl
  · subst w
    refine ⟨u,hu,huf,?_,?_⟩
    · funext j; exact (med_repeated _ _).2.1
    · funext i; cases g u i <;> cases g v i <;> rfl
  · subst w
    refine ⟨v,hv,hvf,?_,?_⟩
    · funext j; exact (med_repeated _ _).2.2
    · funext i; cases g u i <;> cases g v i <;> rfl

lemma sender_semantics {n p k : Nat} {I : Type*} {D : I → Type*}
    (h : n ≤ 2*p) (code : Fin n → (j : I) → D j)
    (g : Fin n → Fin k → Bool) (M : Finset (Fin n))
    (B : ((j : I) → D j) → (Fin k → Bool) → Prop)
    (exactB : ∀ u y, B (code u) y ↔ y = g u) (x y : Fin k → Bool) :
    (∃ f t, sender h code g M f t x ∧ B t y) ↔
      (∃ u ∈ M, g u = x) ∧ x = y := by
  constructor
  · rintro ⟨f,t,⟨u,hu,hf,rfl,rfl⟩,hb⟩
    exact ⟨⟨u,hu,rfl⟩,((exactB u y).mp hb).symm⟩
  · rintro ⟨⟨u,hu,rfl⟩,rfl⟩
    exact ⟨pairPhase h u,code u,⟨u,hu,rfl,rfl,rfl⟩,(exactB u (g u)).mpr rfl⟩

end PEqualNP.Outside.L_meta_61191_aux


namespace PEqualNP.Outside.L_meta_61191_aux

lemma hard_capacity_bound {n c p : Nat} (hn : 3 ≤ n) (d : Fin c → Nat)
    (A : Fin p → ((j : Fin c) → Fin (d j)) → (Fin n → Bool) → Prop)
    (B : ((j : Fin c) → Fin (d j)) → (Fin n → Bool) → Prop)
    (hB : ∀ a b c x y z, B a x → B b y → B c z →
      B (fun j => med (a j) (b j) (c j)) (fun i => maj (x i) (y i) (z i)))
    (sem : ∀ x y, (∃ f t, A f t x ∧ B t y) ↔ (∃ u, one u = x) ∧ x = y) :
    n ≤ ∑ j : Fin c, (if d j ≤ 1 then 0 else if d j = 2 then 1 else 2) := by
  classical
  have chooseSample : ∀ u, ∃ f t, A f t (one u) ∧ B t (one u) := by
    intro u
    exact (sem (one u) (one u)).mpr ⟨⟨u,rfl⟩,rfl⟩
  choose phase code ha hb using chooseSample
  have unique : ∀ u y, B (code u) y → y = one u := by
    intro u y hy
    exact ((sem (one u) y).mp ⟨phase u,code u,ha u,hy⟩).2.symm
  apply capacity_bound hn d code
  intro u
  obtain ⟨a₀,ha₀,_⟩ := third_name hn u u
  let R := fun t b => ∃ y, B t y ∧ y u = b
  have hR : ∀ a b c x y z, R a x → R b y → R c z →
      R (fun j => med (a j) (b j) (c j)) ((x&&y)||(x&&z)||(y&&z)) := by
    rintro a b c x y z ⟨v,hv,hx⟩ ⟨w,hw,hy⟩ ⟨q,hq,hz⟩
    refine ⟨fun i => maj (v i) (w i) (q i),hB a b c v w q hv hw hq,?_⟩
    simp only [maj,hx,hy,hz]
  have yes : R (code u) true := ⟨one u,hb u,by simp [one]⟩
  have no : ∀ a, a ≠ u → R (code a) false := by
    intro a hau
    exact ⟨one a,hb a,by simp [one,hau]⟩
  have uniq : ¬ R (code u) false := by
    rintro ⟨y,hy,hu⟩
    rw [unique u y hy] at hu
    simpa [one] using hu
  exact private_extremum code u a₀ ha₀ R hR yes no uniq

end PEqualNP.Outside.L_meta_61191_aux


theorem PEqualNP.Outside.L_meta_61191 : (∀ n c p : Nat, 3 ≤ n → let N := Fin n
  let C := Fin c
  ∀ d : C → Nat, (∀ j, 0 < d j) →
    let S := (j : C) → Fin (d j)
    let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
    let stable := fun (k : Nat) (R : S → (Fin k → Bool) → Prop) =>
      ∀ a b e x y z, R a x → R b y → R e z →
        R (sm a b e) (fun i => (x i && y i) || (x i && z i) || (y i && z i))
    let serves := fun (k : Nat) (g : N → Fin k → Bool) (M : Finset N)
      (B : S → (Fin k → Bool) → Prop) =>
      ∃ A : Fin p → S → (Fin k → Bool) → Prop, (∀ f, stable k (A f)) ∧
        ∀ x y, (∃ f t, A f t x ∧ B t y) ↔ (∃ u ∈ M, g u = x) ∧ x = y
    let one := fun (u i : N) => decide (u = i)
    let hard := ∃ B, stable n B ∧ serves n one Finset.univ B
    let universal := ∃ code : N → S, ∀ k (g : N → Fin k → Bool),
      ∃ B, stable k B ∧ (∀ u y, B (code u) y ↔ y = g u) ∧ ∀ M, serves k g M B
    let budget := n ≤ 2*p ∧ n ≤ ∑ j : C, (if d j ≤ 1 then 0 else if d j = 2 then 1 else 2)
    (hard ↔ budget) ∧ (universal ↔ budget)) := by
  classical
  intro n c p hn
  dsimp only
  intro d hd
  let S := (j : Fin c) → Fin (d j)
  let sm : S → S → S → S := fun a b c j => PEqualNP.Outside.L_meta_61191_aux.med (a j) (b j) (c j)
  let stable := fun (k : Nat) (R : S → (Fin k → Bool) → Prop) =>
    ∀ a b c x y z, R a x → R b y → R c z →
      R (sm a b c) (fun i => PEqualNP.Outside.L_meta_61191_aux.maj (x i) (y i) (z i))
  let serves := fun (k : Nat) (g : Fin n → Fin k → Bool) (M : Finset (Fin n))
      (B : S → (Fin k → Bool) → Prop) =>
    ∃ A : Fin p → S → (Fin k → Bool) → Prop, (∀ f, stable k (A f)) ∧
      ∀ x y, (∃ f t, A f t x ∧ B t y) ↔ (∃ u ∈ M, g u = x) ∧ x = y
  let hard := ∃ B, stable n B ∧ serves n PEqualNP.Outside.L_meta_61191_aux.one Finset.univ B
  let universal := ∃ code : Fin n → S, ∀ k (g : Fin n → Fin k → Bool),
    ∃ B, stable k B ∧ (∀ u y, B (code u) y ↔ y = g u) ∧ ∀ M, serves k g M B
  let budget := n ≤ 2*p ∧ n ≤ ∑ j : Fin c, PEqualNP.Outside.L_meta_61191_aux.cap (d j)
  change (hard ↔ budget) ∧ (universal ↔ budget)
  have hardBudget : hard → budget := by
    rintro ⟨B,hB,A,hA,sem⟩
    have sem' : ∀ x y, (∃ f t, A f t x ∧ B t y) ↔
        (∃ u, PEqualNP.Outside.L_meta_61191_aux.one u = x) ∧ x = y := by
      simpa only [Finset.mem_univ, true_and] using sem
    constructor
    · exact PEqualNP.Outside.L_meta_61191_aux.hard_phase_bound sm A B hA hB sem'
    · exact PEqualNP.Outside.L_meta_61191_aux.hard_capacity_bound hn d A B hB sem'
  have budgetUniversal : budget → universal := by
    rintro ⟨hp,hc⟩
    obtain ⟨code,hcode⟩ := PEqualNP.Outside.L_meta_61191_aux.code_exists d hd hc
    refine ⟨code, ?_⟩
    intro k g
    refine ⟨PEqualNP.Outside.L_meta_61191_aux.decoder code g, ?_, ?_, ?_⟩
    · exact PEqualNP.Outside.L_meta_61191_aux.decoder_stable code g
    · exact PEqualNP.Outside.L_meta_61191_aux.decoder_exact code hcode g
    · intro M
      refine ⟨PEqualNP.Outside.L_meta_61191_aux.sender hp code g M, ?_, ?_⟩
      · exact PEqualNP.Outside.L_meta_61191_aux.sender_stable hp code g M
      · exact PEqualNP.Outside.L_meta_61191_aux.sender_semantics hp code g M _ (PEqualNP.Outside.L_meta_61191_aux.decoder_exact code hcode g)
  have universalHard : universal → hard := by
    rintro ⟨code,h⟩
    obtain ⟨B,hB,_,hserve⟩ := h n PEqualNP.Outside.L_meta_61191_aux.one
    exact ⟨B,hB,hserve Finset.univ⟩
  exact ⟨⟨hardBudget,fun h => universalHard (budgetUniversal h)⟩,
    ⟨fun h => hardBudget (universalHard h),budgetUniversal⟩⟩