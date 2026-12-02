import Mathlib
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7453

open PEqualNP.UniformTemplate

def near (n m : ℕ) (a : ℕ → Bool) (x : ℕ) : Bool :=
  (List.range n).any fun v => adj m v x && a v

def free (a b c : ℕ → Bool) (x : ℕ) : Bool := !(a x || b x || c x)

def tier3 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  free a b c x && ((near n m a x && near n m b x) && near n m c x)

def tier2 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  free a b c x && (((near n m a x && near n m b x) || (near n m a x && near n m c x)) ||
    (near n m b x && near n m c x))

def tier1 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  free a b c x && ((near n m a x || near n m b x) || near n m c x)

def cand (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  (tier3 n m a b c x || (!(List.range n).any (tier3 n m a b c) && tier2 n m a b c x)) ||
  ((!(List.range n).any (tier2 n m a b c) && tier1 n m a b c x) ||
   (!(List.range n).any (tier1 n m a b c) && free a b c x))

def pick (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  cand n m a b c x && !(List.range n).any (fun v => decide (v < x) && cand n m a b c v)

def take0 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool := pick n m a b c x && !near n m a x

def take1 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n m a b c x && (near n m a x && !near n m b x)

def take2 (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n m a b c x && ((near n m a x && near n m b x) && !near n m c x)

def takeF (n m : ℕ) (a b c : ℕ → Bool) (x : ℕ) : Bool :=
  pick n m a b c x && ((near n m a x && near n m b x) && near n m c x)

def nextF (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : Bool :=
  f || (List.range n).any (takeF n m a b c)

lemma someB {n : ℕ} {p : ℕ → Bool} : (List.range n).any p = true ↔ ∃ x < n, p x = true := by
  simp [List.any_eq_true]

lemma cand_free {n m x : ℕ} {a b c : ℕ → Bool} (h : cand n m a b c x = true) :
    free a b c x = true := by
  simp only [cand, tier3, tier2, tier1, Bool.or_eq_true, Bool.and_eq_true] at h
  tauto

lemma cand_exists {n m : ℕ} {a b c : ℕ → Bool} (h : ∃ x < n, free a b c x = true) :
    ∃ x < n, cand n m a b c x = true := by
  cases h3 : (List.range n).any (tier3 n m a b c) with
  | true =>
      obtain ⟨x, hx, ht⟩ := someB.mp h3
      exact ⟨x, hx, by simp [cand, ht]⟩
  | false =>
      cases h2 : (List.range n).any (tier2 n m a b c) with
      | true =>
          obtain ⟨x, hx, ht⟩ := someB.mp h2
          exact ⟨x, hx, by simp [cand, h3, ht]⟩
      | false =>
          cases h1 : (List.range n).any (tier1 n m a b c) with
          | true =>
              obtain ⟨x, hx, ht⟩ := someB.mp h1
              exact ⟨x, hx, by simp [cand, h2, ht]⟩
          | false =>
              obtain ⟨x, hx, ht⟩ := h
              exact ⟨x, hx, by simp [cand, h1, ht]⟩

lemma pick_cand {n m x : ℕ} {a b c : ℕ → Bool} (h : pick n m a b c x = true) :
    cand n m a b c x = true := by
  simp only [pick, Bool.and_eq_true] at h
  exact h.1

lemma pick_lower {n m x y : ℕ} {a b c : ℕ → Bool} (h : pick n m a b c x = true)
    (hy : y < n) (hyx : y < x) (hc : cand n m a b c y = true) : False := by
  have he : (List.range n).any (fun v => decide (v < x) && cand n m a b c v) = true :=
    someB.mpr ⟨y, hy, by simp [hyx, hc]⟩
  simp [pick, he] at h

lemma pick_unique {n m x y : ℕ} {a b c : ℕ → Bool} (hx : x < n) (hy : y < n)
    (hp : pick n m a b c x = true) (hq : pick n m a b c y = true) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (pick_lower hq hx h (pick_cand hp)).elim
  · exact h
  · exact (pick_lower hp hy h (pick_cand hq)).elim

lemma pick_exists {n m : ℕ} {a b c : ℕ → Bool} (h : ∃ x < n, free a b c x = true) :
    ∃ x < n, pick n m a b c x = true := by
  let s := (Finset.range n).filter (fun x => cand n m a b c x = true)
  have hs : s.Nonempty := by
    obtain ⟨x, hx, hc⟩ := cand_exists (m := m) h
    exact ⟨x, by simp [s, hx, hc]⟩
  let x := s.min' hs
  have hx : x ∈ s := Finset.min'_mem _ _
  have hx' : x < n ∧ cand n m a b c x = true := by simpa [s] using hx
  refine ⟨x, hx'.1, ?_⟩
  have hnone : (List.range n).any (fun v => decide (v < x) && cand n m a b c v) = false := by
    apply Bool.eq_false_iff.2
    intro hy
    obtain ⟨y, hy, hp⟩ := someB.mp hy
    have hp' : y < x ∧ cand n m a b c y = true := by simpa using hp
    exact (Nat.not_lt_of_ge (Finset.min'_le s y (by simp [s, hy, hp'.2]))) hp'.1
  simp [pick, hx'.2, hnone]

lemma adj_sym (m x y : ℕ) : adj m x y = adj m y x := by
  by_cases h : x = y
  · subst y
    rfl
  · have hxy : (x == y) = false := beq_eq_false_iff_ne.mpr h
    have hyx : (y == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    change (!(x == y) && m.testBit (pairIdx x y)) =
      (!(y == x) && m.testBit (pairIdx y x))
    simp [hxy, hyx, pairIdx, min_comm, max_comm]

lemma adj_self (m x : ℕ) : adj m x x = false := by simp [adj]

def proper (n m : ℕ) (a : ℕ → Bool) : Prop :=
  ∀ x < n, ∀ y < n, a x = true → a y = true → adj m x y = false

def separate (n : ℕ) (a b : ℕ → Bool) : Prop :=
  ∀ x < n, a x = true → b x = true → False

def good (n m : ℕ) (a b c : ℕ → Bool) : Prop :=
  proper n m a ∧ proper n m b ∧ proper n m c ∧ separate n a b ∧ separate n a c ∧ separate n b c

lemma proper_step {n m : ℕ} {p d e : ℕ → Bool}
    (h : proper n m d)
    (hu : ∀ x < n, ∀ y < n, p x = true → p y = true → x = y)
    (he : ∀ x, e x = true → p x = true ∧ near n m d x = false) :
    proper n m (fun x => d x || e x) := by
  have hn : ∀ x y : ℕ, x < n → d x = true → near n m d y = false → adj m x y = false := by
    intro x y hx hd hnear
    apply Bool.eq_false_iff.2
    intro ha
    have hac : near n m d y = true := someB.mpr ⟨x, hx, by simp [ha, hd]⟩
    simp [hnear] at hac
  intro x hx y hy hdx hdy
  simp only [Bool.or_eq_true] at hdx hdy
  rcases hdx with dx | ex <;> rcases hdy with dy | ey
  · exact h x hx y hy dx dy
  · exact hn x y hx dx (he y ey).2
  · rw [adj_sym m x y]
    exact hn y x hy dy (he x ex).2
  · rw [hu x hx y hy (he x ex).1 (he y ey).1, adj_self]

lemma separate_step {n : ℕ} {a b p q : ℕ → Bool}
    (h : separate n a b)
    (hp : ∀ x, p x = true → b x = false)
    (hq : ∀ x, q x = true → a x = false)
    (hpq : ∀ x, p x = true → q x = true → False) :
    separate n (fun x => a x || p x) (fun x => b x || q x) := by
  intro x hx ha hb
  simp only [Bool.or_eq_true] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h x hx ha hb
  · simp [hq x hb] at ha
  · simp [hp x ha] at hb
  · exact hpq x ha hb

lemma pick_free {n m x : ℕ} {a b c : ℕ → Bool} (h : pick n m a b c x = true) :
    a x = false ∧ b x = false ∧ c x = false := by
  have hf := cand_free (pick_cand h)
  simpa [free, Bool.or_eq_false_iff, and_assoc] using hf

lemma good_step {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c) :
    good n m (fun x => a x || take0 n m a b c x)
      (fun x => b x || take1 n m a b c x) (fun x => c x || take2 n m a b c x) := by
  rcases h with ⟨h0, h1, h2, h01, h02, h12⟩
  have e0 : ∀ x, take0 n m a b c x = true → pick n m a b c x = true ∧ near n m a x = false := by
    intro x h
    simpa [take0] using h
  have e1 : ∀ x, take1 n m a b c x = true →
      pick n m a b c x = true ∧ near n m a x = true ∧ near n m b x = false := by
    intro x h
    simpa [take1] using h
  have e2 : ∀ x, take2 n m a b c x = true →
      pick n m a b c x = true ∧ near n m a x = true ∧ near n m b x = true ∧ near n m c x = false := by
    intro x h
    simpa [take2, and_assoc] using h
  have hu : ∀ x < n, ∀ y < n, pick n m a b c x = true → pick n m a b c y = true → x = y :=
    fun _ hx _ hy => pick_unique hx hy
  refine ⟨proper_step h0 hu e0,
    proper_step h1 hu (fun x hx => ⟨(e1 x hx).1, (e1 x hx).2.2⟩),
    proper_step h2 hu (fun x hx => ⟨(e2 x hx).1, (e2 x hx).2.2.2⟩), ?_, ?_, ?_⟩
  · exact separate_step h01 (fun x hx => (pick_free (e0 x hx).1).2.1)
      (fun x hx => (pick_free (e1 x hx).1).1)
      (fun x hx hy => by simpa [(e0 x hx).2] using (e1 x hy).2.1)
  · exact separate_step h02 (fun x hx => (pick_free (e0 x hx).1).2.2)
      (fun x hx => (pick_free (e2 x hx).1).1)
      (fun x hx hy => by simpa [(e0 x hx).2] using (e2 x hy).2.1)
  · exact separate_step h12 (fun x hx => (pick_free (e1 x hx).1).2.2)
      (fun x hx => (pick_free (e2 x hx).1).2.1)
      (fun x hx hy => by simpa [(e1 x hx).2.2] using (e2 x hy).2.2.1)

def remSet (n : ℕ) (a b c : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter fun x => free a b c x = true

lemma rem_mem {n x : ℕ} {a b c : ℕ → Bool} :
    x ∈ remSet n a b c ↔ x < n ∧ a x = false ∧ b x = false ∧ c x = false := by
  simp [remSet, free, and_assoc]

lemma rem_progress {n m : ℕ} {a b c : ℕ → Bool} {f : Bool}
    (hf : nextF n m a b c f = false) :
    (remSet n (fun x => a x || take0 n m a b c x) (fun x => b x || take1 n m a b c x)
      (fun x => c x || take2 n m a b c x)).card ≤ (remSet n a b c).card - 1 := by
  let r := remSet n a b c
  let s := remSet n (fun x => a x || take0 n m a b c x)
    (fun x => b x || take1 n m a b c x) (fun x => c x || take2 n m a b c x)
  have sub : s ⊆ r := by
    intro x hx
    have hs := rem_mem.mp hx
    simp only [Bool.or_eq_false_iff] at hs
    exact rem_mem.mpr ⟨hs.1, hs.2.1.1, hs.2.2.1.1, hs.2.2.2.1⟩
  change s.card ≤ r.card - 1
  by_cases hr : r.Nonempty
  · obtain ⟨x, hx, hp⟩ := pick_exists (m := m) (a := a) (b := b) (c := c) (by
      obtain ⟨y, hy⟩ := hr
      exact ⟨y, (Finset.mem_filter.mp hy).1 |> Finset.mem_range.mp, (Finset.mem_filter.mp hy).2⟩)
    have hxr : x ∈ r := rem_mem.mpr ⟨hx, pick_free hp⟩
    have hxs : x ∉ s := by
      intro hxs
      have ht := (rem_mem.mp hxs).2
      simp only [Bool.or_eq_false_iff] at ht
      have h0 := ht.1.2
      have h1 := ht.2.1.2
      have h2 := ht.2.2.2
      have hn : (List.range n).any (takeF n m a b c) = false := (Bool.or_eq_false_iff.mp hf).2
      have h3 : takeF n m a b c x = false := by
        apply Bool.eq_false_iff.2
        intro ht
        have h := someB.mpr ⟨x, hx, ht⟩
        rw [hn] at h
        contradiction
      cases ha : near n m a x <;> cases hb : near n m b x <;> cases hc : near n m c x <;>
        simp [take0, take1, take2, takeF, hp, ha, hb, hc] at h0 h1 h2 h3
    have hlt : s.card < r.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun h => hxs (h.symm ▸ hxr)⟩)
    omega
  · have hle := Finset.card_le_card sub
    have hz : r.card = 0 := by simpa using hr
    omega

lemma color_of_total {n m : ℕ} {a b c : ℕ → Bool} (h : good n m a b c)
    (ht : ∀ x < n, free a b c x = false) :
    ∃ col : ℕ → ℕ, (∀ x < n, col x < 3) ∧
      (∀ x < n, ∀ y < n, adj m x y = true → col x ≠ col y) := by
  let col := fun x => if a x then 0 else if b x then 1 else 2
  refine ⟨col, ?_, ?_⟩
  · intro x hx
    simp only [col]
    split <;> first | decide | split <;> decide
  · intro x hx y hy hadj heq
    have htx := ht x hx
    have hty := ht y hy
    have h0 := h.1 x hx y hy
    have h1 := h.2.1 x hx y hy
    have h2 := h.2.2.1 x hx y hy
    cases hax : a x <;> cases hay : a y <;> cases hbx : b x <;> cases hby : b y <;>
      simp [col, hax, hay, hbx, hby, hadj, free] at heq htx hty h0 h1 h2
    exact (Bool.eq_false_iff.mp (h2 htx)) hty


lemma encode_col {n m : ℕ} (col : ℕ → ℕ) (hcol : ∀ u < n, col u < 3)
    (hproper : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) :
    threeCol n m = true := by
  let ds := (List.range n).map col
  have hds : ∀ d ∈ ds, d < 3 := by
    intro d hd
    rcases List.mem_map.mp (show d ∈ (List.range n).map col from hd) with ⟨u, hu, rfl⟩
    exact hcol u (List.mem_range.mp hu)
  have hc : Nat.ofDigits 3 ds < 3 ^ n := by
    simpa only [ds, List.length_map, List.length_range] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < (3 : ℕ)) hds
  have hdig (u : ℕ) (hu : u < n) : dig 3 (Nat.ofDigits 3 ds) (u + 1) = col u := by
    have hidx : u < ds.length := by
      simpa only [ds, List.length_map, List.length_range] using hu
    have hh : (ds.drop u).head! = col u := by
      apply List.head!_of_head?
      rw [List.head?_drop, List.getElem?_eq_getElem hidx]
      simp only [ds, List.getElem_map, List.getElem_range]
    rw [dig, Nat.add_sub_cancel,
      Nat.ofDigits_div_pow_eq_ofDigits_drop u (by decide) ds hds,
      Nat.ofDigits_mod_eq_head!, hh, Nat.mod_eq_of_lt (hcol u hu)]
  unfold threeCol
  refine List.any_eq_true.mpr ⟨Nat.ofDigits 3 ds, List.mem_range.mpr hc, ?_⟩
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  cases he : adj m u v with
  | false => simp
  | true =>
    have hne : (col u == col v) = false := beq_eq_false_iff_ne.mpr (hproper u hu' v hv' he)
    simp [hdig u hu', hdig v hv', hne]

def template : List Rule :=
  [.prev 63, .prev 64, .prev 65, .prev 66, .eq 1 2, .lt 2 1, .E 1 2,
   .or 1 2, .or 8 3, .not 9, .and 5 1, .ex 1 11, .and 7 12, .ex 2 13,
   .and 5 2, .ex 1 15, .and 7 16, .ex 2 17, .and 5 3, .ex 1 19, .and 7 20,
   .ex 2 21, .and 14 18, .and 14 22, .and 18 22, .and 23 22, .and 10 26,
   .or 23 24, .or 28 25, .and 10 29, .or 14 18, .or 31 22, .and 10 32,
   .ex 1 27, .ex 1 30, .ex 1 33, .not 34, .not 35, .not 36, .and 37 30,
   .and 38 33, .and 39 10, .or 27 40, .or 41 42, .or 43 44, .and 5 45,
   .ex 1 46, .and 6 47, .ex 2 48, .not 49, .and 45 50, .not 14, .not 18,
   .not 22, .and 51 52, .and 14 53, .and 51 56, .and 23 54, .and 51 58,
   .and 23 22, .and 51 60, .ex 1 61, .or 1 55, .or 2 57, .or 3 59, .or 4 62,
   .not 66]

theorem template_length : template.length = 67 := rfl

-- Adapted from L_meta_119917.lean at 0b115906dd6e0fe272b42515b56f61d1b5e0cc15.
private theorem roundMaskBit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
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

-- The in-bounds cases of getD_snoc from the same source.
private theorem roundRelEarly (cur : List ℕ) (z i : ℕ) (hi : 0 < i)
    (hj : i ≤ cur.length) : getRel (cur ++ [z]) i = getRel cur i := by
  unfold getRel
  exact List.getD_append _ _ _ _ (by omega)

private theorem roundRelLast (cur : List ℕ) (z : ℕ) :
    getRel (cur ++ [z]) (cur.length + 1) = z := by
  unfold getRel
  rw [Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

private theorem roundTupleLt {n x y : ℕ} (hx : x < n) (hy : y < n) :
    x + n * y < n ^ 2 := by
  calc
    x + n * y < n * (y + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left n (Nat.succ_le_of_lt hy)

private theorem roundDigOne {n x : ℕ} (y : ℕ) (hx : x < n) :
    dig n (x + n * y) 1 = x := by
  simp [dig, Nat.mod_eq_of_lt hx]

private theorem roundDigTwo {n x y : ℕ} (hx : x < n) (hy : y < n) :
    dig n (x + n * y) 2 = y := by
  have hn : 0 < n := by omega
  simp [dig, Nat.add_mul_div_left x y hn, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem roundSetOne {n x : ℕ} (y v : ℕ) (hx : x < n) :
    setDig n (x + n * y) 1 v = v + n * y := by
  simp only [setDig, roundDigOne y hx, show 1 - 1 = 0 by decide, Nat.pow_zero, Nat.mul_one]
  omega

private theorem roundSetTwo {n x y : ℕ} (v : ℕ) (hx : x < n) (hy : y < n) :
    setDig n (x + n * y) 2 v = x + n * v := by
  simp only [setDig, roundDigTwo hx hy, show 2 - 1 = 1 by decide, Nat.pow_one]
  rw [Nat.mul_comm y n, Nat.mul_comm v n]
  omega

private theorem roundAnyCongr {n : ℕ} {p q : ℕ → Bool} (h : ∀ v < n, p v = q v) :
    (List.range n).any p = (List.range n).any q := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  simp only [List.mem_range]
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, (h v hv).symm.trans hp⟩
  · rintro ⟨v, hv, hq⟩
    exact ⟨v, hv, (h v hv).trans hq⟩

private abbrev RoundRelation := ℕ → ℕ → Bool
private abbrev RoundRegisters := ℕ → RoundRelation

private abbrev RoundBits (n : ℕ) (mask : ℕ) (p : RoundRelation) : Prop :=
  ∀ x y, x < n → y < n → mask.testBit (x + n * y) = p x y

def Rep (n : ℕ) (s : List ℕ) (a b c : ℕ → Bool) (f : Bool) : Prop :=
  RoundBits n (getRel s 63) (fun x _ => a x) ∧
  RoundBits n (getRel s 64) (fun x _ => b x) ∧
  RoundBits n (getRel s 65) (fun x _ => c x) ∧
  RoundBits n (getRel s 66) (fun _ _ => f) ∧
  (0 < n → getRel s 67 = 2 ^ (n ^ 2) - 1 → f = false)

private def roundCoord (d x y : ℕ) : ℕ := if d = 1 then x else y

private theorem roundDigCoord {n x y d : ℕ} (hx : x < n) (hy : y < n)
    (hd : d = 1 ∨ d = 2) : dig n (x + n * y) d = roundCoord d x y := by
  rcases hd with rfl | rfl
  · simpa [roundCoord] using roundDigOne y hx
  · simpa [roundCoord] using roundDigTwo hx hy

private abbrev InPrefix (j i : ℕ) : Prop := 0 < i ∧ i ≤ j

private def RuleReads (j : ℕ) : Rule → Prop
  | .E a b | .eq a b | .lt a b => (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2)
  | .and i k | .or i k => InPrefix j i ∧ InPrefix j k
  | .not i => InPrefix j i
  | .ex d i => (d = 1 ∨ d = 2) ∧ InPrefix j i
  | .prev _ => True

private def evalRoundBool (n m : ℕ) (prv cur : RoundRegisters) : Rule → RoundRelation
  | .E a b => fun x y => adj m (roundCoord a x y) (roundCoord b x y)
  | .eq a b => fun x y => roundCoord a x y == roundCoord b x y
  | .lt a b => fun x y => decide (roundCoord a x y < roundCoord b x y)
  | .and i k => fun x y => cur i x y && cur k x y
  | .or i k => fun x y => cur i x y || cur k x y
  | .not i => fun x y => !cur i x y
  | .ex d i => fun x y => if d = 1 then (List.range n).any (fun v => cur i v y)
      else (List.range n).any (fun v => cur i x v)
  | .prev i => prv i

private def storedBits (n : ℕ) (s : List ℕ) : RoundRegisters :=
  fun i x y => (getRel s i).testBit (x + n * y)

private theorem evalRoundBit (n m : ℕ) (prv cur : List ℕ) (q : RoundRegisters)
    (rl : Rule) (hr : RuleReads cur.length rl)
    (hc : ∀ i, InPrefix cur.length i → RoundBits n (getRel cur i) (q i)) :
    RoundBits n (evalRule n 2 m prv cur rl) (evalRoundBool n m (storedBits n prv) q rl) := by
  intro x y hx hy
  have ht := roundTupleLt hx hy
  cases rl with
  | E a b =>
    simp only [RuleReads] at hr
    simp [evalRule, evalRoundBool, roundMaskBit, ht, roundDigCoord hx hy hr.1,
      roundDigCoord hx hy hr.2]
  | eq a b =>
    simp only [RuleReads] at hr
    simp [evalRule, evalRoundBool, roundMaskBit, ht, roundDigCoord hx hy hr.1,
      roundDigCoord hx hy hr.2]
  | lt a b =>
    simp only [RuleReads] at hr
    simp [evalRule, evalRoundBool, roundMaskBit, ht, roundDigCoord hx hy hr.1,
      roundDigCoord hx hy hr.2]
  | and i k =>
    simp only [RuleReads] at hr
    simp only [evalRule, evalRoundBool, Nat.testBit_and, hc i hr.1 x y hx hy, hc k hr.2 x y hx hy]
  | or i k =>
    simp only [RuleReads] at hr
    simp only [evalRule, evalRoundBool, Nat.testBit_or, hc i hr.1 x y hx hy, hc k hr.2 x y hx hy]
  | not i =>
    simp [evalRule, evalRoundBool, ht, hc i hr x y hx hy]
  | ex d i =>
    simp only [RuleReads] at hr
    have hvar : d = 1 ∨ d = 2 := hr.1
    have hb := hc i hr.2
    rcases hvar with rfl | rfl
    · simp only [evalRule, evalRoundBool, roundMaskBit, ht, decide_true, Bool.true_and,
        if_pos (show (1 : ℕ) = 1 from rfl)]
      apply roundAnyCongr
      intro v hv
      rw [roundSetOne y v hx]
      exact hb v y hv hy
    · simp only [evalRule, evalRoundBool, roundMaskBit, ht, decide_true, Bool.true_and,
        if_neg (show (2 : ℕ) ≠ 1 by decide)]
      apply roundAnyCongr
      intro v hv
      rw [roundSetTwo v hx hy]
      exact hb x v hx hv
  | prev i => rfl

private theorem foldRoundBits (n m : ℕ) (prv : List ℕ) (q : RoundRegisters)
    (rules : List Rule) (cur : List ℕ)
    (hc : ∀ i, InPrefix cur.length i → RoundBits n (getRel cur i) (q i))
    (hs : ∀ j rl, rules[j]? = some rl → RuleReads (cur.length + j) rl ∧
      ∀ x y, x < n → y < n → evalRoundBool n m (storedBits n prv) q rl x y =
        q (cur.length + j + 1) x y) :
    ∀ i, InPrefix (cur.length + rules.length) i →
      RoundBits n (getRel (rules.foldl (fun acc rl => acc ++ [evalRule n 2 m prv acc rl]) cur) i)
        (q i) := by
  induction rules generalizing cur with
  | nil => simpa using hc
  | cons rl rules ih =>
    obtain ⟨hr, hq⟩ := hs 0 rl rfl
    have hr' : RuleReads cur.length rl := by simpa only [Nat.add_zero] using hr
    have he := evalRoundBit n m prv cur q rl hr' hc
    let z := evalRule n 2 m prv cur rl
    let cur' := cur ++ [z]
    have hlen : cur'.length = cur.length + 1 := by simp [cur']
    have hc' : ∀ i, InPrefix cur'.length i → RoundBits n (getRel cur' i) (q i) := by
      intro i hi
      have hp : 0 < i := hi.1
      have hbound : i ≤ cur'.length := hi.2
      by_cases hle : i ≤ cur.length
      · change RoundBits n (getRel (cur ++ [z]) i) (q i)
        rw [roundRelEarly cur z i hp hle]
        exact hc i ⟨hp, hle⟩
      · have hi' : i = cur.length + 1 := by omega
        subst i
        change RoundBits n (getRel (cur ++ [z]) (cur.length + 1)) (q (cur.length + 1))
        rw [roundRelLast]
        intro x y hx hy
        exact (he x y hx hy).trans (hq x y hx hy)
    have hs' : ∀ j rl', rules[j]? = some rl' → RuleReads (cur'.length + j) rl' ∧
        ∀ x y, x < n → y < n → evalRoundBool n m (storedBits n prv) q rl' x y =
          q (cur'.length + j + 1) x y := by
      intro j rl' hj
      have hj' : (rl :: rules)[j + 1]? = some rl' := hj
      have hidx : cur.length + (j + 1) = cur'.length + j := by omega
      simpa only [hidx] using hs (j + 1) rl' hj'
    intro i hi
    have htotal : cur'.length + rules.length = cur.length + (rl :: rules).length := by
      simp only [hlen, List.length_cons]
      omega
    exact ih cur' hc' hs' i (htotal.symm ▸ hi)

private theorem roundEqGate {n y : ℕ} (hy : y < n) (p : ℕ → Bool) :
    (List.range n).any (fun v => (v == y) && p v) = p y := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, _, rfl, hp⟩
    exact hp
  · intro hp
    exact ⟨y, hy, rfl, hp⟩

private theorem roundNearGate (n m x : ℕ) (p : ℕ → Bool) :
    (List.range n).any (fun v => adj m x v && p v) = near n m p x := by
  unfold near
  apply roundAnyCongr
  intro v _
  simp only [adj, pairIdx, bne_comm, min_comm, max_comm]

-- Lower-numbered gates in a round supply these binary relations.
private def roundModel (n m : ℕ) (a b c : ℕ → Bool) (f : Bool) : RoundRegisters :=
  let A := near n m a
  let B := near n m b
  let C := near n m c
  let S3 := tier3 n m a b c
  let S2 := tier2 n m a b c
  let S1 := tier1 n m a b c
  let no3 := !((List.range n).any S3)
  let no2 := !((List.range n).any S2)
  let no1 := !((List.range n).any S1)
  let K := cand n m a b c
  let smaller := fun x => (List.range n).any (fun v => decide (v < x) && K v)
  let P := pick n m a b c
  fun i => match i with
  | 1 => fun x _ => a x
  | 2 => fun x _ => b x
  | 3 => fun x _ => c x
  | 4 => fun _ _ => f
  | 5 => fun x y => x == y
  | 6 => fun x y => decide (y < x)
  | 7 => fun x y => adj m x y
  | 8 => fun x _ => a x || b x
  | 9 => fun x _ => a x || b x || c x
  | 10 => fun x _ => free a b c x
  | 11 => fun x y => (x == y) && a x
  | 12 => fun _ y => a y
  | 13 => fun x y => adj m x y && a y
  | 14 => fun x _ => A x
  | 15 => fun x y => (x == y) && b x
  | 16 => fun _ y => b y
  | 17 => fun x y => adj m x y && b y
  | 18 => fun x _ => B x
  | 19 => fun x y => (x == y) && c x
  | 20 => fun _ y => c y
  | 21 => fun x y => adj m x y && c y
  | 22 => fun x _ => C x
  | 23 => fun x _ => A x && B x
  | 24 => fun x _ => A x && C x
  | 25 => fun x _ => B x && C x
  | 26 => fun x _ => (A x && B x) && C x
  | 27 => fun x _ => S3 x
  | 28 => fun x _ => (A x && B x) || (A x && C x)
  | 29 => fun x _ => ((A x && B x) || (A x && C x)) || (B x && C x)
  | 30 => fun x _ => S2 x
  | 31 => fun x _ => A x || B x
  | 32 => fun x _ => A x || B x || C x
  | 33 => fun x _ => S1 x
  | 34 => fun _ _ => (List.range n).any S3
  | 35 => fun _ _ => (List.range n).any S2
  | 36 => fun _ _ => (List.range n).any S1
  | 37 => fun _ _ => no3
  | 38 => fun _ _ => no2
  | 39 => fun _ _ => no1
  | 40 => fun x _ => no3 && S2 x
  | 41 => fun x _ => no2 && S1 x
  | 42 => fun x _ => no1 && free a b c x
  | 43 => fun x _ => S3 x || (no3 && S2 x)
  | 44 => fun x _ => (no2 && S1 x) || (no1 && free a b c x)
  | 45 => fun x _ => K x
  | 46 => fun x y => (x == y) && K x
  | 47 => fun _ y => K y
  | 48 => fun x y => decide (y < x) && K y
  | 49 => fun x _ => smaller x
  | 50 => fun x _ => !smaller x
  | 51 => fun x _ => P x
  | 52 => fun x _ => !A x
  | 53 => fun x _ => !B x
  | 54 => fun x _ => !C x
  | 55 => fun x _ => take0 n m a b c x
  | 56 => fun x _ => A x && !B x
  | 57 => fun x _ => take1 n m a b c x
  | 58 => fun x _ => (A x && B x) && !C x
  | 59 => fun x _ => take2 n m a b c x
  | 60 => fun x _ => (A x && B x) && C x
  | 61 => fun x _ => takeF n m a b c x
  | 62 => fun _ _ => (List.range n).any (takeF n m a b c)
  | 63 => fun x _ => a x || take0 n m a b c x
  | 64 => fun x _ => b x || take1 n m a b c x
  | 65 => fun x _ => c x || take2 n m a b c x
  | 66 => fun _ _ => nextF n m a b c f
  | 67 => fun _ _ => !(nextF n m a b c f)
  | _ => fun _ _ => false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem roundModelStep {n m : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) (j : ℕ) (rl : Rule) (hj : template[j]? = some rl) :
    RuleReads j rl ∧ ∀ x y, x < n → y < n →
      evalRoundBool n m (storedBits n s) (roundModel n m a b c f) rl x y =
        roundModel n m a b c f (j + 1) x y := by
  have hjlt : j < 67 := by simpa only [template_length] using (List.getElem?_eq_some_iff.mp hj).1
  interval_cases j <;> change some _ = some rl at hj <;> replace hj := Option.some.inj hj <;> subst rl
  all_goals
    refine ⟨by simp [RuleReads, InPrefix], ?_⟩
    intro x y hx hy
    first
    | rfl
    | exact h.1 x y hx hy
    | exact h.2.1 x y hx hy
    | exact h.2.2.1 x y hx hy
    | exact h.2.2.2.1 x y hx hy
    | exact roundEqGate hy _
    | exact roundNearGate n m x _

private theorem templateRoundBits {n m : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) (i : ℕ) (hi : 0 < i) (hb : i ≤ 67) :
    RoundBits n (getRel (round n 2 m template s) i) (roundModel n m a b c f i) := by
  unfold PEqualNP.UniformTemplate.round
  apply foldRoundBits
  · intro j hj
    have hpos : 0 < j := hj.1
    have hzero : j ≤ 0 := hj.2
    omega
  · intro j rl hj
    simpa only [List.length_nil, Nat.zero_add] using roundModelStep (m := m) h j rl hj
  · exact ⟨hi, by simpa only [List.length_nil, Nat.zero_add, template_length] using hb⟩

theorem rep_zero (n : ℕ) :
    Rep n (template.map fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => false) false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro x y _ _; exact Nat.zero_testBit (x + n * y)
  · intro _ _; rfl

theorem rep_round {n m : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) : Rep n (round n 2 m template s)
      (fun x => a x || take0 n m a b c x) (fun x => b x || take1 n m a b c x)
      (fun x => c x || take2 n m a b c x) (nextF n m a b c f) := by
  refine ⟨templateRoundBits h 63 (by decide) (by decide),
    templateRoundBits h 64 (by decide) (by decide),
    templateRoundBits h 65 (by decide) (by decide),
    templateRoundBits h 66 (by decide) (by decide), ?_⟩
  intro hn hfull
  have hbit := templateRoundBits (m := m) h 67 (by decide) (by decide) 0 0 hn hn
  change (getRel (round n 2 m template s) 67).testBit (0 + n * 0) =
    Bool.not (nextF n m a b c f) at hbit
  rw [hfull, Nat.testBit_two_pow_sub_one] at hbit
  have ht : 0 < n ^ 2 := by simpa using roundTupleLt hn hn
  simpa [ht] using hbit.symm

theorem rep_answer {n : ℕ} {s : List ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : Rep n s a b c f) (hn : 0 < n) (hfull : getRel s 67 = 2 ^ (n ^ 2) - 1) : f = false :=
  h.2.2.2.2 hn hfull

-- The iteration identity is adapted from L_meta_119917.lean at
-- 0b115906dd6e0fe272b42515b56f61d1b5e0cc15.
lemma iter_snoc (n m k : ℕ) (s : List ℕ) :
    iter n 2 m template (k + 1) s = round n 2 m template (iter n 2 m template k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n 2 m template s)

lemma progress_state {n m k : ℕ} {a b c : ℕ → Bool} {f : Bool}
    (h : f = false → (remSet n a b c).card ≤ n - k)
    (hf : nextF n m a b c f = false) :
    (remSet n (fun x => a x || take0 n m a b c x) (fun x => b x || take1 n m a b c x)
      (fun x => c x || take2 n m a b c x)).card ≤ n - (k + 1) := by
  have h0 : f = false := (Bool.or_eq_false_iff.mp hf).1
  have h1 := h h0
  have h2 := rem_progress hf
  omega

lemma iteration_rep {n m : ℕ} (k : ℕ) :
    ∃ (a b c : ℕ → Bool) (f : Bool),
      Rep n (iter n 2 m template k (template.map fun _ => 0)) a b c f ∧
      good n m a b c ∧ (f = false → (remSet n a b c).card ≤ n - k) := by
  induction k with
  | zero =>
      refine ⟨fun _ => false, fun _ => false, fun _ => false, false, rep_zero n, ?_, ?_⟩
      · simp [good, proper, separate]
      · simp [remSet, free]
  | succ k ih =>
      obtain ⟨a, b, c, f, hr, hg, hp⟩ := ih
      rw [iter_snoc]
      exact ⟨_, _, _, _, rep_round hr, good_step hg, progress_state hp⟩

lemma answer_sound {n m : ℕ} (hn : 1 ≤ n) (ha : answer n 2 m template = true) :
    threeCol n m = true := by
  have hclock : n ≤ template.length * n ^ 2 := by
    have hsq : n ≤ n ^ 2 := by
      rw [pow_two]
      simpa using Nat.mul_le_mul_left n hn
    rw [template_length]
    omega
  obtain ⟨a, b, c, f, hr, hg, hp⟩ := iteration_rep (m := m) (template.length * n ^ 2)
  have ha' : getRel (iter n 2 m template (template.length * n ^ 2) (template.map fun _ => 0)) 67 =
      2 ^ (n ^ 2) - 1 := beq_iff_eq.mp ha
  have hz := hp (rep_answer hr hn ha')
  have he : n - template.length * n ^ 2 = 0 := Nat.sub_eq_zero_of_le hclock
  rw [he, Nat.le_zero, Finset.card_eq_zero] at hz
  have ht : ∀ x < n, free a b c x = false := by
    intro x hx
    apply Bool.eq_false_iff.2
    intro hfree
    have hx' : x ∈ remSet n a b c := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hfree⟩
    rw [hz] at hx'
    exact Finset.notMem_empty _ hx'
  obtain ⟨col, hc, hproper⟩ := color_of_total hg ht
  exact encode_col col hc hproper

end PEqualNP.Outside.L_lib_7453

theorem PEqualNP.Outside.L_lib_7453 :
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 63, PEqualNP.UniformTemplate.Rule.prev 64, PEqualNP.UniformTemplate.Rule.prev 65, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 7 12, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 7 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.and 18 22, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 10 26, PEqualNP.UniformTemplate.Rule.or 23 24, PEqualNP.UniformTemplate.Rule.or 28 25, PEqualNP.UniformTemplate.Rule.and 10 29, PEqualNP.UniformTemplate.Rule.or 14 18, PEqualNP.UniformTemplate.Rule.or 31 22, PEqualNP.UniformTemplate.Rule.and 10 32, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 37 30, PEqualNP.UniformTemplate.Rule.and 38 33, PEqualNP.UniformTemplate.Rule.and 39 10, PEqualNP.UniformTemplate.Rule.or 27 40, PEqualNP.UniformTemplate.Rule.or 41 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 5 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 6 47, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.not 49, PEqualNP.UniformTemplate.Rule.and 45 50, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 51 52, PEqualNP.UniformTemplate.Rule.and 14 53, PEqualNP.UniformTemplate.Rule.and 51 56, PEqualNP.UniformTemplate.Rule.and 23 54, PEqualNP.UniformTemplate.Rule.and 51 58, PEqualNP.UniformTemplate.Rule.and 23 22, PEqualNP.UniformTemplate.Rule.and 51 60, PEqualNP.UniformTemplate.Rule.ex 1 61, PEqualNP.UniformTemplate.Rule.or 1 55, PEqualNP.UniformTemplate.Rule.or 2 57, PEqualNP.UniformTemplate.Rule.or 3 59, PEqualNP.UniformTemplate.Rule.or 4 62, PEqualNP.UniformTemplate.Rule.not 66]; PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧ ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n 2 m T = true → PEqualNP.UniformTemplate.threeCol n m = true := by
  change PEqualNP.UniformTemplate.WellFormed 2 true PEqualNP.Outside.L_lib_7453.template = true ∧
    ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n 2 m PEqualNP.Outside.L_lib_7453.template = true →
      PEqualNP.UniformTemplate.threeCol n m = true
  exact ⟨by decide, fun _ _ hn ha => PEqualNP.Outside.L_lib_7453.answer_sound hn ha⟩
