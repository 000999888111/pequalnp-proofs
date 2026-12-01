import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115627

namespace F2Elim
open PEqualNP.CircuitLowerBounds
open Classical

inductive T (ι : Type) : Type
  | leaf : ι → T ι
  | const : Bool → T ι
  | not : T ι → T ι
  | bin : Bool → T ι → T ι → T ι

namespace T
variable {ι : Type}

def eval (e : ι → Bool) : T ι → Bool
  | leaf i => e i
  | const b => b
  | not a => !(eval e a)
  | bin o a b => if o then (eval e a && eval e b) else (eval e a || eval e b)

noncomputable def gates : T ι → Finset (T ι)
  | leaf _ => ∅
  | const _ => ∅
  | not a => insert (not a) (gates a)
  | bin o a b => insert (bin o a b) (gates a ∪ gates b)

noncomputable def size (t : T ι) : ℕ := (gates t).card

def leaves [DecidableEq ι] : T ι → Finset ι
  | leaf i => {i}
  | const _ => ∅
  | not a => leaves a
  | bin _ a b => leaves a ∪ leaves b

def mkNot : T ι → T ι
  | const b => const (!b)
  | a => not a

noncomputable def mkBin (o : Bool) (a b : T ι) : T ι :=
  if a = const (!o) ∨ b = const (!o) then const (!o)
  else if a = const o then b
  else if b = const o then a
  else if a = b then a
  else bin o a b

noncomputable def simp : T ι → T ι
  | leaf i => leaf i
  | const b => const b
  | not a => mkNot (simp a)
  | bin o a b => mkBin o (simp a) (simp b)

def restrict [DecidableEq ι] (i : ι) : T ι → T ι
  | leaf j => if j = i then const false else leaf j
  | const b => const b
  | not a => not (restrict i a)
  | bin o a b => bin o (restrict i a) (restrict i b)

theorem eval_mkNot (e : ι → Bool) (a : T ι) : (mkNot a).eval e = !(a.eval e) := by
  cases a <;> simp [mkNot, eval]

theorem eval_mkBin (e : ι → Bool) (o : Bool) (a b : T ι) :
    (mkBin o a b).eval e = (bin o a b).eval e := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h | h <;> subst h <;> cases o <;> simp [eval]
  · subst h2; cases o <;> simp [eval]
  · subst h3; cases o <;> simp [eval]
  · subst h4; cases o <;> simp [eval]
  · rfl

theorem eval_simp (e : ι → Bool) (t : T ι) : (simp t).eval e = t.eval e := by
  induction t with
  | leaf i => rfl
  | const b => rfl
  | not a ih => simp [simp, eval_mkNot, eval, ih]
  | bin o a b iha ihb => simp [simp, eval_mkBin, eval, iha, ihb]

theorem gates_mkNot (a : T ι) : gates (mkNot a) ⊆ insert (mkNot a) (gates a) := by
  cases a <;> simp [mkNot, gates]

theorem gates_mkBin (o : Bool) (a b : T ι) :
    gates (mkBin o a b) ⊆ insert (mkBin o a b) (gates a ∪ gates b) := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · simp [gates]
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · simp [gates]

theorem gates_simp (t : T ι) : ∀ g ∈ gates (simp t), ∃ h ∈ gates t, simp h = g := by
  induction t with
  | leaf i => simp [simp, gates]
  | const b => simp [simp, gates]
  | not a ih =>
    intro g hg
    rcases Finset.mem_insert.mp (gates_mkNot _ hg) with h | h
    · exact ⟨not a, by simp [gates], by simp [simp, h]⟩
    · obtain ⟨k, hk, hk'⟩ := ih g h
      exact ⟨k, by simp [gates, hk], hk'⟩
  | bin o a b iha ihb =>
    intro g hg
    rcases Finset.mem_insert.mp (gates_mkBin _ _ _ hg) with h | h
    · exact ⟨bin o a b, by simp [gates], by simp [simp, h]⟩
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨k, hk, hk'⟩ := iha g h
        exact ⟨k, by simp [gates, hk], hk'⟩
      · obtain ⟨k, hk, hk'⟩ := ihb g h
        exact ⟨k, by simp [gates, hk], hk'⟩

theorem size_simp (t : T ι) : (simp t).size ≤ t.size := by
  unfold size
  calc (gates (simp t)).card ≤ ((gates t).image simp).card := by
        apply Finset.card_le_card
        intro g hg
        obtain ⟨h, hh, rfl⟩ := gates_simp t g hg
        exact Finset.mem_image_of_mem _ hh
    _ ≤ (gates t).card := Finset.card_image_le

def children : T ι → List (T ι)
  | not a => [a]
  | bin _ a b => [a, b]
  | _ => []

theorem self_mem_gates_not (a : T ι) : not a ∈ gates (not a) := by simp [gates]

theorem self_mem_gates_bin (o : Bool) (a b : T ι) : bin o a b ∈ gates (bin o a b) := by simp [gates]

theorem gates_eq_empty (t : T ι) (h : gates t = ∅) : (∃ i, t = leaf i) ∨ ∃ b, t = const b := by
  cases t with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | const b => exact Or.inr ⟨b, rfl⟩
  | not a => exact absurd h (Finset.ne_empty_of_mem (self_mem_gates_not a))
  | bin o a b => exact absurd h (Finset.ne_empty_of_mem (self_mem_gates_bin o a b))

theorem leaf_not_mem_gates (t : T ι) (i : ι) : leaf i ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | const b => simp [gates]
  | not a ih => simp [gates, ih]
  | bin o a b iha ihb => simp [gates, iha, ihb]

theorem const_not_mem_gates (t : T ι) (c : Bool) : const c ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | const b => simp [gates]
  | not a ih => simp [gates, ih]
  | bin o a b iha ihb => simp [gates, iha, ihb]

theorem self_mem_gates (t : T ι) (h : t ∈ gates t ∨ gates t ≠ ∅) : t ∈ gates t := by
  cases t with
  | leaf i => rcases h with h | h <;> simp [gates] at h
  | const b => rcases h with h | h <;> simp [gates] at h
  | not a => exact self_mem_gates_not a
  | bin o a b => exact self_mem_gates_bin o a b

theorem gates_child {c g : T ι} (h : c ∈ children g) : gates c ⊆ gates g := by
  cases g with
  | leaf i => simp [children] at h
  | const b => simp [children] at h
  | not a =>
    simp only [children, List.mem_singleton] at h
    subst h
    exact Finset.subset_insert _ _
  | bin o a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> subst h
    · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem gates_trans {g : T ι} : ∀ {t : T ι}, g ∈ gates t → gates g ⊆ gates t := by
  intro t
  induction t with
  | leaf i => intro h; simp [gates] at h
  | const b => intro h; simp [gates] at h
  | not a ih =>
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
    · exact (ih h).trans (Finset.subset_insert _ _)
  | bin o a b iha ihb =>
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
    · rcases Finset.mem_union.mp h with h | h
      · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

theorem child_ne {c g : T ι} (h : c ∈ children g) : c ≠ g := by
  intro e
  subst e
  cases c with
  | leaf i => simp [children] at h
  | const b => simp [children] at h
  | not a =>
    simp only [children, List.mem_singleton] at h
    have := congrArg sizeOf h
    simp at this
  | bin o a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · have := congrArg sizeOf h
      simp at this
      omega
    · have := congrArg sizeOf h
      simp at this

theorem exists_parent {g : T ι} : ∀ {t : T ι}, g ∈ gates t → g ≠ t →
    ∃ p ∈ gates t, g ∈ children p := by
  intro t
  induction t with
  | leaf i => intro h; simp [gates] at h
  | const b => intro h; simp [gates] at h
  | not a ih =>
    intro h hne
    rcases Finset.mem_insert.mp h with h | h
    · exact absurd h hne
    · by_cases ha : g = a
      · exact ⟨not a, self_mem_gates_not a, by simp [children, ha]⟩
      · obtain ⟨p, hp, hc⟩ := ih h ha
        exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩
  | bin o a b iha ihb =>
    intro h hne
    rcases Finset.mem_insert.mp h with h | h
    · exact absurd h hne
    · rcases Finset.mem_union.mp h with h | h
      · by_cases ha : g = a
        · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha]⟩
        · obtain ⟨p, hp, hc⟩ := iha h ha
          exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hc⟩
      · by_cases hb : g = b
        · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, hb]⟩
        · obtain ⟨p, hp, hc⟩ := ihb h hb
          exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hc⟩

theorem mkNot_cases (a : T ι) :
    (∃ c, a = const c ∧ mkNot a = const (!c)) ∨ (mkNot a = not a ∧ ∀ c, a ≠ const c) := by
  cases a <;> simp [mkNot]

theorem mkBin_cases (o : Bool) (a b : T ι) :
    mkBin o a b = const (!o) ∨ mkBin o a b = a ∨ mkBin o a b = b ∨
      (mkBin o a b = bin o a b ∧ a ≠ b ∧ (∀ c, a ≠ const c) ∧ ∀ c, b ≠ const c) := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, h4, ?_, ?_⟩))
    · intro c hc
      subst hc
      by_cases hco : c = o
      · exact h2 (by rw [hco])
      · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))
    · intro c hc
      subst hc
      by_cases hco : c = o
      · exact h3 (by rw [hco])
      · exact h1 (Or.inr (by cases c <;> cases o <;> simp_all))

theorem mkBin_const_left (o c : Bool) (b : T ι) :
    mkBin o (const c) b = const (!o) ∨ mkBin o (const c) b = b := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    by_cases hco : c = o
    · exact h2 (by rw [hco])
    · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))
  · exact Or.inr h4
  · exfalso
    by_cases hco : c = o
    · exact h2 (by rw [hco])
    · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))

theorem mkBin_const_right (o c : Bool) (a : T ι) :
    mkBin o a (const c) = const (!o) ∨ mkBin o a (const c) = a := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · by_cases hco : c = o
    · exact Or.inr (by rw [h2, hco])
    · exact absurd (Or.inr (by cases c <;> cases o <;> simp_all)) h1
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exfalso
    by_cases hco : c = o
    · exact h3 (by rw [hco])
    · exact h1 (Or.inr (by cases c <;> cases o <;> simp_all))

theorem gates_hom (F : T ι → T ι) (hn : ∀ a, F (not a) = mkNot (F a))
    (hb : ∀ o a b, F (bin o a b) = mkBin o (F a) (F b))
    (hl : ∀ i, gates (F (leaf i)) = ∅) (hc : ∀ c, gates (F (const c)) = ∅)
    (Z : Finset (T ι)) (hZ : ∀ g ∈ Z, ∃ c ∈ children g, ∃ b, F c = const b) :
    ∀ t : T ι, gates (F t) ⊆ (gates t \ Z).image F := by
  intro t
  induction t with
  | leaf i => rw [hl]; exact Finset.empty_subset _
  | const c => rw [hc]; exact Finset.empty_subset _
  | not a ih =>
    have mono : (gates a \ Z).image F ⊆ (gates (not a) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl _))
    intro x hx
    rw [hn] at hx
    rcases Finset.mem_insert.mp (gates_mkNot _ hx) with h | h
    · by_cases hz : not a ∈ Z
      · obtain ⟨c, hcm, b, hcb⟩ := hZ _ hz
        simp only [children, List.mem_singleton] at hcm
        subst hcm
        rw [hcb] at hx
        simp [mkNot, gates] at hx
      · exact Finset.mem_image.mpr ⟨not a, Finset.mem_sdiff.mpr ⟨self_mem_gates_not a, hz⟩,
          by rw [hn, h]⟩
    · exact mono (ih h)
  | bin o a b iha ihb =>
    have monoa : (gates a \ Z).image F ⊆ (gates (bin o a b) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff
        (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (le_refl _))
    have monob : (gates b \ Z).image F ⊆ (gates (bin o a b) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff
        (Finset.subset_union_right.trans (Finset.subset_insert _ _)) (le_refl _))
    intro x hx
    rw [hb] at hx
    by_cases hz : bin o a b ∈ Z
    · obtain ⟨c, hcm, c', hcb⟩ := hZ _ hz
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with hcm | hcm <;> subst hcm
      · rw [hcb] at hx
        rcases mkBin_const_left o c' (F b) with h | h <;> rw [h] at hx
        · simp [gates] at hx
        · exact monob (ihb hx)
      · rw [hcb] at hx
        rcases mkBin_const_right o c' (F a) with h | h <;> rw [h] at hx
        · simp [gates] at hx
        · exact monoa (iha hx)
    · rcases Finset.mem_insert.mp (gates_mkBin _ _ _ hx) with h | h
      · exact Finset.mem_image.mpr ⟨bin o a b, Finset.mem_sdiff.mpr ⟨self_mem_gates_bin o a b, hz⟩,
          by rw [hb, h]⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact monoa (iha h)
        · exact monob (ihb h)

theorem size_hom (F : T ι → T ι) (hn : ∀ a, F (not a) = mkNot (F a))
    (hb : ∀ o a b, F (bin o a b) = mkBin o (F a) (F b))
    (hl : ∀ i, gates (F (leaf i)) = ∅) (hc : ∀ c, gates (F (const c)) = ∅)
    (t : T ι) (Z : Finset (T ι))
    (hZ : ∀ g ∈ Z, g ∈ gates t ∧ ∃ c ∈ children g, ∃ b, F c = const b) :
    (F t).size + Z.card ≤ t.size := by
  have h1 := Finset.card_le_card (gates_hom F hn hb hl hc Z (fun g hg => (hZ g hg).2) t)
  have h2 : ((gates t \ Z).image F).card ≤ (gates t \ Z).card := Finset.card_image_le
  have h3 : (gates t \ Z).card = (gates t).card - Z.card :=
    Finset.card_sdiff_of_subset (fun g hg => (hZ g hg).1)
  have h4 : Z.card ≤ (gates t).card := Finset.card_le_card (fun g hg => (hZ g hg).1)
  unfold size
  omega

def Norm (t : T ι) : Prop :=
  ∀ g ∈ gates t, (∀ c ∈ children g, ∀ b, c ≠ const b) ∧ ∀ o a, g ≠ bin o a a

theorem norm_simp (t : T ι) : Norm (simp t) := by
  induction t with
  | leaf i => intro g hg; simp [simp, gates] at hg
  | const b => intro g hg; simp [simp, gates] at hg
  | not a ih =>
    intro g hg
    simp only [simp] at hg
    rcases mkNot_cases (simp a) with ⟨c, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hg; simp [gates] at hg
    · rw [h1] at hg
      rcases Finset.mem_insert.mp hg with h | h
      · subst h
        refine ⟨?_, by intro o a' h; cases h⟩
        intro c hc b
        simp only [children, List.mem_singleton] at hc
        subst hc
        exact h2 b
      · exact ih g h
  | bin o a b iha ihb =>
    intro g hg
    simp only [simp] at hg
    rcases mkBin_cases o (simp a) (simp b) with h | h | h | ⟨h, hne, hca, hcb⟩
    · rw [h] at hg; simp [gates] at hg
    · rw [h] at hg; exact iha g hg
    · rw [h] at hg; exact ihb g hg
    · rw [h] at hg
      rcases Finset.mem_insert.mp hg with h' | h'
      · subst h'
        refine ⟨?_, ?_⟩
        · intro c hc b'
          simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hc | hc <;> subst hc
          · exact hca b'
          · exact hcb b'
        · intro o' a' h''
          injection h'' with _ e1 e2
          exact hne (e1.trans e2.symm)
      · rcases Finset.mem_union.mp h' with h' | h'
        · exact iha g h'
        · exact ihb g h'

theorem exists_low (t : T ι) (h : gates t ≠ ∅) :
    ∃ g ∈ gates t, ∀ c ∈ children g, gates c = ∅ := by
  induction t with
  | leaf i => simp [gates] at h
  | const b => simp [gates] at h
  | not a ih =>
    by_cases ha : gates a = ∅
    · exact ⟨not a, self_mem_gates_not a, by simpa [children] using ha⟩
    · obtain ⟨g, hg, hc⟩ := ih ha
      exact ⟨g, Finset.mem_insert_of_mem hg, hc⟩
  | bin o a b iha ihb =>
    by_cases ha : gates a = ∅
    · by_cases hb : gates b = ∅
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha, hb]⟩
      · obtain ⟨g, hg, hc⟩ := ihb hb
        exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_right _ hg), hc⟩
    · obtain ⟨g, hg, hc⟩ := iha ha
      exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_left _ hg), hc⟩

theorem exists_bottom (t : T ι) (hn : Norm t) (hs : 0 < t.size) :
    ∃ g ∈ gates t, (∃ i, g = not (leaf i)) ∨ ∃ o i j, i ≠ j ∧ g = bin o (leaf i) (leaf j) := by
  have hne : gates t ≠ ∅ := by
    intro h
    simp [size, h] at hs
  obtain ⟨g, hg, hc⟩ := exists_low t hne
  have hN := hn g hg
  have key : ∀ c ∈ children g, ∃ i, c = leaf i := by
    intro c hcm
    rcases gates_eq_empty c (hc c hcm) with h | ⟨b, h⟩
    · exact h
    · exact absurd h (hN.1 c hcm b)
  refine ⟨g, hg, ?_⟩
  cases g with
  | leaf i => exact absurd hg (leaf_not_mem_gates t i)
  | const b => exact absurd hg (const_not_mem_gates t b)
  | not a =>
    obtain ⟨i, hi⟩ := key a (by simp [children])
    exact Or.inl ⟨i, by rw [hi]⟩
  | bin o a b =>
    obtain ⟨i, hi⟩ := key a (by simp [children])
    obtain ⟨j, hj⟩ := key b (by simp [children])
    subst hi
    subst hj
    refine Or.inr ⟨o, i, j, ?_, rfl⟩
    intro hij
    subst hij
    exact hN.2 o (leaf i) rfl

section dec
variable [DecidableEq ι]

theorem eval_congr (t : T ι) (e e' : ι → Bool) (h : ∀ i ∈ leaves t, e i = e' i) :
    t.eval e = t.eval e' := by
  induction t with
  | leaf i => exact h i (by simp [leaves])
  | const b => rfl
  | not a ih => simp only [eval]; rw [ih h]
  | bin o a b iha ihb =>
    simp only [eval]
    rw [iha (fun i hi => h i (by simp [leaves, hi])), ihb (fun i hi => h i (by simp [leaves, hi]))]

theorem leaves_mkNot (a : T ι) : leaves (mkNot a) = leaves a := by
  cases a <;> simp [mkNot, leaves]

theorem leaves_mkBin (o : Bool) (a b : T ι) : leaves (mkBin o a b) ⊆ leaves a ∪ leaves b := by
  rcases mkBin_cases o a b with h | h | h | ⟨h, -⟩ <;> rw [h]
  · simp [leaves]
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right
  · simp [leaves]

theorem leaves_simp (t : T ι) : leaves (simp t) ⊆ leaves t := by
  induction t with
  | leaf i => simp [simp]
  | const b => simp [simp]
  | not a ih => simpa [simp, leaves_mkNot, leaves] using ih
  | bin o a b iha ihb =>
    simp only [simp, leaves]
    exact (leaves_mkBin o _ _).trans (Finset.union_subset_union iha ihb)

theorem eval_restrict (i : ι) (e : ι → Bool) (hi : e i = false) (t : T ι) :
    (restrict i t).eval e = t.eval e := by
  induction t with
  | leaf j =>
    simp only [restrict]
    split_ifs with h
    · subst h; simp [eval, hi]
    · rfl
  | const b => rfl
  | not a ih => simp [restrict, eval, ih]
  | bin o a b iha ihb => simp [restrict, eval, iha, ihb]

theorem leaves_restrict (i : ι) (t : T ι) : leaves (restrict i t) ⊆ (leaves t).erase i := by
  induction t with
  | leaf j =>
    simp only [restrict]
    split_ifs with h
    · simp [leaves]
    · simp [leaves, h]
  | const b => simp [restrict, leaves]
  | not a ih => simpa [restrict, leaves] using ih
  | bin o a b iha ihb =>
    simp only [restrict, leaves]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := Finset.mem_erase.mp (iha hx)
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
    · have := Finset.mem_erase.mp (ihb hx)
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩

noncomputable def kill (i : ι) (t : T ι) : T ι := simp (restrict i t)

theorem kill_spec (t : T ι) (i : ι) : Norm (kill i t) ∧ leaves (kill i t) ⊆ (leaves t).erase i ∧
    ∀ e : ι → Bool, e i = false → (kill i t).eval e = t.eval e :=
  ⟨norm_simp _, (leaves_simp _).trans (leaves_restrict i t),
    fun e he => (eval_simp e _).trans (eval_restrict i e he t)⟩

theorem kill_count (t : T ι) (i : ι) (Z : Finset (T ι))
    (hZ : ∀ g ∈ Z, g ∈ gates t ∧ ∃ c ∈ children g, ∃ b, kill i c = const b) :
    (kill i t).size + Z.card ≤ t.size := by
  apply size_hom (kill i) (fun a => rfl) (fun o a b => rfl) _ (fun c => by simp [kill, restrict, simp, gates]) t Z hZ
  intro j
  simp only [kill, restrict]
  split_ifs <;> simp [simp, gates]

theorem kill_leaf (i : ι) : kill i (leaf i : T ι) = const false := by
  simp [kill, restrict, simp]

noncomputable def readers (t : T ι) (i : ι) : Finset (T ι) :=
  (gates t).filter (fun g => leaf i ∈ children g)

theorem kill_readers (t : T ι) (i : ι) : (kill i t).size + (readers t i).card ≤ t.size := by
  apply kill_count
  intro g hg
  have := Finset.mem_filter.mp hg
  exact ⟨this.1, leaf i, this.2, false, kill_leaf i⟩

theorem kill_and_not (t : T ι) (i : ι) (g : T ι) (hg : g ∈ gates t) (hne : g ≠ t)
    (hgi : g = not (leaf i) ∨ ∃ c, g = bin true (leaf i) c ∨ g = bin true c (leaf i)) :
    (kill i t).size + 2 ≤ t.size := by
  obtain ⟨p, hp, hc⟩ := exists_parent hg hne
  have hgp : g ≠ p := child_ne hc
  have hkg : ∃ b, kill i g = const b := by
    rcases hgi with h | ⟨c, h | h⟩ <;> subst h
    · exact ⟨true, by simp [kill, restrict, simp, mkNot]⟩
    · exact ⟨false, by simp [kill, restrict, simp, mkBin]⟩
    · exact ⟨false, by simp [kill, restrict, simp, mkBin]⟩
  have hgc : leaf i ∈ children g := by
    rcases hgi with h | ⟨c, h | h⟩ <;> subst h <;> simp [children]
  have := kill_count t i {g, p} (by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst h; exact ⟨hg, leaf i, hgc, false, kill_leaf i⟩
    · rw [Finset.mem_singleton.mp h]
      obtain ⟨b, hb⟩ := hkg
      exact ⟨hp, g, hc, b, hb⟩)
  rw [Finset.card_pair hgp] at this
  exact this

end dec

noncomputable def repl (g z : T ι) : T ι → T ι
  | leaf i => if leaf i = g then z else leaf i
  | const b => if const b = g then z else const b
  | not a => if not a = g then z else not (repl g z a)
  | bin o a b => if bin o a b = g then z else bin o (repl g z a) (repl g z b)

theorem gates_repl (g z : T ι) (hz : gates z = ∅) :
    ∀ t : T ι, gates (repl g z t) ⊆ (gates t \ {g}).image (repl g z) := by
  intro t
  induction t with
  | leaf i => simp only [repl]; split_ifs <;> simp [hz, gates]
  | const b => simp only [repl]; split_ifs <;> simp [hz, gates]
  | not a ih =>
    by_cases h : not a = g
    · simp [repl, h, hz]
    · have mono : (gates a \ {g}).image (repl g z) ⊆ (gates (not a) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl _))
      have e : repl g z (not a) = not (repl g z a) := by simp [repl, h]
      rw [e]
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_image.mpr ⟨not a, Finset.mem_sdiff.mpr ⟨self_mem_gates_not a,
          by simpa using h⟩, by rw [e, hx]⟩
      · exact mono (ih hx)
  | bin o a b iha ihb =>
    by_cases h : bin o a b = g
    · simp [repl, h, hz]
    · have monoa : (gates a \ {g}).image (repl g z) ⊆ (gates (bin o a b) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (le_refl _))
      have monob : (gates b \ {g}).image (repl g z) ⊆ (gates (bin o a b) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) (le_refl _))
      have e : repl g z (bin o a b) = bin o (repl g z a) (repl g z b) := by simp [repl, h]
      rw [e]
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_image.mpr ⟨bin o a b, Finset.mem_sdiff.mpr ⟨self_mem_gates_bin o a b,
          by simpa using h⟩, by rw [e, hx]⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact monoa (iha hx)
        · exact monob (ihb hx)

theorem size_repl (t g z : T ι) (hg : g ∈ gates t) (hz : gates z = ∅) :
    (repl g z t).size + 1 ≤ t.size := by
  have h1 := Finset.card_le_card (gates_repl g z hz t)
  have h2 : ((gates t \ {g}).image (repl g z)).card ≤ (gates t \ {g}).card := Finset.card_image_le
  have h3 : (gates t \ {g}).card = (gates t).card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hg), Finset.card_singleton]
  have h4 : 0 < (gates t).card := Finset.card_pos.mpr ⟨g, hg⟩
  unfold size
  omega

theorem eval_repl (g z : T ι) (e : ι → Bool) (h : z.eval e = g.eval e) (t : T ι) :
    (repl g z t).eval e = t.eval e := by
  induction t with
  | leaf i =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · rfl
  | const b =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · rfl
  | not a ih =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · simp [eval, ih]
  | bin o a b iha ihb =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · simp [eval, iha, ihb]

theorem children_length (g : T ι) : (children g).length ≤ 2 := by
  cases g <;> simp [children]

section dec2
variable [DecidableEq ι]

theorem leaves_repl (g z : T ι) (t : T ι) : ∀ i ∈ leaves (repl g z t),
    i ∈ leaves z ∨ t = leaf i ∨ ∃ p ∈ gates t, p ≠ g ∧ leaf i ∈ children p := by
  induction t with
  | leaf j =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves, Finset.mem_singleton] at hi
      exact Or.inr (Or.inl (by rw [hi]))
  | const b =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp [leaves] at hi
  | not a ih =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves] at hi
      rcases ih i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨not a, self_mem_gates_not a, h, by simp [children, h1]⟩)
      · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem hp, hpg, hc⟩)
  | bin o a b iha ihb =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves, Finset.mem_union] at hi
      rcases hi with hi | hi
      · rcases iha i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨bin o a b, self_mem_gates_bin o a b, h, by simp [children, h1]⟩)
        · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hpg, hc⟩)
      · rcases ihb i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨bin o a b, self_mem_gates_bin o a b, h, by simp [children, h1]⟩)
        · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hpg, hc⟩)

theorem or_only (t : T ι) (a b : ι) (hg : bin false (leaf a) (leaf b) ∈ gates t)
    (ha : ∀ p ∈ gates t, leaf a ∈ children p → p = bin false (leaf a) (leaf b))
    (hb : ∀ p ∈ gates t, leaf b ∈ children p → p = bin false (leaf a) (leaf b))
    (e e' : ι → Bool) (h : ∀ k, k ≠ a → k ≠ b → e k = e' k) (hab : (e a || e b) = (e' a || e' b)) :
    t.eval e = t.eval e' := by
  have key : ∀ s : T ι, (s ∈ gates t ∨ gates s = ∅) →
      s = leaf a ∨ s = leaf b ∨ s.eval e = s.eval e' := by
    intro s
    induction s with
    | leaf k =>
      intro _
      by_cases h1 : k = a
      · exact Or.inl (by rw [h1])
      · by_cases h2 : k = b
        · exact Or.inr (Or.inl (by rw [h2]))
        · exact Or.inr (Or.inr (h k h1 h2))
    | const c => intro _; exact Or.inr (Or.inr rfl)
    | not c ih =>
      intro hs
      have hs' : not c ∈ gates t := by
        rcases hs with hs | hs
        · exact hs
        · exact absurd hs (Finset.ne_empty_of_mem (self_mem_gates_not c))
      have hc : c ∈ gates t ∨ gates c = ∅ := by
        by_cases hce : gates c = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem (self_mem_gates c (Or.inr hce))))
      refine Or.inr (Or.inr ?_)
      rcases ih hc with h1 | h1 | h1
      · have := ha _ hs' (by simp [children, h1]); cases this
      · have := hb _ hs' (by simp [children, h1]); cases this
      · simp [eval, h1]
    | bin o c1 c2 ih1 ih2 =>
      intro hs
      have hs' : bin o c1 c2 ∈ gates t := by
        rcases hs with hs | hs
        · exact hs
        · exact absurd hs (Finset.ne_empty_of_mem (self_mem_gates_bin o c1 c2))
      have hc1 : c1 ∈ gates t ∨ gates c1 = ∅ := by
        by_cases hce : gates c1 = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (self_mem_gates c1 (Or.inr hce)))))
      have hc2 : c2 ∈ gates t ∨ gates c2 = ∅ := by
        by_cases hce : gates c2 = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (self_mem_gates c2 (Or.inr hce)))))
      refine Or.inr (Or.inr ?_)
      by_cases hsg : bin o c1 c2 = bin false (leaf a) (leaf b)
      · rw [hsg]; simpa [eval] using hab
      · rcases ih1 hc1 with h1 | h1 | h1
        · exact absurd (ha _ hs' (by simp [children, h1])) hsg
        · exact absurd (hb _ hs' (by simp [children, h1])) hsg
        · rcases ih2 hc2 with h2 | h2 | h2
          · exact absurd (ha _ hs' (by simp [children, h2])) hsg
          · exact absurd (hb _ hs' (by simp [children, h2])) hsg
          · simp [eval, h1, h2]
  have ht : t ∈ gates t := self_mem_gates t (Or.inr (Finset.ne_empty_of_mem hg))
  rcases key t (Or.inl ht) with h1 | h1 | h1
  · rw [h1] at ht; exact absurd ht (leaf_not_mem_gates _ _)
  · rw [h1] at ht; exact absurd ht (leaf_not_mem_gates _ _)
  · exact h1

theorem leaf_parent (i : ι) : ∀ t : T ι, i ∈ leaves t → t ≠ leaf i →
    ∃ p ∈ gates t, leaf i ∈ children p := by
  intro t
  induction t with
  | leaf j =>
    intro hi hne
    simp only [leaves, Finset.mem_singleton] at hi
    exact absurd (by rw [hi]) hne
  | const b => intro hi; simp [leaves] at hi
  | not a ih =>
    intro hi _
    simp only [leaves] at hi
    by_cases ha : a = leaf i
    · exact ⟨not a, self_mem_gates_not a, by simp [children, ha]⟩
    · obtain ⟨p, hp, hc⟩ := ih hi ha
      exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩
  | bin o a b iha ihb =>
    intro hi _
    simp only [leaves, Finset.mem_union] at hi
    rcases hi with hi | hi
    · by_cases ha : a = leaf i
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha]⟩
      · obtain ⟨p, hp, hc⟩ := iha hi ha
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hc⟩
    · by_cases hb : b = leaf i
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, hb]⟩
      · obtain ⟨p, hp, hc⟩ := ihb hi hb
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hc⟩

theorem leaves_le (t : T ι) : (leaves t).card ≤ t.size + 1 := by
  let U : Finset (T ι) := gates t ∪ (leaves t).image leaf
  let S : Finset (T ι) := (gates t).biUnion (fun p => (children p).toFinset)
  have hdisj : Disjoint (gates t) ((leaves t).image leaf) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact leaf_not_mem_gates t i hx
  have hU : U.card = (gates t).card + (leaves t).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => by injection h)]
  have hsub : U.erase t ⊆ S := by
    intro x hx
    obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨p, hp, hc⟩ := exists_parent h hne
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp, hc⟩ := leaf_parent i t hi (fun h' => hne h'.symm)
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hc⟩
  have hS : S.card ≤ (gates t).card * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => ?_)
    exact (List.toFinset_card_le _).trans (children_length p)
  have h1 := Finset.card_le_card hsub
  have h2 : U.card - 1 ≤ (U.erase t).card := Finset.pred_card_le_card_erase
  unfold size
  omega

end dec2

end T

def gateT (w : List (T ℕ)) (g : Gate) : T ℕ :=
  match g.op, g.inputs with
  | GateOp.not, [] => T.const true
  | GateOp.not, a :: _ => T.not (w.getD a (T.const false))
  | GateOp.and, [] => T.const true
  | GateOp.and, [a] => w.getD a (T.const false)
  | GateOp.and, [a, b] => T.bin true (w.getD a (T.const false)) (w.getD b (T.const false))
  | GateOp.or, [] => T.const false
  | GateOp.or, [a] => w.getD a (T.const false)
  | GateOp.or, [a, b] => T.bin false (w.getD a (T.const false)) (w.getD b (T.const false))
  | _, _ => T.const false

def wiresT (gs : List Gate) (w : List (T ℕ)) : List (T ℕ) :=
  gs.foldl (fun w g => w ++ [gateT w g]) w

def toT (m : ℕ) (C : Circuit) : T ℕ :=
  (wiresT C.gates ((List.range m).map T.leaf)).getD C.output (T.const false)

theorem getD_map_eval (e : ℕ → Bool) (W : List (T ℕ)) (i : ℕ) :
    (W.map (T.eval e)).getD i false = (W.getD i (T.const false)).eval e := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp [T.eval]

theorem gateT_eval (e : ℕ → Bool) (W : List (T ℕ)) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    (gateT W g).eval e = g.op.eval (g.inputs.map fun i => (W.map (T.eval e)).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only [getD_map_eval]
  rcases hop with h | h | h <;> subst h
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | [a], _ => simp [gateT, T.eval, GateOp.eval]
    | [a, b], _ => simp [gateT, T.eval, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | [a], _ => simp [gateT, T.eval, GateOp.eval]
    | [a, b], _ => simp [gateT, T.eval, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | a :: l, _ => simp [gateT, T.eval, GateOp.eval]

theorem wiresT_eval (e : ℕ → Bool) (gs : List Gate)
    (hF : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ W : List (T ℕ), (wiresT gs W).map (T.eval e) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map (T.eval e)) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    have h1 := hF g (by simp)
    have := ih (fun g' hg' => hF g' (by simp [hg'])) (W ++ [gateT W g])
    simp only [wiresT, List.foldl_cons] at this ⊢
    rw [this]
    simp [gateT_eval e W g h1.1 h1.2]

def Cov (S : Finset (T ℕ)) (W : List (T ℕ)) : Prop := ∀ t ∈ W, T.gates t ⊆ S

theorem cov_getD {S : Finset (T ℕ)} {W : List (T ℕ)} (h : Cov S W) (a : ℕ) :
    T.gates (W.getD a (T.const false)) ⊆ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [T.gates]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateT_gates {S : Finset (T ℕ)} {W : List (T ℕ)} (h : Cov S W) (g : Gate) :
    T.gates (gateT W g) ⊆ insert (gateT W g) S := by
  obtain ⟨op, ins⟩ := g
  have h0 := cov_getD h
  have ins_sub : ∀ {A B : Finset (T ℕ)} (x : T ℕ), A ⊆ B → A ⊆ insert x B :=
    fun x hAB => hAB.trans (Finset.subset_insert _ _)
  unfold gateT
  split
  all_goals first
    | (simp [T.gates]; done)
    | exact ins_sub _ (h0 _)
    | (simp only [T.gates]
       apply Finset.insert_subset_insert
       first
         | exact h0 _
         | exact Finset.union_subset (h0 _) (h0 _))

theorem wiresT_cov (gs : List Gate) : ∀ (W : List (T ℕ)) (S : Finset (T ℕ)), Cov S W →
    ∃ S' : Finset (T ℕ), S'.card ≤ S.card + gs.length ∧ Cov S' (wiresT gs W) := by
  induction gs with
  | nil => intro W S h; exact ⟨S, by simp, h⟩
  | cons g gs ih =>
    intro W S h
    have hc : Cov (insert (gateT W g) S) (W ++ [gateT W g]) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (h t ht).trans (Finset.subset_insert _ _)
      · rw [List.mem_singleton.mp ht]; exact gateT_gates h g
    obtain ⟨S', hS', hcov⟩ := ih (W ++ [gateT W g]) _ hc
    refine ⟨S', ?_, hcov⟩
    have := Finset.card_insert_le (gateT W g) S
    simp only [List.length_cons]
    omega

def Low (m : ℕ) (W : List (T ℕ)) : Prop := ∀ t ∈ W, ∀ i ∈ T.leaves t, i < m

theorem low_getD {m : ℕ} {W : List (T ℕ)} (h : Low m W) (a : ℕ) :
    ∀ i ∈ T.leaves (W.getD a (T.const false)), i < m := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [T.leaves]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateT_low {m : ℕ} {W : List (T ℕ)} (h : Low m W) (g : Gate) :
    ∀ i ∈ T.leaves (gateT W g), i < m := by
  obtain ⟨op, ins⟩ := g
  have h0 := low_getD h
  unfold gateT
  split
  all_goals first
    | (simp [T.leaves]; done)
    | exact h0 _
    | (simp only [T.leaves]
       first
         | exact h0 _
         | (intro i hi
            rcases Finset.mem_union.mp hi with hi | hi
            · exact h0 _ i hi
            · exact h0 _ i hi))

theorem wiresT_low {m : ℕ} (gs : List Gate) : ∀ W : List (T ℕ), Low m W → Low m (wiresT gs W) := by
  induction gs with
  | nil => intro W h; exact h
  | cons g gs ih =>
    intro W h
    apply ih
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h t ht
    · rw [List.mem_singleton.mp ht]; exact gateT_low h g

theorem conv (m : ℕ) (C : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ t : T ℕ, t.size ≤ C.size ∧ (∀ i ∈ t.leaves, i < m) ∧
      ∀ x : List Bool, x.length = m → t.eval (fun i => x.getD i false) = C.eval x := by
  refine ⟨toT m C, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, hcov⟩ := wiresT_cov C.gates ((List.range m).map T.leaf) ∅ (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      simp [T.gates])
    have := Finset.card_le_card (cov_getD hcov C.output)
    simp only [Finset.card_empty, zero_add] at hS
    exact this.trans hS
  · have hl : Low m (wiresT C.gates ((List.range m).map T.leaf)) := by
      apply wiresT_low
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      simpa [T.leaves] using hi
    exact low_getD hl C.output
  · intro x hx
    have h0 : ((List.range m).map T.leaf).map (T.eval fun i => x.getD i false) = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i h1 h2
        simp [T.eval, h2]
    have := wiresT_eval (fun i => x.getD i false) C.gates hF ((List.range m).map T.leaf)
    rw [h0] at this
    unfold toT Circuit.eval Circuit.wires
    rw [← this, getD_map_eval]

def toFin (m : ℕ) : T ℕ → T (Fin m)
  | T.leaf i => if h : i < m then T.leaf ⟨i, h⟩ else T.const false
  | T.const b => T.const b
  | T.not a => T.not (toFin m a)
  | T.bin o a b => T.bin o (toFin m a) (toFin m b)

theorem toFin_gates (m : ℕ) (t : T ℕ) : T.gates (toFin m t) ⊆ (T.gates t).image (toFin m) := by
  induction t with
  | leaf i => simp only [toFin]; split_ifs <;> simp [T.gates]
  | const b => simp [toFin, T.gates]
  | not a ih =>
    simp only [toFin, T.gates, Finset.image_insert]
    exact Finset.insert_subset_insert _ ih
  | bin o a b iha ihb =>
    simp only [toFin, T.gates, Finset.image_insert, Finset.image_union]
    exact Finset.insert_subset_insert _ (Finset.union_subset_union iha ihb)

theorem toFin_size (m : ℕ) (t : T ℕ) : (toFin m t).size ≤ t.size :=
  (Finset.card_le_card (toFin_gates m t)).trans Finset.card_image_le

theorem toFin_eval (m : ℕ) (x : Fin m → Bool) (t : T ℕ) :
    (toFin m t).eval x = t.eval (fun i => (List.ofFn x).getD i false) := by
  induction t with
  | leaf i =>
    simp only [toFin]
    split_ifs with h
    · simp [T.eval, h]
    · simp [T.eval, h]
  | const b => rfl
  | not a ih => simp [toFin, T.eval, ih]
  | bin o a b iha ihb => simp [toFin, T.eval, iha, ihb]

def Sz {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ t : T (Fin m), t.size ≤ s ∧ ∀ x, t.eval x = f x

theorem K1 : ∀ (m : ℕ) (C : Circuit), PEqualNP.MetaComplexity.FanInTwo C →
    Sz (fun x : Fin m → Bool => C.eval (List.ofFn x)) C.size := by
  intro m C hF
  obtain ⟨t, hs, -, he⟩ := conv m C hF
  refine ⟨toFin m t, (toFin_size m t).trans hs, ?_⟩
  intro x
  rw [toFin_eval]
  exact he (List.ofFn x) (by simp)

theorem K2 : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ), Sz f s →
    ∃ D : Finset (Fin m), D.card ≤ s + 1 ∧
      ∀ x y : Fin m → Bool, (∀ i ∈ D, x i = y i) → f x = f y := by
  rintro m f s ⟨t, hs, he⟩
  refine ⟨T.leaves t, ?_, ?_⟩
  · have := T.leaves_le t
    omega
  · intro x y h
    rw [← he x, ← he y]
    exact T.eval_congr t x y h

theorem K3 : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ), Sz f s →
    (∃ c : Bool, ∀ x, f x = c) ∨
    (∃ a : Fin m, ∀ x, f x = x a) ∨
    (1 ≤ s ∧ ∃ (a : Fin m) (c : Bool), ∀ x, x a = false → f x = c) ∨
    (2 ≤ s ∧ ∃ (a : Fin m) (f' : (Fin m → Bool) → Bool), Sz f' (s - 2) ∧
      ∀ x, x a = false → f' x = f x) ∨
    (1 ≤ s ∧ ∃ (a b : Fin m) (f' : (Fin m → Bool) → Bool), a ≠ b ∧ Sz f' (s - 1) ∧
      ∀ x, f x = f' (Function.update (Function.update x a (x a || x b)) b false)) := by
  rintro m f s ⟨t0, hs0, he0⟩

  obtain ⟨t, hn, hs, he⟩ : ∃ t : T (Fin m), T.Norm t ∧ t.size ≤ s ∧ ∀ x, t.eval x = f x :=
    ⟨T.simp t0, T.norm_simp t0, (T.size_simp t0).trans hs0, fun x => (T.eval_simp x t0).trans (he0 x)⟩

  have stepC : ∀ a : Fin m, (T.kill a t).size + 2 ≤ t.size →
      2 ≤ s ∧ ∃ (a : Fin m) (f' : (Fin m → Bool) → Bool), Sz f' (s - 2) ∧
        ∀ x, x a = false → f' x = f x := by
    intro a h
    refine ⟨by omega, a, fun x => (T.kill a t).eval x, ⟨T.kill a t, by omega, fun x => rfl⟩, ?_⟩
    intro x hx
    rw [← he x]
    exact (T.kill_spec t a).2.2 x hx
  by_cases h0 : T.gates t = ∅
  · rcases T.gates_eq_empty t h0 with ⟨a, ha⟩ | ⟨c, hc⟩
    · exact Or.inr (Or.inl ⟨a, fun x => by rw [← he x, ha]; rfl⟩)
    · exact Or.inl ⟨c, fun x => by rw [← he x, hc]; rfl⟩
  have hpos : 0 < t.size := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨g, hg, hshape⟩ := T.exists_bottom t hn hpos
  by_cases hroot : g = t
  ·
    rcases hshape with ⟨a, hga⟩ | ⟨o, i, j, hij, hgb⟩
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, a, true, ?_⟩))
      intro x hx
      rw [← he x, ← hroot, hga]
      simp [T.eval, hx]
    · cases o with
      | true =>
        refine Or.inr (Or.inr (Or.inl ⟨by omega, i, false, ?_⟩))
        intro x hx
        rw [← he x, ← hroot, hgb]
        simp [T.eval, hx]
      | false =>
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, i, j, fun x => x i, hij,
          ⟨T.leaf i, by simp [T.size, T.gates], fun x => rfl⟩, ?_⟩)))
        intro x
        rw [← he x, ← hroot, hgb]
        simp [T.eval, Function.update_of_ne hij]
  · rcases hshape with ⟨a, hga⟩ | ⟨o, i, j, hij, hgb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (stepC a (T.kill_and_not t a g hg hroot (Or.inl hga))))))
    · cases o with
      | true =>
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (stepC i (T.kill_and_not t i g hg hroot (Or.inr ⟨T.leaf j, Or.inl hgb⟩))))))
      | false =>

        have two : ∀ (a : Fin m) (p : T (Fin m)), p ∈ T.gates t → p ≠ g → T.leaf a ∈ T.children p →
            T.leaf a ∈ T.children g → (T.kill a t).size + 2 ≤ t.size := by
          intro a p hp hpg hcp hcg
          have h1 := T.kill_readers t a
          have h2 : ({g, p} : Finset (T (Fin m))) ⊆ T.readers t a := by
            intro x hx
            rcases Finset.mem_insert.mp hx with h | h
            · rw [h]; exact Finset.mem_filter.mpr ⟨hg, hcg⟩
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hp, hcp⟩
          have h3 := Finset.card_le_card h2
          rw [Finset.card_pair (fun h => hpg h.symm)] at h3
          omega
        by_cases hi : ∃ p ∈ T.gates t, p ≠ g ∧ T.leaf i ∈ T.children p
        · obtain ⟨p, hp, hpg, hcp⟩ := hi
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (stepC i (two i p hp hpg hcp (by rw [hgb]; simp [T.children]))))))
        by_cases hj : ∃ p ∈ T.gates t, p ≠ g ∧ T.leaf j ∈ T.children p
        · obtain ⟨p, hp, hpg, hcp⟩ := hj
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (stepC j (two j p hp hpg hcp (by rw [hgb]; simp [T.children]))))))

        have hsz := T.size_repl t g (T.leaf i) hg (by simp [T.gates])
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, i, j,
          fun x => (T.repl g (T.leaf i) t).eval x, hij,
          ⟨T.repl g (T.leaf i) t, by omega, fun x => rfl⟩, ?_⟩)))
        intro x
        have hyi : Function.update (Function.update x i (x i || x j)) j false i = (x i || x j) := by
          rw [Function.update_of_ne hij, Function.update_self]
        have hyj : Function.update (Function.update x i (x i || x j)) j false j = false :=
          Function.update_self _ _ _
        have hrep : (T.repl g (T.leaf i) t).eval
            (Function.update (Function.update x i (x i || x j)) j false) =
            t.eval (Function.update (Function.update x i (x i || x j)) j false) :=
          T.eval_repl g (T.leaf i) _ (by rw [hgb]; simp [T.eval, hyi]) t
        show f x = (T.repl g (T.leaf i) t).eval
          (Function.update (Function.update x i (x i || x j)) j false)
        rw [hrep, ← he x]
        subst hgb
        apply T.or_only t i j hg
        · intro p hp hc
          by_contra hne
          exact hi ⟨p, hp, hne, hc⟩
        · intro p hp hc
          by_contra hne
          exact hj ⟨p, hp, hne, hc⟩
        · intro k hki hkj
          rw [Function.update_of_ne hkj, Function.update_of_ne hki]
        · rw [hyi, hyj]; simp
end F2Elim

namespace Fl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def X {m n : ℕ} (ρ σ : Fin n → Fin m) (u j : Fin n) : Fin m → Bool :=
  fun w => decide (w = ρ u) || decide (w = σ j)

def Dist {n : ℕ} (A : Fin n → Fin n → Bool) (R S : Finset (Fin n)) (e : ℕ) : Prop :=
  (∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → e ≤ (S.filter fun j => A u j ≠ A u' j).card) ∧
  (∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → e ≤ (R.filter fun u => A u j ≠ A u j').card)

def Solves {m n : ℕ} (A : Fin n → Fin n → Bool) (R S : Finset (Fin n)) (ρ σ : Fin n → Fin m)
    (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ u ∈ R, ∀ j ∈ S, f (X ρ σ u j) = A u j

def live {m n : ℕ} (R S : Finset (Fin n)) (ρ σ : Fin n → Fin m) : Finset (Fin m) :=
  R.image ρ ∪ S.image σ

theorem Dist.mono {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e e' : ℕ}
    (h : Dist A R S e) (he : e' ≤ e) : Dist A R S e' :=
  ⟨fun u hu u' hu' hne => le_trans he (h.1 u hu u' hu' hne),
   fun j hj j' hj' hne => le_trans he (h.2 j hj j' hj' hne)⟩

theorem Dist.swap {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (h : Dist A R S e) : Dist (fun j u => A u j) S R e := ⟨h.2, h.1⟩

theorem Dist.row_sep {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (h : Dist A R S e) (he : 1 ≤ e) {u u' : Fin n} (hu : u ∈ R) (hu' : u' ∈ R) (hne : u ≠ u') :
    ∃ j ∈ S, A u j ≠ A u' j := by
  have h1 := h.1 u hu u' hu' hne
  have hpos : 0 < (S.filter fun j => A u j ≠ A u' j).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hj
  exact ⟨j, hj.1, hj.2⟩

theorem Dist.col_sep {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (h : Dist A R S e) (he : 1 ≤ e) {j j' : Fin n} (hj : j ∈ S) (hj' : j' ∈ S) (hne : j ≠ j') :
    ∃ u ∈ R, A u j ≠ A u j' :=
  h.swap.row_sep he hj hj' hne

theorem Dist.two_cols {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (h : Dist A R S e) (he : 2 ≤ e) (hR : 2 ≤ R.card) :
    ∃ j ∈ S, ∃ j' ∈ S, j ≠ j' ∧ ∃ u ∈ R, ∃ u' ∈ R, u ≠ u' ∧ A u j ≠ A u' j ∧ A u j' ≠ A u' j' := by
  obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have h1 := h.1 u hu u' hu' hne
  obtain ⟨j, hj, j', hj', hjne⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (S.filter fun j => A u j ≠ A u' j).card)
  rw [Finset.mem_filter] at hj hj'
  exact ⟨j, hj.1, j', hj'.1, hjne, u, hu, u', hu', hne, hj.2, hj'.2⟩

theorem Dist.le_cardS {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (h : Dist A R S e) (hR : 2 ≤ R.card) : e ≤ S.card := by
  obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  exact le_trans (h.1 u hu u' hu' hne) (Finset.card_le_card (Finset.filter_subset _ _))

theorem Dist.le_cardR {n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (h : Dist A R S e) (he : 2 ≤ e) (hR : 2 ≤ R.card) : e ≤ R.card := by
  have hS : 2 ≤ S.card := le_trans he (h.le_cardS hR)
  exact h.swap.le_cardS hS

theorem card_filter_eq_le_one {m n : ℕ} (σ : Fin n → Fin m) (S : Finset (Fin n))
    (hσ : Set.InjOn σ S) (a : Fin m) : (S.filter fun j => σ j = a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  exact hσ hx.1 hy.1 (hx.2.trans hy.2.symm)

theorem card_filter_zero {m n : ℕ} (σ : Fin n → Fin m) (S : Finset (Fin n))
    (hσ : Set.InjOn σ S) (a : Fin m) (P : Fin n → Prop) [DecidablePred P] :
    (S.filter P).card ≤ ((S.filter fun j => σ j ≠ a).filter P).card + 1 := by
  have hsub : S.filter P ⊆ ((S.filter fun j => σ j ≠ a).filter P) ∪ (S.filter fun j => σ j = a) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hja : σ j = a
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj.1, hja⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj.1, hja⟩, hj.2⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((S.filter fun j => σ j ≠ a).filter P) (S.filter fun j => σ j = a)
  have h3 := card_filter_eq_le_one σ S hσ a
  omega

theorem card_zero {m n : ℕ} (σ : Fin n → Fin m) (S : Finset (Fin n))
    (hσ : Set.InjOn σ S) (a : Fin m) : S.card ≤ (S.filter fun j => σ j ≠ a).card + 1 := by
  have h := card_filter_zero σ S hσ a (fun _ => True)
  simpa using h

theorem zero_dist {m n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (ρ σ : Fin n → Fin m) (hρ : Set.InjOn ρ R) (hσ : Set.InjOn σ S) (a : Fin m)
    (h : Dist A R S e) :
    Dist A (R.filter fun u => ρ u ≠ a) (S.filter fun j => σ j ≠ a) (e - 1) := by
  constructor
  · intro u hu u' hu' hne
    rw [Finset.mem_filter] at hu hu'
    have h1 := h.1 u hu.1 u' hu'.1 hne
    have h2 := card_filter_zero σ S hσ a (fun j => A u j ≠ A u' j)
    omega
  · intro j hj j' hj' hne
    rw [Finset.mem_filter] at hj hj'
    have h1 := h.2 j hj.1 j' hj'.1 hne
    have h2 := card_filter_zero ρ R hρ a (fun u => A u j ≠ A u j')
    omega

theorem zero_solves {m n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)}
    (ρ σ : Fin n → Fin m) (a : Fin m) (f f' : (Fin m → Bool) → Bool)
    (h : Solves A R S ρ σ f) (hf : ∀ x, x a = false → f' x = f x) :
    Solves A (R.filter fun u => ρ u ≠ a) (S.filter fun j => σ j ≠ a) ρ σ f' := by
  intro u hu j hj
  rw [Finset.mem_filter] at hu hj
  rw [hf, h u hu.1 j hj.1]
  have h1 : a ≠ ρ u := fun h => hu.2 h.symm
  have h2 : a ≠ σ j := fun h => hj.2 h.symm
  simp [X, h1, h2]

theorem zero_live {m n : ℕ} (R S : Finset (Fin n)) (ρ σ : Fin n → Fin m) (a : Fin m) :
    (live R S ρ σ).card ≤
      (live (R.filter fun u => ρ u ≠ a) (S.filter fun j => σ j ≠ a) ρ σ).card + 1 := by
  have hsub : live R S ρ σ ⊆
      insert a (live (R.filter fun u => ρ u ≠ a) (S.filter fun j => σ j ≠ a) ρ σ) := by
    intro w hw
    by_cases hwa : w = a
    · exact hwa ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      unfold live at hw ⊢
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hwa⟩, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hwa⟩, rfl⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le a
    (live (R.filter fun u => ρ u ≠ a) (S.filter fun j => σ j ≠ a) ρ σ)
  omega

def mrg {m n : ℕ} (a b : Fin m) (ρ : Fin n → Fin m) : Fin n → Fin m :=
  fun u => if ρ u = b then a else ρ u

theorem mrg_dec {m : ℕ} (a b z : Fin m) (hab : a ≠ b) :
    decide (a = if z = b then a else z) = (decide (a = z) || decide (b = z)) := by
  by_cases h : z = b
  · subst h; simp [hab]
  · have h' : ¬ b = z := fun h' => h h'.symm
    simp [h, h']

theorem mrg_dec_ne {m : ℕ} (a b z w : Fin m) (hwa : w ≠ a) (hwb : w ≠ b) :
    decide (w = if z = b then a else z) = decide (w = z) := by
  by_cases h : z = b
  · subst h; simp [hwa, hwb]
  · simp [h]

theorem mrg_ne {m : ℕ} (a b z : Fin m) (hab : a ≠ b) : b ≠ (if z = b then a else z) := by
  split_ifs with h
  · exact fun h' => hab h'.symm
  · exact fun h' => h h'.symm

theorem merge_X {m n : ℕ} (ρ σ : Fin n → Fin m) (a b : Fin m) (hab : a ≠ b) (u j : Fin n) :
    X (mrg a b ρ) (mrg a b σ) u j =
      Function.update (Function.update (X ρ σ u j) a (X ρ σ u j a || X ρ σ u j b)) b false := by
  funext w
  by_cases hwb : w = b
  · subst hwb
    rw [Function.update_self]
    unfold X mrg
    simp [mrg_ne a w (ρ u) hab, mrg_ne a w (σ j) hab]
  · by_cases hwa : w = a
    · subst hwa
      rw [Function.update_of_ne hwb, Function.update_self]
      unfold X mrg
      rw [mrg_dec w b (ρ u) hab, mrg_dec w b (σ j) hab]
      cases decide (w = ρ u) <;> cases decide (w = σ j) <;> cases decide (b = ρ u) <;>
        cases decide (b = σ j) <;> rfl
    · rw [Function.update_of_ne hwb, Function.update_of_ne hwa]
      unfold X mrg
      rw [mrg_dec_ne a b (ρ u) w hwa hwb, mrg_dec_ne a b (σ j) w hwa hwb]

theorem lemma_M {m n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)}
    (ρ σ : Fin n → Fin m) (a b : Fin m) (f f' : (Fin m → Bool) → Bool)
    (hd : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → ∃ j ∈ S, A u j ≠ A u' j)
    (hs : Solves A R S ρ σ f) (hab : a ≠ b)
    (hf : ∀ x, f x = f' (Function.update (Function.update x a (x a || x b)) b false))
    (u u' : Fin n) (hu : u ∈ R) (hu' : u' ∈ R) (hua : ρ u = a) (hub : ρ u' = b) : False := by
  have hne : u ≠ u' := by
    intro h; subst h; exact hab (hua.symm.trans hub)
  obtain ⟨j, hj, hA⟩ := hd u hu u' hu' hne
  apply hA
  rw [← hs u hu j hj, ← hs u' hu' j hj, hf, hf]
  congr 1
  funext w
  by_cases hwb : w = b
  · subst hwb; simp
  · by_cases hwa : w = a
    · subst hwa
      rw [Function.update_of_ne hwb, Function.update_of_ne hwb, Function.update_self,
        Function.update_self]
      simp [X, hua, hub]
    · rw [Function.update_of_ne hwb, Function.update_of_ne hwb, Function.update_of_ne hwa,
        Function.update_of_ne hwa]
      simp [X, hua, hub, hwa, hwb]

theorem merge_inj {m n : ℕ} {R : Finset (Fin n)} (ρ : Fin n → Fin m) (a b : Fin m)
    (hρ : Set.InjOn ρ R) (hno : ∀ u ∈ R, ∀ u' ∈ R, ρ u = a → ρ u' = b → False) :
    Set.InjOn (mrg a b ρ) R := by
  intro u hu u' hu' h
  unfold mrg at h
  have hu1 : u ∈ R := hu
  have hu1' : u' ∈ R := hu'
  split_ifs at h with h1 h2 h2
  · exact hρ hu hu' (h1.trans h2.symm)
  · exact (hno u' hu1' u hu1 h.symm h1).elim
  · exact (hno u hu1 u' hu1' h h2).elim
  · exact hρ hu hu' h

theorem merge_live {m n : ℕ} (R S : Finset (Fin n)) (ρ σ : Fin n → Fin m) (a b : Fin m) :
    (live R S ρ σ).card ≤ (live R S (mrg a b ρ) (mrg a b σ)).card + 1 := by
  have hsub : live R S ρ σ ⊆ insert b (live R S (mrg a b ρ) (mrg a b σ)) := by
    intro w hw
    by_cases hwb : w = b
    · exact hwb ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      unfold live at hw ⊢
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, by simp [mrg, hwb]⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, by simp [mrg, hwb]⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le b (live R S (mrg a b ρ) (mrg a b σ))
  omega

theorem X_agree_row {m n : ℕ} (ρ σ : Fin n → Fin m) (D : Finset (Fin m)) (u u' j : Fin n)
    (hu : ρ u ∉ D) (hu' : ρ u' ∉ D) : ∀ i ∈ D, X ρ σ u j i = X ρ σ u' j i := by
  intro i hi
  have h1 : i ≠ ρ u := fun h => hu (h ▸ hi)
  have h2 : i ≠ ρ u' := fun h => hu' (h ▸ hi)
  simp [X, h1, h2]

theorem X_agree_col {m n : ℕ} (ρ σ : Fin n → Fin m) (D : Finset (Fin m)) (u j j' : Fin n)
    (hj : σ j ∉ D) (hj' : σ j' ∉ D) : ∀ i ∈ D, X ρ σ u j i = X ρ σ u j' i := by
  intro i hi
  have h1 : i ≠ σ j := fun h => hj (h ▸ hi)
  have h2 : i ≠ σ j' := fun h => hj' (h ▸ hi)
  simp [X, h1, h2]

theorem base {m n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)}
    (ρ σ : Fin n → Fin m) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hd : Dist A R S 1) (hs : Solves A R S ρ σ f)
    (hK2 : ∃ D : Finset (Fin m), D.card ≤ s + 1 ∧
      ∀ x y : Fin m → Bool, (∀ i ∈ D, x i = y i) → f x = f y) :
    (live R S ρ σ).card ≤ s + 3 := by
  obtain ⟨D, hD, hdep⟩ := hK2
  have hR : ((R.image ρ) \ D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rw [Finset.mem_sdiff, Finset.mem_image] at hx hy
    obtain ⟨⟨u, hu, rfl⟩, hxD⟩ := hx
    obtain ⟨⟨u', hu', rfl⟩, hyD⟩ := hy
    by_contra hne
    have hne' : u ≠ u' := fun h => hne (h ▸ rfl)
    obtain ⟨j, hj, hA⟩ := hd.row_sep le_rfl hu hu' hne'
    apply hA
    rw [← hs u hu j hj, ← hs u' hu' j hj]
    exact hdep _ _ (X_agree_row ρ σ D u u' j hxD hyD)
  have hS : ((S.image σ) \ D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rw [Finset.mem_sdiff, Finset.mem_image] at hx hy
    obtain ⟨⟨j, hj, rfl⟩, hxD⟩ := hx
    obtain ⟨⟨j', hj', rfl⟩, hyD⟩ := hy
    by_contra hne
    have hne' : j ≠ j' := fun h => hne (h ▸ rfl)
    obtain ⟨u, hu, hA⟩ := hd.col_sep le_rfl hj hj' hne'
    apply hA
    rw [← hs u hu j hj, ← hs u hu j' hj']
    exact hdep _ _ (X_agree_col ρ σ D u j j' hxD hyD)
  have hsub : live R S ρ σ ⊆ D ∪ ((R.image ρ) \ D) ∪ ((S.image σ) \ D) := by
    intro w hw
    unfold live at hw
    by_cases hwD : w ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwD)
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwD⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwD⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D ∪ ((R.image ρ) \ D)) ((S.image σ) \ D)
  have h3 := Finset.card_union_le D ((R.image ρ) \ D)
  omega

theorem lemma_Z {m n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)}
    (ρ σ : Fin n → Fin m) (f : (Fin m → Bool) → Bool) (a : Fin m)
    (hd : Dist A R S 2) (hR : 2 ≤ R.card) (hs : Solves A R S ρ σ f)
    (hf : ∀ x, f x = x a) : False := by
  obtain ⟨j, hj, j', hj', hjne, u, hu, u', hu', -, h1, h2⟩ := hd.two_cols le_rfl hR
  have hja : a ≠ σ j := by
    intro h
    apply h1
    rw [← hs u hu j hj, ← hs u' hu' j hj, hf, hf]
    simp [X, h]
  have hja' : a ≠ σ j' := by
    intro h
    apply h2
    rw [← hs u hu j' hj', ← hs u' hu' j' hj', hf, hf]
    simp [X, h]
  obtain ⟨v, hv, hA⟩ := hd.col_sep (by norm_num) hj hj' hjne
  apply hA
  rw [← hs v hv j hj, ← hs v hv j' hj', hf, hf]
  simp [X, hja, hja']

theorem lemma_S {m n : ℕ} {A : Fin n → Fin n → Bool} {R S : Finset (Fin n)} {e : ℕ}
    (ρ σ : Fin n → Fin m) (hρ : Set.InjOn ρ R) (hσ : Set.InjOn σ S)
    (f : (Fin m → Bool) → Bool) (a : Fin m) (c : Bool)
    (hd : Dist A R S e) (he : 2 ≤ e) (hR : 2 ≤ R.card) (hs : Solves A R S ρ σ f)
    (hf : ∀ x, x a = false → f x = c) : (live R S ρ σ).card + e ≤ 5 := by
  have hd' := zero_dist ρ σ hρ hσ a hd
  have hs' := zero_solves ρ σ a f f hs (fun _ _ => rfl)
  have hconst : ∀ u ∈ (R.filter fun u => ρ u ≠ a), ∀ j ∈ (S.filter fun j => σ j ≠ a), A u j = c := by
    intro u hu j hj
    rw [← hs' u hu j hj]
    rw [Finset.mem_filter] at hu hj
    apply hf
    have h1 : a ≠ ρ u := fun h => hu.2 h.symm
    have h2 : a ≠ σ j := fun h => hj.2 h.symm
    simp [X, h1, h2]
  have hR' : (R.filter fun u => ρ u ≠ a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu u' hu'
    by_contra hne
    obtain ⟨j, hj, hA⟩ := hd'.row_sep (by omega) hu hu' hne
    exact hA ((hconst u hu j hj).trans (hconst u' hu' j hj).symm)
  have hS' : (S.filter fun j => σ j ≠ a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj j' hj'
    by_contra hne
    obtain ⟨u, hu, hA⟩ := hd'.col_sep (by omega) hj hj' hne
    exact hA ((hconst u hu j hj).trans (hconst u hu j' hj').symm)
  have hl := zero_live R S ρ σ a
  have hl' : (live (R.filter fun u => ρ u ≠ a) (S.filter fun j => σ j ≠ a) ρ σ).card ≤ 2 := by
    unfold live
    have h1 := Finset.card_union_le ((R.filter fun u => ρ u ≠ a).image ρ)
      ((S.filter fun j => σ j ≠ a).image σ)
    have h2 := Finset.card_image_le (s := R.filter fun u => ρ u ≠ a) (f := ρ)
    have h3 := Finset.card_image_le (s := S.filter fun j => σ j ≠ a) (f := σ)
    omega
  have he2 := hd.le_cardS hR
  have hS2 := card_zero σ S hσ a
  omega

theorem main {m n : ℕ} (A : Fin n → Fin n → Bool) :
    ∀ e : ℕ, 1 ≤ e → ∀ (s : ℕ) (f : (Fin m → Bool) → Bool) (R S : Finset (Fin n))
      (ρ σ : Fin n → Fin m), Set.InjOn ρ R → Set.InjOn σ S → Dist A R S e →
      (2 ≤ e → 2 ≤ R.card) → F2Elim.Sz f s → Solves A R S ρ σ f →
      (live R S ρ σ).card + e ≤ s + 4 := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    intro s f R S ρ σ _ _ hd _ hsz hs
    have := base ρ σ f s hd hs (F2Elim.K2 m f s hsz)
    omega
  | succ e he ih =>
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro f R S ρ σ hρ hσ hd hR2 hsz hs
      have hR : 2 ≤ R.card := hR2 (by omega)
      rcases F2Elim.K3 m f s hsz with ⟨c, hc⟩ | ⟨a, ha⟩ | ⟨hs1, a, c, hc⟩ | ⟨hs2, a, f', hsz', hf'⟩ |
          ⟨hs1, a, b, f', hab, hsz', hf'⟩
      · exfalso
        obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        obtain ⟨j, hj, hA⟩ := hd.row_sep (by omega) hu hu' hne
        apply hA
        rw [← hs u hu j hj, ← hs u' hu' j hj, hc, hc]
      · exact (lemma_Z ρ σ f a (hd.mono (by omega)) hR hs ha).elim
      · have := lemma_S ρ σ hρ hσ f a c hd (by omega) hR hs hc
        omega
      · have hd' := zero_dist ρ σ hρ hσ a hd
        have hs' := zero_solves ρ σ a f f' hs hf'
        have hl := zero_live R S ρ σ a
        have hρ' : Set.InjOn ρ ↑(R.filter fun u => ρ u ≠ a) :=
          hρ.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
        have hσ' : Set.InjOn σ ↑(S.filter fun j => σ j ≠ a) :=
          hσ.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
        have hcard : 2 ≤ e → 2 ≤ (R.filter fun u => ρ u ≠ a).card := by
          intro he2
          have h1 := hd.le_cardR (by omega) hR
          have h2 := card_zero ρ R hρ a
          omega
        have := ih (s - 2) f' _ _ ρ σ hρ' hσ' (by simpa using hd') hcard hsz' hs'
        omega
      · have hrow : ∀ u ∈ R, ∀ u' ∈ R, ρ u = a → ρ u' = b → False := fun u hu u' hu' h1 h2 =>
          lemma_M ρ σ a b f f' (fun u hu u' hu' hne => hd.row_sep (by omega) hu hu' hne)
            hs hab hf' u u' hu hu' h1 h2
        have hcol : ∀ j ∈ S, ∀ j' ∈ S, σ j = a → σ j' = b → False := by
          intro j hj j' hj' h1 h2
          have hs_sw : Solves (fun j u => A u j) S R σ ρ f := by
            intro j hj u hu
            have := hs u hu j hj
            have hX : X σ ρ j u = X ρ σ u j := by
              funext w; simp [X, Bool.or_comm]
            rw [hX]; exact this
          exact lemma_M σ ρ a b f f'
            (fun j hj j' hj' hne => hd.col_sep (by omega) hj hj' hne)
            hs_sw hab hf' j j' hj hj' h1 h2
        have hρ' := merge_inj ρ a b hρ hrow
        have hσ' := merge_inj σ a b hσ hcol
        have hs' : Solves A R S (mrg a b ρ) (mrg a b σ) f' := by
          intro u hu j hj
          rw [merge_X ρ σ a b hab u j, ← hf', hs u hu j hj]
        have hl := merge_live R S ρ σ a b
        have := ihs (s - 1) (by omega) f' R S _ _ hρ' hσ' hd hR2 hsz' hs'
        omega

theorem X_oneEach {n : ℕ} (u j : Fin n) :
    List.ofFn (X (Fin.castAdd n) (Fin.natAdd n) u j) = oneEach u j := by
  unfold oneEach
  rw [← List.ofFn_fin_append]
  congr 1
  funext w
  refine Fin.addCases (fun i => ?_) (fun i => ?_) w
  · simp [X, Fin.append_left, Fin.ext_iff]
    omega
  · rw [Fin.append_right]
    have h : ¬ (i.val + n = u.val) := by omega
    simp [X, Fin.ext_iff, h]

theorem floor : ∀ (n d : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
    2 ≤ n → 1 ≤ d →
    (∀ u u' : Fin n, u ≠ u' → d ≤ (Finset.univ.filter (fun j : Fin n => A u j ≠ A u' j)).card) →
    (∀ j j' : Fin n, j ≠ j' → d ≤ (Finset.univ.filter (fun u : Fin n => A u j ≠ A u j')).card) →
    PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 2 * n + d ≤ C.size + 4 := by
  intro n d A C hn hd hrow hcol hfan hrep
  have hsz := F2Elim.K1 (n + n) C hfan
  have hD : Dist A Finset.univ Finset.univ d :=
    ⟨fun u _ u' _ hne => hrow u u' hne, fun j _ j' _ hne => hcol j j' hne⟩
  have hsol : Solves A Finset.univ Finset.univ (Fin.castAdd n) (Fin.natAdd n)
      (fun x : Fin (n + n) → Bool => C.eval (List.ofFn x)) := by
    intro u _ j _
    show C.eval (List.ofFn (X (Fin.castAdd n) (Fin.natAdd n) u j)) = A u j
    rw [X_oneEach]; exact hrep u j
  have hinj1 : Set.InjOn (Fin.castAdd n : Fin n → Fin (n + n)) ↑(Finset.univ : Finset (Fin n)) :=
    fun x _ y _ h => Fin.castAdd_injective n n h
  have hinj2 : Set.InjOn (Fin.natAdd n : Fin n → Fin (n + n)) ↑(Finset.univ : Finset (Fin n)) :=
    fun x _ y _ h => Fin.natAdd_injective n n h
  have hm := main A d hd C.size _ Finset.univ Finset.univ _ _ hinj1 hinj2 hD
    (fun _ => by simpa using hn) hsz hsol
  have hlive : live (Finset.univ : Finset (Fin n)) Finset.univ (Fin.castAdd n) (Fin.natAdd n)
      = (Finset.univ : Finset (Fin (n + n))) := by
    apply Finset.eq_univ_of_forall
    intro w
    unfold live
    refine Fin.addCases (fun i => ?_) (fun i => ?_) w
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [hlive, Finset.card_univ, Fintype.card_fin] at hm
  omega
end Fl

namespace Ip
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ipG (k : ℕ) (u j : Fin (2 ^ k)) : Bool :=
  (((Finset.univ : Finset (Fin k)).filter (fun i => u.val.testBit i.val) ∩
    (Finset.univ : Finset (Fin k)).filter (fun i => j.val.testBit i.val)).card % 2 == 1)

def flip (k : ℕ) (i : Fin k) (j : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨j.val ^^^ 2 ^ i.val, Nat.xor_lt_two_pow j.isLt (Nat.pow_lt_pow_right (by norm_num) i.isLt)⟩

theorem flip_flip (k : ℕ) (i : Fin k) (j : Fin (2 ^ k)) : flip k i (flip k i j) = j := by
  apply Fin.ext
  simp [flip, Nat.xor_assoc]

theorem flip_testBit (k : ℕ) (i : Fin k) (j : Fin (2 ^ k)) (l : ℕ) :
    (flip k i j).val.testBit l = (j.val.testBit l != decide (i.val = l)) := by
  simp [flip, Nat.testBit_xor, Nat.testBit_two_pow]

theorem parity_succ (c : ℕ) : ((c + 1) % 2 == 1) = !(c % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have : (c + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (c + 1) % 2 = 0 := by omega
    simp [h, this]

theorem ipG_flip (k : ℕ) (i : Fin k) (v j : Fin (2 ^ k)) :
    ipG k v (flip k i j) = (ipG k v j != v.val.testBit i.val) := by
  unfold ipG
  by_cases hv : v.val.testBit i.val = true
  · rw [hv]
    by_cases hj : j.val.testBit i.val = true
    · have hmem : i ∈ (Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
          (Finset.univ : Finset (Fin k)).filter (fun l => j.val.testBit l.val) := by
        simp [hv, hj]
      have heq : (Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
          (Finset.univ : Finset (Fin k)).filter (fun l => (flip k i j).val.testBit l.val) =
          ((Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
          (Finset.univ : Finset (Fin k)).filter (fun l => j.val.testBit l.val)).erase i := by
        ext l
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, flip_testBit]
        by_cases hl : i = l
        · subst hl; simp [hj]
        · have hl' : ¬ (i.val = l.val) := fun h => hl (Fin.ext h)
          have hl2 : l ≠ i := fun h => hl h.symm
          simp [hl', hl2]
      rw [heq]
      have hc := Finset.card_erase_add_one hmem
      rw [← hc, parity_succ]
      simp
    · have hj' : j.val.testBit i.val = false := by simpa using hj
      have hnmem : i ∉ (Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
          (Finset.univ : Finset (Fin k)).filter (fun l => j.val.testBit l.val) := by
        simp [hj']
      have heq : (Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
          (Finset.univ : Finset (Fin k)).filter (fun l => (flip k i j).val.testBit l.val) =
          insert i ((Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
          (Finset.univ : Finset (Fin k)).filter (fun l => j.val.testBit l.val)) := by
        ext l
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, flip_testBit]
        by_cases hl : i = l
        · subst hl; simp [hj', hv]
        · have hl' : ¬ (i.val = l.val) := fun h => hl (Fin.ext h)
          have hl2 : l ≠ i := fun h => hl h.symm
          simp [hl', hl2]
      rw [heq, Finset.card_insert_of_notMem hnmem, parity_succ]
      simp
  · have hv' : v.val.testBit i.val = false := by simpa using hv
    rw [hv']
    have heq : (Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
        (Finset.univ : Finset (Fin k)).filter (fun l => (flip k i j).val.testBit l.val) =
        (Finset.univ : Finset (Fin k)).filter (fun l => v.val.testBit l.val) ∩
        (Finset.univ : Finset (Fin k)).filter (fun l => j.val.testBit l.val) := by
      ext l
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, flip_testBit]
      by_cases hl : i = l
      · subst hl; simp [hv']
      · have hl' : ¬ (i.val = l.val) := fun h => hl (Fin.ext h)
        simp [hl']
    rw [heq]
    simp

theorem exists_bit (k : ℕ) (u u' : Fin (2 ^ k)) (hne : u ≠ u') :
    ∃ i : Fin k, u.val.testBit i.val ≠ u'.val.testBit i.val := by
  by_contra hcon0
  have hcon : ∀ i : Fin k, u.val.testBit i.val = u'.val.testBit i.val :=
    fun i => by_contra fun h => hcon0 ⟨i, h⟩
  apply hne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases hl : l < k
  · exact hcon ⟨l, hl⟩
  · have h2 : 2 ^ k ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le u.isLt h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le u'.isLt h2)]

theorem ip_dist (k : ℕ) (hk : 1 ≤ k) (u u' : Fin (2 ^ k)) (hne : u ≠ u') :
    2 ^ (k - 1) ≤ (Finset.univ.filter (fun j : Fin (2 ^ k) => ipG k u j ≠ ipG k u' j)).card := by
  obtain ⟨i, hi⟩ := exists_bit k u u' hne
  have hsub : (Finset.univ : Finset (Fin (2 ^ k))) ⊆
      (Finset.univ.filter (fun j : Fin (2 ^ k) => ipG k u j ≠ ipG k u' j)) ∪
      (Finset.univ.filter (fun j : Fin (2 ^ k) => ipG k u j ≠ ipG k u' j)).image (flip k i) := by
    intro j _
    by_cases hj : ipG k u j ≠ ipG k u' j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨flip k i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flip_flip k i j⟩
      rw [ipG_flip, ipG_flip]
      have hj' : ipG k u j = ipG k u' j := by simpa using hj
      rw [hj']
      revert hi
      cases ipG k u' j <;> cases u.val.testBit i.val <;> cases u'.val.testBit i.val <;> simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.univ.filter (fun j : Fin (2 ^ k) => ipG k u j ≠ ipG k u' j))
    ((Finset.univ.filter (fun j : Fin (2 ^ k) => ipG k u j ≠ ipG k u' j)).image (flip k i))
  have h3 := Finset.card_image_le
    (s := Finset.univ.filter (fun j : Fin (2 ^ k) => ipG k u j ≠ ipG k u' j)) (f := flip k i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h4 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ, Nat.mul_comm]
  omega

theorem ipG_comm (k : ℕ) (u j : Fin (2 ^ k)) : ipG k u j = ipG k j u := by
  unfold ipG; rw [Finset.inter_comm]

theorem ipFloor : ∀ (k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    let N := 2^k
    let bits := fun (v : Fin N) => (Finset.univ : Finset (Fin k)).filter (fun i => v.val.testBit i.val)
    let G := fun (u j : Fin N) => ((bits u ∩ bits j).card % 2 == 1)
    1 ≤ k → PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents G C → 5 * N ≤ 2 * C.size + 8 := by
  intro k C N bits G hk hF hR
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have h4 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ, Nat.mul_comm]
  have hfl := Fl.floor (2 ^ k) (2 ^ (k - 1)) (ipG k) C (by omega) hpos
    (fun u u' hne => ip_dist k hk u u' hne)
    (fun j j' hne => by
      have := ip_dist k hk j j' hne
      simpa [ipG_comm k _ j, ipG_comm k _ j'] using this)
    hF hR
  show 5 * 2 ^ k ≤ 2 * C.size + 8
  omega
end Ip

theorem not_posted : ¬ (∃ (k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  let N := 2^k
  let bits := fun (v : Fin N) => (Finset.univ : Finset (Fin k)).filter (fun i => v.val.testBit i.val)
  let G := fun (u j : Fin N) => ((bits u ∩ bits j).card % 2 == 1)
  6 ≤ k ∧ PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.Represents.Represents G C ∧
    4*C.size ≤ 9*N) := by
  rintro ⟨k, C, hk, hF, hR, hs⟩
  have h1 := Ip.ipFloor k C (by omega) hF hR
  have hN : 2^6 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
  omega

end PEqualNP.Outside.L_meta_115627

theorem PEqualNP.Outside.L_meta_115627 : ¬ (∃ (k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  let N := 2^k
  let bits := fun (v : Fin N) => (Finset.univ : Finset (Fin k)).filter (fun i => v.val.testBit i.val)
  let G := fun (u j : Fin N) => ((bits u ∩ bits j).card % 2 == 1)
  6 ≤ k ∧ PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.Represents.Represents G C ∧
    4*C.size ≤ 9*N) :=
  PEqualNP.Outside.L_meta_115627.not_posted
