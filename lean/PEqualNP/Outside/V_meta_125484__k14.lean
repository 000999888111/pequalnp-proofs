import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125484__k14_aux

private def appendWord (high low : Nat) : Nat := high * 2^64 + low
private def maskWord164 : Nat := (appendWord (appendWord (appendWord (appendWord (appendWord 150978933047855672 11712218730013958790) 1774847237261240481) 9662651697614456344) 7027331350576783754) 2909754274605041696)
private def maskWord168 : Nat := (appendWord (appendWord (appendWord (appendWord (appendWord 150977833532033576 7028474842670736006) 1774847236170455137) 9662581328601777688) 7027331075698876806) 1756832768924452896)
private def maskWord169 : Nat := (appendWord (appendWord (appendWord (appendWord (appendWord 150977833532033576 7028474838308659590) 1774847235096713312) 9662581328601777688) 2415645052976521606) 603911264317605920)
private def maskWord307 : Nat := (appendWord 35135622 1756832837643929632)
private def maskWord310 : Nat := (appendWord 35135622 1756832768924452896)


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 18394209065

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (18394209065 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def evalCase (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwA M target lanes A
  checkNodeS M target ngoal m60 guard binit K lanes &&
    (((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))

theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (h : evalCase M K lanes A req = true)
    : RootFree M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeS h.1 hL h.2

theorem shrink {M K : ℕ} {A A' : List ℕ} (h : avMA M A ⊆ avMA M A')
    (p : SubRefuteFrom M A' K) : SubRefuteFrom M A K := fun q => p (build_subset q h)



abbrev X (m a k : ℕ) := SubRefuteFrom m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := RootFree m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
theorem ee {a : ℕ} : D a [] := ball_nil
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem uu {m a k ls} (h : SubRefute m k) (t : D a ls) : D a ((m,k+1)::ls) := cc (subRefuteFrom_of_full a h) t
theorem ss {m a a' k ls} (h : X m a' k) (hx : avMA m (inpA a) ⊆ avMA m (inpA a')) (t : D a ls) :
    D a ((m,k+1)::ls) := cc (shrink hx h) t
theorem xx {m a k ls} (h : D a ls) (v : evalCase m k ls (inpA a) [] = true) : X m a k :=
  subRefuteFrom_of_rootFree (solveCase h v)
theorem zz {m a k q ls} (h : D a ls) (v : evalCase m k ls (inpA a) q = true) : E m a k q := solveCase h v



def gridAxis (code : Nat) (rows : Bool) : List (Nat × Nat) := (List.range 6).flatMap fun i =>
  let j := code / (8 ^ i) % 8
  if i == j then [] else (List.range 6).map fun h =>
    if rows then (6*i+h,6*j+h) else (6*h+i,6*h+j)
def gridSwap (x y : Nat) (tr : Bool) : List (Nat × Nat) :=
  let s := if tr then (List.range 6).flatMap (fun i => (List.range i).map (fun j => (6*i+j,6*j+i))) else []
  (s ++ gridAxis x true ++ gridAxis y false).reverse
theorem moveCond {m m' a a' k k' : ℕ} (r c : ℕ) (tr : Bool) (h : X m' a' k')
    (ok : let xs := gridSwap r c tr
      permGateWord xs m = m' ∧ permGateWord xs (TARGET_FULL &&& m) = TARGET_FULL &&& m' ∧
      (avMA m (inpA a)).image (permGateWord xs) ⊆ avMA m' (inpA a') ∧ k ≤ k') : X m a k := by
  obtain ⟨hm, ht, ha, hk⟩ := ok
  intro hb
  have t := permGateWord_build (gridSwap r c tr) m (TARGET_FULL &&& m) k (avMA m (inpA a)) hb
  rw [hm, ht] at t
  exact h (build_mono (build_subset t ha) hk)

theorem cutK {m a k k' : ℕ} (h : X m a k') (ok : k ≤ k') : X m a k :=
  fun hb => h (build_mono hb ok)


abbrev packW (t lo hi a b : Nat) : W := ⟨t,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,a,b,a ||| b⟩
def rootsFor (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : List St :=
  let target := TARGET_FULL &&& M
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwA M target lanes A
  (inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
    (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))


theorem shTransfer {α : Type} {p : α → Prop} {a b : α} (e : a = b) (h : p b) : p a := e.symm ▸ h
def fm (m : ℕ) := 2 ^ (mkPairs m (TARGET_FULL &&& m) (List.range NM)).length - 1
def ft (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (s : St) :=
  !noptF m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) k s.ls s.pz s.ws
abbrev fl (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (L : List St) := L.all (ft m ln k) = true
def fk (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (L : List St) := L.flatMap (kidsL m (fm m) (packedGuard ln.length) k)
theorem fstep {m ln k L} (ng : L.all (fun s => !isGoalW (TARGET_FULL &&& m) s.ws) = true)
    (h : fl m ln (k+2) (fk m ln (k+2) L)) : fl m ln (k+3) L :=
  expand_refute m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) k L ng h
theorem fdone {m k a : ℕ} {qs : List ℕ} {ln : List (ℕ × ℕ)}
    (c : checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) (packedBInit k ln) k ln = true)
    (h : fl m ln k (rootsFor m k ln (inpA a) qs)) : evalCase m k ln (inpA a) qs = true :=
  by unfold evalCase; simp only [Bool.and_eq_true]; exact ⟨c,h⟩
theorem flink {m ln k} (L : List St) (s n : ℕ)
    (hi : fl m ln k ((L.drop s).take n)) (ht : fl m ln k (L.drop (s+n))) : fl m ln k (L.drop s) :=
  all_next L (ft m ln k) s n hi ht
abbrev qy261 : List (ℕ × ℕ) := [(31146233885,9),(8253471,8),(3993615,7),(7188507,7),(7720989,7),(7987230,7),(13962104845,7),(28998107163,7),(30072225820,7),(31138631709,7),(31146115101,7),(31146233856,7),(3461133,6),(6656025,6),(7454748,6),(13962104832,6),(26850099225,6),(30064885788,6),(24702185495,7),(6123543,6),(22554169365,6),(118813,5),(2928651,5),(5058579,5),(6922266,5),(7720960,5),(9666072585,5),(11814043659,5),(13962051597,5),(20406075411,5),(22554083349,5),(25776193560,5)]
abbrev vy261 := fl 33294250015 qy261
abbrev uy261 := fk 33294250015 qy261
abbrev sw0 := packW 31 4194303 (appendWord 117497884 252324784593975303) ((appendWord 1048576 16777217) * 2^66) 0
abbrev sw1 := packW 126976 36028797014769664 (appendWord 402849888 865113547179343896) ((appendWord (266305 * 2^56) 18014398509744129) * 2^42) 0
abbrev sw2 := packW 8126464 (4194303 * 2^55) (appendWord 3759932288 8074393107007209696) ((appendWord 256 281474976710657) * 2^54) 0
abbrev sw3 := packW 1074008065 (appendWord 16769024 8585742335) (appendWord 537133184 1153484729572458528) ((appendWord ((appendWord 1048576 4398046511105) * 2^8) 18014398509744129) * 2^30) 0
abbrev sw4 := packW 4296032260 17583596109824 (appendWord 10776234505 4695043313337897602) ((appendWord ((appendWord 67125252 1153207446349545473) * 2^14) 1152921504623624193) * 2^18) 0
abbrev sw5 := packW 8592064520 73750947497823434752 (appendWord 17456828482 594765563685798928) ((appendWord 260 1073745985) * 2^108) 0
abbrev sw6 := packW 17184129040 (36011213418661887 * 2^44) (appendWord 67141648 144185591196557316) ((appendWord ((appendWord 16644 4398046511105) * 2^14) 1152921504623624193) * 2^12) 0
abbrev sx0 : St := ⟨0,(appendWord (appendWord 9955315304653556264 16323886606499488390) 1756828370894985312),[sw0,sw1,sw2,sw3,sw4,sw5,sw6]⟩
abbrev sw7 := packW 33285996544 (4194303 * 2^77) ((appendWord 117497884 252324784593975303) * 2^8) (appendWord ((appendWord 16644 1170940301162844225) * 2^8) 1090785344) 0
abbrev sx1 : St := ⟨0,(appendWord (appendWord 9955315304649295384 16322760981469487494) 1774842768313681952),[sw0,sw1,sw7,sw3,sw4,sw5,sw6]⟩
abbrev sx2 : St := ⟨0,(appendWord (appendWord 9959890389712340504 11711074692459159942) 2909754272457558048),[sw0,sw2,sw7,sw3,sw4,sw5,sw6]⟩
abbrev sx3 : St := ⟨0,(appendWord (appendWord 9955315304653489688 11711074688231301514) 1756828369804199968),[sw1,sw2,sw7,sw3,sw4,sw5,sw6]⟩
abbrev sx4 : St := ⟨0,(appendWord (appendWord 9955315304649295384 11711074688164192646) 1756828369804199968),[sw0,sw1,sw2,sw7,sw3,sw4,sw5,sw6]⟩
abbrev ey261 : List St := [sx0,sx1,sx2,sx3,sx4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy261 : rootsFor 33294250015 9 qy261 (inpA 4095) [] = ey261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa1 : vy261 9 ((ey261.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa2 : vy261 9 ((ey261.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa3 : vy261 9 (ey261.drop 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa4 : vy261 9 ey261 := (flink ey261 0 3 fa1 (flink ey261 3 1 fa2 fa3))
abbrev qy109 : List (ℕ × ℕ) := [(1022611260,10),(15978300,9),(1006882620,9),(1022607420,9),(13847860,8),(15974460,8),(1056698240,9),(257982,8),(7989150,8),(12250030,8),(15445690,8),(16510848,8),(477218588,8),(511305600,8),(771943342,8),(954437176,8),(1022611200,8),(1040445312,8),(124830,7),(224694,7),(249660,7),(7456540,7),(7987230,7),(7989120,7),(11717420,7),(14380416,7),(14913080,7),(15441978,7),(15445632,7),(15732540,7),(15978240,7),(477218560,7),(503441280,7),(511303680,7),(738380588,7),(872631604,7),(886263040,7),(954433592,7),(954437120,7),(1006878780,7),(1006882560,7),(1022607360,7),(116508,6),(216372,6),(7454748,6),(7456512,6),(11714604,6),(13634868,6),(13844532,6),(13847808,6),(14909496,6),(14913024,6),(469878528,6),(477216768,6),(738377772,6),(939753528,6),(939757056,6),(973319866,7),(191406,6),(12249984,6),(771943296,6),(58254,5),(158118,5)]
abbrev vy109 := fl 1056698302 qy109
abbrev uy109 := fk 1056698302 qy109
abbrev sw8 := packW 62 1073741823 (appendWord (8070696830368972807 * 2^11) 8070696830368972807) ((appendWord (appendWord (appendWord (appendWord (appendWord 16 4611703610681606148) 4398046777345) 4503617079934992) 1126174784749572) 1152925903727099905) * 2^36) 0
abbrev sw9 := packW 3968 (35184372088831 * 2^30) (appendWord (appendWord 3072 1729435035079065601) 9224216487555498008) ((appendWord ((appendWord (appendWord (appendWord 65 288231475931840528) 1126174851858436) 1073741825) * 2^50) 4097) * 2^18) 0
abbrev sw10 := packW 253952 (1073741823 * 2^75) (appendWord (appendWord 28672 16141393660737945614) 7881539873407200) ((appendWord 17592186044416 1) * 2^174) 0
abbrev sw11 := packW 16252928 (1073741823 * 2^105) ((appendWord (8070696830368972807 * 2^11) 8070696830368972807) * 2^8) ((appendWord ((appendWord ((appendWord (appendWord 4575068155872272 72057594037927940) 1153207377630334977) * 2^44) 69810257921) * 2^8) 1073741825) * 2^12) 0
abbrev sw12 := packW 68174084 (1152886320234790911 * 2^30) (appendWord (appendWord 590098 154252994665255200) 2468047914644083202) ((appendWord ((appendWord (appendWord 292804344527519744 260) 4161) * 2^32) 1073741825) * 2^60) 0
abbrev sw13 := packW 136348168 (appendWord (35183298379775 * 2^41) 1152886320234790911) (appendWord (appendWord 8192 4611826760210841604) 2251868535259200) ((appendWord ((appendWord ((appendWord ((appendWord 67108864 4161) * 2^8) 281474976710721) * 2^32) 68719476737) * 2^26) 1) * 2^24) 0
abbrev sw14 := packW 272696336 (35183298379775 * 2^90) (appendWord (appendWord 1051168 1459210810847961601) 4900628899857834004) ((appendWord ((appendWord ((appendWord 4363141376 281474976710657) * 2^68) 1152921504606846977) * 2^26) 1073741825) * 2^54) 0
abbrev sw15 := packW 545392672 (1152886320234790911 * 2^15) (appendWord (appendWord 2244676 9261935285521089608) 617011978661020800) ((appendWord ((appendWord (appendWord ((appendWord 274877906944 18295873486192705) * 2^10) 4611686018427388164) 1152921504606851137) * 2^14) 1152921505697366017) * 2^48) 0
abbrev sx5 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155551801899320856 7028474847032812170) 2909754273531566112) 9667154197726004760) 11711074413285220742) 1756832700204976224),[sw8,sw9,sw10,sw11,sw12,sw13,sw14,sw15]⟩
abbrev sw16 := packW 1040187392 (32767 * 2^135) ((appendWord (17294350350790656015 * 2^11) 17294350350790656015) * 2^11) (appendWord (appendWord (appendWord ((appendWord 73183773117644800 18300341342965825) * 2^60) 4575085335741456) 4684887104558202884) 1171221777230069824) 0
abbrev sx6 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552884235340328 7099388669736804746) 2910040146555054113) 9662579112390263304) 7099388669736788354) 585615321021421600),[sw8,sw9,sw10,sw16,sw12,sw13,sw14,sw15]⟩
abbrev sx7 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816079468056 7027331075765985670) 1756832768924719136) 9662649481134440968) 7026187308727017858) 585610922974906400),[sw8,sw9,sw11,sw16,sw12,sw13,sw14,sw15]⟩
abbrev sx8 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816079469096 11639034690608325254) 1774851566554454112) 9662579129570132504) 7026187308727017858) 585610924048910368),[sw8,sw10,sw11,sw16,sw12,sw13,sw14,sw15]⟩
abbrev sx9 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150978932771030552 11712200862948958598) 1775128711147165793) 9955314187685168648) 7026187587899908486) 585610991694383136),[sw9,sw10,sw11,sw16,sw12,sw13,sw14,sw15]⟩
abbrev sx10 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816079468056 7027331075698876806) 1756832768924719136) 9662579112390263304) 7026187308727017858) 585610922974906400),[sw8,sw9,sw10,sw11,sw16,sw12,sw13,sw14,sw15]⟩
abbrev ey109 : List St := [sx5,sx6,sx7,sx8,sx9,sx10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy109 : rootsFor 1056698302 10 qy109 (inpA 4095) [] = ey109 := by decide +kernel
abbrev fb0 := ((ey109.drop 0).take 1)
abbrev svfb0 : List St := [sx5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb0 : fb0 = svfb0 := by decide +kernel
abbrev fc0 := uy109 9 svfb0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa6 : vy109 9 ((fc0.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa7 : vy109 9 ((fc0.drop 7).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa8 : vy109 9 (fc0.drop 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa9 : vy109 9 fc0 := (flink fc0 0 7 fa6 (flink fc0 7 7 fa7 fa8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa5 : vy109 10 fb0 := shTransfer (p := vy109 10) shfb0 (@fstep 1056698302 qy109 7 svfb0 (by decide +kernel) fa9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa10 : vy109 10 (ey109.drop 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa11 : vy109 10 ey109 := (flink ey109 0 1 fa5 fa10)
abbrev qy495 : List (ℕ × ℕ) := [(120669,7),(3461965,7),(6657625,7),(7456540,7),(7720989,7),(7722816,7),(54093,6),(104025,6)]
abbrev vy495 := fl 7722845 qy495
abbrev uy495 := fk 7722845 qy495
abbrev sw17 := packW 29 16383 217874930004443523 1073741824 0
abbrev sw18 := packW 1856 268419072 871499720017774092 16777216 0
abbrev sw19 := packW 118784 562949684985856 1161999626690365456 0 0
abbrev sw20 := packW 266305 34091303039 2614499160053322276 262144 0
abbrev sw21 := packW 1065220 4363688853504 4720623483429609665 4398046515200 0
abbrev sw22 := packW 2130440 71494644350861184 1161999626690365456 0 0
abbrev sx11 : St := ⟨0,147506902206561,[sw17,sw18,sw19,sw20,sw21,sw22]⟩
abbrev sw23 := packW 7602176 9222809086901354496 6971997760142192736 4466765987841 0
abbrev sx12 : St := ⟨0,143040136218720,[sw17,sw18,sw23,sw20,sw21,sw22]⟩
abbrev sx13 : St := ⟨0,143040152995936,[sw17,sw19,sw23,sw20,sw21,sw22]⟩
abbrev sx14 : St := ⟨0,143041209960544,[sw18,sw19,sw23,sw20,sw21,sw22]⟩
abbrev sx15 : St := ⟨0,143040136218720,[sw17,sw18,sw19,sw23,sw20,sw21,sw22]⟩
abbrev sw24 := packW 4260880 9151872994723758080 726249766681478410 68719476800 0
abbrev sx16 : St := ⟨0,147438182729761,[sw17,sw18,sw19,sw20,sw21,sw24]⟩
abbrev sx17 : St := ⟨0,142971416741920,[sw17,sw18,sw23,sw20,sw21,sw24]⟩
abbrev sx18 : St := ⟨0,142971433519136,[sw17,sw19,sw23,sw20,sw21,sw24]⟩
abbrev sx19 : St := ⟨0,142972490483744,[sw18,sw19,sw23,sw20,sw21,sw24]⟩
abbrev sx20 : St := ⟨0,142971416741920,[sw17,sw18,sw19,sw23,sw20,sw21,sw24]⟩
abbrev sx21 : St := ⟨0,151836229244961,[sw17,sw18,sw19,sw20,sw22,sw24]⟩
abbrev sx22 : St := ⟨0,147369463257120,[sw17,sw18,sw23,sw20,sw22,sw24]⟩
abbrev sx23 : St := ⟨0,147369480034336,[sw17,sw19,sw23,sw20,sw22,sw24]⟩
abbrev sx24 : St := ⟨0,147370536998944,[sw18,sw19,sw23,sw20,sw22,sw24]⟩
abbrev sx25 : St := ⟨0,147369463257120,[sw17,sw18,sw19,sw23,sw20,sw22,sw24]⟩
abbrev sx26 : St := ⟨0,147438182991905,[sw17,sw18,sw19,sw21,sw22,sw24]⟩
abbrev sx27 : St := ⟨0,142971417004064,[sw17,sw18,sw23,sw21,sw22,sw24]⟩
abbrev sx28 : St := ⟨0,142971433781280,[sw17,sw19,sw23,sw21,sw22,sw24]⟩
abbrev sx29 : St := ⟨0,142972490745888,[sw18,sw19,sw23,sw21,sw22,sw24]⟩
abbrev sx30 : St := ⟨0,142971417004064,[sw17,sw18,sw19,sw23,sw21,sw22,sw24]⟩
abbrev sx31 : St := ⟨0,147438182729761,[sw17,sw18,sw19,sw20,sw21,sw22,sw24]⟩
abbrev sx32 : St := ⟨0,142971416741920,[sw17,sw18,sw23,sw20,sw21,sw22,sw24]⟩
abbrev sx33 : St := ⟨0,142971433519136,[sw17,sw19,sw23,sw20,sw21,sw22,sw24]⟩
abbrev sx34 : St := ⟨0,142972490483744,[sw18,sw19,sw23,sw20,sw21,sw22,sw24]⟩
abbrev sx35 : St := ⟨0,142971416741920,[sw17,sw18,sw19,sw23,sw20,sw21,sw22,sw24]⟩
abbrev ey495 : List St := [sx11,sx12,sx13,sx14,sx15,sx16,sx17,sx18,sx19,sx20,sx21,sx22,sx23,sx24,sx25,sx26,sx27,sx28,sx29,sx30,sx31,sx32,sx33,sx34,sx35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy495 : rootsFor 7722845 8 qy495 (inpA 4095) [] = ey495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa12 : vy495 8 ((ey495.drop 0).take 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa13 : vy495 8 (ey495.drop 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa14 : vy495 8 ey495 := (flink ey495 0 21 fa12 fa13)
abbrev qy520 : List (ℕ × ℕ) := [(7722845,9),(31138633565,9),(31146116957,9),(31146233885,9),(31146235712,9),(13962105664,8),(30064887580,8),(31138514781,8),(31146116928,8),(22554170709,8),(26850203225,8),(120669,7),(3461965,7),(6657625,7),(7456540,7),(7720989,7),(7722816,7),(13958697805,7),(13962052429,7),(13962104845,7),(22548665685,7),(22554084693,7),(22554170688,7),(26843649625,7),(26850100825,7),(26850203200,7),(30072112924,7),(30072225820,7),(30072227584,7),(31138631709,7),(31138633536,7),(31146115101,7),(31146233856,7),(54093,6),(104025,6),(116508,6),(3461133,6),(3461952,6),(6656025,6),(6657600,6),(7454748,6),(7456512,6),(13958644557,6),(13958697792,6),(13962052416,6),(13962104832,6),(22548579669,6),(22554084672,6),(26843547225,6),(26850099225,6),(26850100800,6),(30064772892,6),(30064885788,6),(30064887552,6),(30072112896,6),(5592405,6),(7604061,6),(9666073161,6),(22554169365,6),(25776195096,6),(118813,5),(120640,5),(2396745,5)]
abbrev vy520 := fl 31146235741 qy520
abbrev uy520 := fk 31146235741 qy520
abbrev sw25 := packW 29 262143 (appendWord 201720577 9277520992061359619) ((appendWord ((appendWord ((appendWord (appendWord (appendWord 64 272629776) 1126179146842116) 18014398526263297) * 2^8) 18014467228958721) * 2^8) 16777281) * 2^24) 0
abbrev sw26 := packW 1856 68719214592 (appendWord 806882310 216595820826335244) ((appendWord ((appendWord ((appendWord (appendWord (appendWord 64 288230376155906064) 17592186060804) 18014399600005121) * 2^8) 16777217) * 2^8) 1) * 2^18) 0
abbrev sw27 := packW 118784 9223371968135299072 (appendWord 1075843080 288794427768446992) ((appendWord ((appendWord ((appendWord (appendWord 4195328 73201365370814468) 1) * 2^14) 281543696449537) * 2^32) 69793218561) * 2^12) 0
abbrev sw28 := packW 7602176 (262143 * 2^63) (appendWord 6455058480 1732766566610681952) (appendWord (appendWord ((appendWord (appendWord ((appendWord 68157440 4467839733761) * 2^10) 73183493944770820) 1152925971372834817) * 2^10) 72057868915834884) 4466765987904) 0
abbrev sw29 := packW 1074008129 (appendWord 66977792 35115652612607) (appendWord 2420646930 649787462479005732) ((appendWord ((appendWord ((appendWord 1125899907907844 65) * 2^20) 18014398509486145) * 2^56) 281474976710657) * 2^36) 0
abbrev sw30 := packW 4296032516 17979214271348736 (appendWord 12977357152 12706954821811667649) ((appendWord ((appendWord (appendWord ((appendWord 1048580 18014398509486145) * 2^22) 4362076164) 4161) * 2^14) 262145) * 2^60) 0
abbrev sw31 := packW 8592065032 (9205357638479249919 * 2^9) (appendWord 18289332360 4909505272063598864) ((appendWord (appendWord ((appendWord 256 18014398509482049) * 2^94) 16644) 1) * 2^54) 0
abbrev sx36 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 164631568930016792 7027331075698893450) 2928054615965051105) 9662580229085955608) 7028474847032812426) 1756546827164977185),[sw25,sw26,sw27,sw28,sw29,sw30,sw31]⟩
abbrev sw32 := packW 31138512896 (262143 * 2^81) (appendWord 25820233920 6931066266442727808) (appendWord (appendWord ((appendWord (4467839729729 * 2^68) 285942833483841) * 2^70) 4363141380) 1) 0
abbrev sx37 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160127969302579736 11712200592367067790) 4062675779229198561) 9667154197457504792) 7100532711585505930) 1756551293930965088),[sw25,sw26,sw27,sw32,sw29,sw30,sw31]⟩
abbrev sx38 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160056501046839848 7028474847032812426) 4062675779228932257) 9950810605506168344) 11640178453283103366) 1756832700188203040),[sw25,sw26,sw28,sw32,sw29,sw30,sw31]⟩
abbrev sx39 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160057600826837528 7099388944614744714) 2910035818335049890) 9950880991161714200) 7029600742643622534) 1756546827165239328),[sw25,sw27,sw28,sw32,sw29,sw30,sw31]⟩
abbrev sx40 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160126869790951976 11639034686379451278) 2927773072251820194) 9667084928229148200) 7028474846964638342) 1756828303232206880),[sw26,sw27,sw28,sw32,sw29,sw30,sw31]⟩
abbrev sx41 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160056501046774296 7027331075698893450) 2909754274622085281) 9662580229085955608) 7028474842669671046) 1756546827164977184),[sw25,sw26,sw27,sw28,sw32,sw29,sw30,sw31]⟩
abbrev sw33 := packW 17184130064 (35115786568191 * 2^54) (appendWord 672401925 180496517355279370) ((appendWord ((appendWord ((appendWord (appendWord 70368744243200 260) 1170935903133368321) * 2^32) 4161) * 2^8) 4398046511105) * 2^30) 0
abbrev sx42 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160127969566888472 7027331075767034246) 1775133110267685025) 9662580229085955624) 11711074692527334026) 1774561224600717345),[sw25,sw26,sw27,sw28,sw29,sw30,sw33]⟩
abbrev sx43 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155624369939451416 11712200592435208586) 2909754273531832481) 9667154197457504808) 11783132557080027530) 1774565691366705248),[sw25,sw26,sw27,sw32,sw29,sw30,sw33]⟩
abbrev sx44 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901683711528 7028474847100953222) 2909754273531566177) 9950810605506168360) 16322778298777624966) 1774847097623943200),[sw25,sw26,sw28,sw32,sw29,sw30,sw33]⟩
abbrev sx45 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155554001463709208 7099388944682885510) 1757114312637683810) 9950880991161714216) 11712200588138144134) 1774561224600979488),[sw25,sw27,sw28,sw32,sw29,sw30,sw33]⟩
abbrev sx46 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155623270427823656 11639034686447592074) 1774851566554454114) 9667084928229148216) 11711074692459159942) 1774842700667947040),[sw26,sw27,sw28,sw32,sw29,sw30,sw33]⟩
abbrev sx47 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901683645976 7027331075767034246) 1756832768924719201) 9662580229085955624) 11711074688164192646) 1774561224600717344),[sw25,sw26,sw27,sw28,sw32,sw29,sw30,sw33]⟩
abbrev sx48 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 164631586109885976 7027348947057795462) 1775137577033676961) 9662580229090216472) 7027331080062034570) 2909468330698082337),[sw25,sw26,sw27,sw28,sw29,sw31,sw33]⟩
abbrev sx49 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160127986482448920 11712218463725969802) 2909758740297824417) 9667154197461765656) 7099388944614728074) 2909472797464070240),[sw25,sw26,sw27,sw32,sw29,sw31,sw33]⟩
abbrev sx50 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160056518226709032 7028492718391714438) 2909758740297558113) 9950810605510429208) 11639034686312325510) 2909754203721308192),[sw25,sw26,sw28,sw32,sw29,sw31,sw33]⟩
abbrev sx51 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160057618006706712 7099406815973646726) 1757118779403675746) 9950880991165975064) 7028456975672844678) 2909468330698344480),[sw25,sw27,sw28,sw32,sw29,sw31,sw33]⟩
abbrev sx52 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160126886970821160 11639052557738353290) 1774856033320446050) 9667084928233409064) 7027331079993860486) 2909749806765312032),[sw26,sw27,sw28,sw32,sw29,sw31,sw33]⟩
abbrev sx53 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160056518226643480 7027348947057795462) 1756837235690711137) 9662580229090216472) 7027331075698893190) 2909468330698082336),[sw25,sw26,sw27,sw28,sw32,sw29,sw31,sw33]⟩
abbrev sx54 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160127986478321192 11712200588071035270) 1793428983754139809) 9662581346045888024) 7027331080063066762) 1756546894810712097),[sw25,sw26,sw27,sw28,sw30,sw31,sw33]⟩
abbrev sx55 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155624386850884136 16397070104739209610) 2928050147018287265) 9667155314417437208) 7099388944615760266) 1756551361576700000),[sw25,sw26,sw27,sw32,sw30,sw31,sw33]⟩
abbrev sx56 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552918595144248 11713344359404954246) 2928050147018020961) 9950811722466100760) 11639034686313357702) 1756832767833937952),[sw25,sw26,sw28,sw32,sw30,sw31,sw33]⟩
abbrev sx57 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155554018375141928 11784258456986886534) 1775410186124138594) 9950882108121646616) 7028456975673876870) 1756546894810974240),[sw25,sw27,sw28,sw32,sw30,sw31,sw33]⟩
abbrev sx58 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155623287339256376 16323904198751593098) 1793147440040908898) 9667086045189080616) 7027331079994892678) 1756828370877941792),[sw26,sw27,sw28,sw32,sw30,sw31,sw33]⟩
abbrev sx59 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552918595078696 11712200588071035270) 1775128642411173985) 9662581346045888024) 7027331075699925382) 1756546894810712096),[sw25,sw26,sw27,sw28,sw32,sw30,sw31,sw33]⟩
abbrev sx60 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160127969298451992 7027331075698876806) 1775133110267685025) 9662580229085955608) 7027331080062018186) 1756546826091235361),[sw25,sw26,sw27,sw28,sw29,sw30,sw31,sw33]⟩
abbrev sx61 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155624369671014936 11712200592367051146) 2909754273531832481) 9667154197457504792) 7099388944614711690) 1756551292857223264),[sw25,sw26,sw27,sw32,sw29,sw30,sw31,sw33]⟩
abbrev sx62 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901415275048 7028474847032795782) 2909754273531566177) 9950810605506168344) 11639034686312309126) 1756832699114461216),[sw25,sw26,sw28,sw32,sw29,sw30,sw31,sw33]⟩
abbrev sx63 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155554001195272728 7099388944614728070) 1757114312637683810) 9950880991161714200) 7028456975672828294) 1756546826091497504),[sw25,sw27,sw28,sw32,sw29,sw30,sw31,sw33]⟩
abbrev sx64 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155623270159387176 11639034686379434634) 1774851566554454114) 9667084928229148200) 7027331079993844102) 1756828302158465056),[sw26,sw27,sw28,sw32,sw29,sw30,sw31,sw33]⟩
abbrev sx65 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901415209496 7027331075698876806) 1756832768924719201) 9662580229085955608) 7027331075698876806) 1756546826091235360),[sw25,sw26,sw27,sw28,sw32,sw29,sw30,sw31,sw33]⟩
abbrev ey520 : List St := [sx36,sx37,sx38,sx39,sx40,sx41,sx42,sx43,sx44,sx45,sx46,sx47,sx48,sx49,sx50,sx51,sx52,sx53,sx54,sx55,sx56,sx57,sx58,sx59,sx60,sx61,sx62,sx63,sx64,sx65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy520 : rootsFor 31146235741 10 qy520 (inpA 4095) [] = ey520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa15 : vy520 10 ((ey520.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa16 : vy520 10 ((ey520.drop 1).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa17 : vy520 10 ((ey520.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa18 : vy520 10 ((ey520.drop 4).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa19 : vy520 10 ((ey520.drop 5).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa20 : vy520 10 ((ey520.drop 8).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa21 : vy520 10 ((ey520.drop 13).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa22 : vy520 10 ((ey520.drop 16).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa23 : vy520 10 ((ey520.drop 18).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa24 : vy520 10 ((ey520.drop 19).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa25 : vy520 10 ((ey520.drop 20).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa26 : vy520 10 ((ey520.drop 22).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa27 : vy520 10 ((ey520.drop 23).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa28 : vy520 10 ((ey520.drop 24).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa29 : vy520 10 ((ey520.drop 25).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa30 : vy520 10 ((ey520.drop 26).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa31 : vy520 10 ((ey520.drop 28).take 1) := by decide +kernel
abbrev fb1 := (ey520.drop 29)
abbrev svfb1 : List St := [sx65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb1 : fb1 = svfb1 := by decide +kernel
abbrev fc1 := uy520 9 svfb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa33 : vy520 9 ((fc1.drop 0).take 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa34 : vy520 9 (fc1.drop 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa35 : vy520 9 fc1 := (flink fc1 0 19 fa33 fa34)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa32 : vy520 10 fb1 := shTransfer (p := vy520 10) shfb1 (@fstep 31146235741 qy520 7 svfb1 (by decide +kernel) fa35)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa36 : vy520 10 ey520 := (flink ey520 0 1 fa15 (flink ey520 1 2 fa16 (flink ey520 3 1 fa17 (flink ey520 4 1 fa18 (flink ey520 5 3 fa19 (flink ey520 8 5 fa20 (flink ey520 13 3 fa21 (flink ey520 16 2 fa22 (flink ey520 18 1 fa23 (flink ey520 19 1 fa24 (flink ey520 20 2 fa25 (flink ey520 22 1 fa26 (flink ey520 23 1 fa27 (flink ey520 24 1 fa28 (flink ey520 25 1 fa29 (flink ey520 26 2 fa30 (flink ey520 28 1 fa31 fa32)))))))))))))))))
abbrev qy610 : List (ℕ × ℕ) := [(31146116957,9),(31138514781,8),(31146116928,8),(28998108891,8),(13962052429,7),(16106128335,7),(22554084693,7),(26850100825,7),(28991031003,7),(28998107163,7),(28998108864,7),(30072112924,7),(31146115101,7),(32220120960,7),(13958644557,6),(13962052416,6),(22548579669,6),(22554084672,6),(26843547225,6),(26850099225,6),(26850100800,6),(30064772892,6),(30072112896,6),(7604061,6),(5506389,5),(9666036297,5),(11811160779,5),(11814043659,5),(13962051597,5),(20406075411,5),(22554083349,5),(25776096792,5)]
abbrev vy610 := fl 33294125023 qy610
abbrev uy610 := fk 33294125023 qy610
abbrev sw34 := packW 31 16777215 (appendWord 7341824 8072421338238709767) ((appendWord 72075186291097604 281474976710657) * 2^12) 0
abbrev sw35 := packW 1984 281474959933440 (appendWord 58734595 9239138484781023288) ((appendWord 4684887104558202880 1152921504607109121) * 2^54) 0
abbrev sw36 := packW 8126464 (16777215 * 2^48) (appendWord 469876764 126131583409979840) (appendWord ((appendWord 256 4398063292417) * 2^20) 281476050452544) 0
abbrev sw37 := packW 1074004033 (appendWord 1048320 4095) (appendWord 75515908 9243643184188522568) ((appendWord 72057594037927940 1152921504606851073) * 2^66) 0
abbrev sw38 := packW 4296016132 68702699520 (appendWord 1344602704 2666782049239573762) ((appendWord ((appendWord 16388 18300271532707905) * 2^26) 4467856506881) * 2^18) 0
abbrev sw39 := packW 8592032264 1152921435904143360 ((appendWord 1048832 1153203048319815681) * 2^11) ((appendWord (appendWord 66560 17592186044420) 1152921504606846977) * 2^36) 0
abbrev sw40 := packW 17184064528 (68702703615 * 2^60) (appendWord 37757954 4621821592094261284) ((appendWord (appendWord 66576 4611686018427387908) 1152921504606847041) * 2^24) 0
abbrev sx66 : St := ⟨0,(appendWord (appendWord 9955315304380993048 7027331075698860422) 585615389757671456),[sw34,sw35,sw36,sw37,sw38,sw39,sw40]⟩
abbrev sw41 := packW 33285996544 (16777215 * 2^72) ((appendWord 7341824 8072421338238709767) * 2^9) (65 * 2^138) 0
abbrev sx67 : St := ⟨0,(appendWord (appendWord 9955315304649361944 11639034690608308614) 585896865808124000),[sw34,sw35,sw41,sw37,sw38,sw39,sw40]⟩
abbrev sx68 : St := ⟨0,(appendWord (appendWord 9959890389443971608 7028456975605703302) 603629788267153440),[sw34,sw36,sw41,sw37,sw38,sw39,sw40]⟩
abbrev sx69 : St := ⟨0,(appendWord (appendWord 9955315304380926504 7099388944681820550) 1738536894364522528),[sw35,sw36,sw41,sw37,sw38,sw39,sw40]⟩
abbrev sx70 : St := ⟨0,(appendWord (appendWord 9955315304380926488 7027331075698860422) 585615389757671456),[sw34,sw35,sw36,sw41,sw37,sw38,sw39,sw40]⟩
abbrev ey610 : List St := [sx66,sx67,sx68,sx69,sx70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy610 : rootsFor 33294125023 9 qy610 (inpA 4095) [] = ey610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa37 : vy610 9 ((ey610.drop 0).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa38 : vy610 9 (ey610.drop 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa39 : vy610 9 ey610 := (flink ey610 0 4 fa37 fa38)
abbrev qy634 : List (ℕ × ℕ) := [(31146235741,11),(8255455,10),(33294125023,10),(33294250015,10),(7722845,9),(31138633565,9),(31146116957,9),(31146233885,9),(31146235712,9),(13962105664,8),(30064887580,8),(31138514781,8),(31146116928,8),(16110121935,9),(24702186967,9),(28998219483,9),(32220243870,9),(128991,8),(3994575,8),(6125015,8),(7190235,8),(7989150,8),(8253471,8),(8255424,8),(16106189775,8),(22554170709,8),(24696157655,8),(24702186944,8),(26850203225,8),(28991141595,8),(28998108891,8),(28998219456,8),(32220243840,8),(33286125504,8),(62415,7),(112347,7),(120669,7),(124830,7),(3461965,7),(3993615,7),(3994560,7),(6657625,7),(7188507,7),(7190208,7),(7456540,7),(7720989,7),(7722816,7),(7987230,7),(7989120,7),(13958697805,7),(13962052429,7),(13962104845,7),(16106128335,7),(16106189760,7),(22548665685,7),(22554084693,7),(22554170688,7),(26843649625,7),(26850100825,7),(26850203200,7),(28991031003,7),(28998107163,7),(28998108864,7)]
abbrev vy634 := fl 33294251999 qy634
abbrev uy634 := fk 33294251999 qy634
abbrev sw42 := packW 31 268435455 (appendWord (appendWord 28673 13837028500385563072) 504433946470236167) ((appendWord ((appendWord ((appendWord (18014467229220865 * 2^14) 281543696449537) * 2^38) 1171217378109816833) * 2^26) 16777281) * 2^48) 0
abbrev sw43 := packW 1984 72057593769492480 (appendWord ((appendWord 448 504433946470236167) * 2^9) 4035471571761889336) ((appendWord ((appendWord ((appendWord (1152921504606846977 * 2^8) 281543696449537) * 2^38) 1) * 2^50) 16777217) * 2^18) 0
abbrev sw44 := packW 126976 (4398046511103 * 2^56) (appendWord ((appendWord 192 216185977058672643) * 2^12) 13835902531755049152) ((appendWord ((appendWord ((appendWord 260 1153202980657303553) * 2^56) 1) * 2^104) 1170935903133106177) * 2^12) 0
abbrev sw45 := packW 8126464 (268435455 * 2^98) ((appendWord (appendWord 28673 13837028500385563072) 504433946470236167) * 2^8) ((appendWord ((appendWord ((appendWord ((appendWord 4 281476067491841) * 2^56) 285942833217537) * 2^8) 18018796555993089) * 2^8) 69793218561) * 2^30) 0
abbrev sw46 := packW 1074008129 (appendWord (appendWord 4095 13835058055282163775) 18374686479671640063) (appendWord (appendWord 1081410 74313929613918721) 577621907453640968) ((appendWord (appendWord (appendWord 69793222656 17179869200) 4) 68719476737) * 2^60) 0
abbrev sw47 := packW 4296032516 (72053195991433215 * 2^28) (appendWord (appendWord 20980992 10665174868227850388) 166643357316060162) ((appendWord ((appendWord ((appendWord 4684887383731077120 4161) * 2^14) 4398046777409) * 2^14) 1073741825) * 2^90) 0
abbrev sw48 := packW 8592065032 ((appendWord 17178820608 4397778092031) * 2^14) (appendWord (appendWord 34080800 2342014751468953632) 9259966017346478208) ((appendWord (appendWord (4161 * 2^112) 16644) 1073741825) * 2^84) 0
abbrev sw49 := packW 17184130064 ((appendWord 63 18374690877449715711) * 2^84) (appendWord ((appendWord 576 648557931176017929) * 2^8) 2594231724704071716) ((appendWord ((appendWord ((appendWord 68174084 4161) * 2^20) 1152921504606846977) * 2^26) 18014398526259201) * 2^54) 0
abbrev sx71 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977833532033576 7028474847033877386) 2946069082120267873) 9662581328601778728) 11712218455134986630) 1756832768941230176),[sw42,sw43,sw44,sw45,sw46,sw47,sw48,sw49]⟩
abbrev sw50 := packW 1074010049 (appendWord (appendWord 4095 13835058055282163775) 18446744073441132543) (appendWord (appendWord 1278030 87825553180085761) 4036597540392403256) (2^282) 0
abbrev sw51 := packW 33285996544 (268435455 * 2^126) ((appendWord (appendWord 28673 13837028500385563072) 504433946470236167) * 2^11) (appendWord ((appendWord ((appendWord 1065220 1171221845949812801) * 2^38) 69810262081) * 2^38) 16777280) 0
abbrev sx72 : St := ⟨1074010049,maskWord164,[sw50,sw42,sw44,sw51,sw47,sw48,sw49]⟩
abbrev sx73 : St := ⟨0,maskWord164,[sw42,sw43,sw44,sw51,sw46,sw47,sw48,sw49]⟩
abbrev sx74 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901683645992 7100550028894708358) 1774847236170455137) 9667084928229148184) 7027331075698877066) 1756832837643933728),[sw42,sw43,sw45,sw51,sw46,sw47,sw48,sw49]⟩
abbrev sx75 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151048202276211240 7029600742644703878) 2927773138823813217) 9662581328601777704) 7027331075698876806) 1756837166971226144),[sw42,sw44,sw45,sw51,sw46,sw47,sw48,sw49]⟩
abbrev sx76 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481450339338792 11640160865394139786) 1775128711147165858) 9950811721933359640) 7027331075698877062) 1775128642410645536),[sw43,sw44,sw45,sw51,sw46,sw47,sw48,sw49]⟩
abbrev sx77 : St := ⟨1074010049,maskWord168,[sw50,sw42,sw44,sw45,sw51,sw47,sw48,sw49]⟩
abbrev sx78 : St := ⟨1074010049,maskWord169,[sw50,sw46,sw42,sw44,sw45,sw51,sw47,sw48,sw49]⟩
abbrev sw52 := packW 8592159240 ((appendWord 17179869183 18446744073441132543) * 2^14) (appendWord (appendWord 34342960 2360030249557176352) 13871933527931494592) (2^330) 0
abbrev sx79 : St := ⟨8592159240,maskWord168,[sw52,sw42,sw43,sw45,sw51,sw46,sw47,sw49]⟩
abbrev sw53 := packW 1081872449 (appendWord (appendWord 4095 18446744056529682495) 18374686479671640063) (appendWord (appendWord 7373250 506685883731264007) 584377719236724488) ((appendWord (2^98) 1) * 2^60) 0
abbrev sx80 : St := ⟨1081872449,maskWord168,[sw53,sw42,sw43,sw44,sw51,sw47,sw48,sw49]⟩
abbrev sx81 : St := ⟨1081872449,maskWord169,[sw53,sw46,sw42,sw43,sw44,sw51,sw47,sw48,sw49]⟩
abbrev sw54 := packW 4303110404 ((appendWord 17179869120 72053195991433215) * 2^28) (appendWord (appendWord 24126912 10881360845286523031) 170021263207601922) ((appendWord (262145 * 2^104) 68719476737) * 2^174) 0
abbrev sx82 : St := ⟨4303110404,maskWord168,[sw54,sw42,sw43,sw44,sw51,sw46,sw48,sw49]⟩
abbrev sx83 : St := ⟨4303110404,(appendWord (appendWord (appendWord (appendWord (appendWord 146402748196358696 7028474842670736002) 603911333053864033) 9369775884566890008) 6955273481593840006) 1756832768924452896),[sw54,sw47,sw42,sw43,sw44,sw51,sw46,sw48,sw49]⟩
abbrev sw55 := packW 5370040645 (appendWord (appendWord 4095 13835058055283212287) 18374690877449715711) (appendWord (appendWord 22062402 10739488797841769109) 744265264769701130) 0 0
abbrev sx84 : St := ⟨5370040645,(appendWord (appendWord (appendWord (appendWord (appendWord 146402748196358696 7028474838308659586) 603911331980122208) 9369775884566890008) 2343587458871484806) 603911264317605920),[sw55,sw46,sw47,sw42,sw43,sw44,sw45,sw51,sw48,sw49]⟩
abbrev sx85 : St := ⟨0,maskWord168,[sw42,sw43,sw44,sw45,sw51,sw46,sw47,sw48,sw49]⟩
abbrev ey634 : List St := [sx71,sx73,sx74,sx75,sx76,sx85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy634 : rootsFor 33294251999 11 qy634 (inpA 4095) [] = ey634 := by decide +kernel
abbrev fb2 := ((ey634.drop 0).take 1)
abbrev svfb2 : List St := [sx71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb2 : fb2 = svfb2 := by decide +kernel
abbrev fc2 := uy634 10 svfb2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa41 : vy634 10 ((fc2.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa42 : vy634 10 ((fc2.drop 5).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa43 : vy634 10 ((fc2.drop 7).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa44 : vy634 10 ((fc2.drop 12).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa45 : vy634 10 ((fc2.drop 16).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa46 : vy634 10 ((fc2.drop 20).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa47 : vy634 10 (fc2.drop 30) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa48 : vy634 10 fc2 := (flink fc2 0 5 fa41 (flink fc2 5 2 fa42 (flink fc2 7 5 fa43 (flink fc2 12 4 fa44 (flink fc2 16 4 fa45 (flink fc2 20 10 fa46 fa47))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa40 : vy634 11 fb2 := shTransfer (p := vy634 11) shfb2 (@fstep 33294251999 qy634 8 svfb2 (by decide +kernel) fa48)
abbrev fb3 := ((ey634.drop 1).take 1)
abbrev svfb3 : List St := [sx73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb3 : fb3 = svfb3 := by decide +kernel
abbrev fc3 := uy634 10 svfb3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa50 : vy634 10 ((fc3.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa51 : vy634 10 ((fc3.drop 6).take 2) := by decide +kernel
abbrev fb4 := ((fc3.drop 8).take 1)
abbrev svfb4 : List St := [sx72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb4 : fb4 = svfb4 := by decide +kernel
abbrev fc4 := uy634 9 svfb4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa53 : vy634 9 ((fc4.drop 0).take 23) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa54 : vy634 9 (fc4.drop 23) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa55 : vy634 9 fc4 := (flink fc4 0 23 fa53 fa54)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa52 : vy634 10 fb4 := shTransfer (p := vy634 10) shfb4 (@fstep 33294251999 qy634 7 svfb4 (by decide +kernel) fa55)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa56 : vy634 10 ((fc3.drop 9).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa57 : vy634 10 ((fc3.drop 17).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa58 : vy634 10 (fc3.drop 31) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa59 : vy634 10 fc3 := (flink fc3 0 6 fa50 (flink fc3 6 2 fa51 (flink fc3 8 1 fa52 (flink fc3 9 8 fa56 (flink fc3 17 14 fa57 fa58)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa49 : vy634 11 fb3 := shTransfer (p := vy634 11) shfb3 (@fstep 33294251999 qy634 8 svfb3 (by decide +kernel) fa59)
abbrev fb5 := ((ey634.drop 2).take 1)
abbrev svfb5 : List St := [sx74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb5 : fb5 = svfb5 := by decide +kernel
abbrev fc5 := uy634 10 svfb5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa61 : vy634 10 ((fc5.drop 0).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa62 : vy634 10 ((fc5.drop 17).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa63 : vy634 10 (fc5.drop 30) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa64 : vy634 10 fc5 := (flink fc5 0 17 fa61 (flink fc5 17 13 fa62 fa63))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa60 : vy634 11 fb5 := shTransfer (p := vy634 11) shfb5 (@fstep 33294251999 qy634 8 svfb5 (by decide +kernel) fa64)
abbrev fb6 := ((ey634.drop 3).take 1)
abbrev svfb6 : List St := [sx75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb6 : fb6 = svfb6 := by decide +kernel
abbrev fc6 := uy634 10 svfb6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa66 : vy634 10 ((fc6.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa67 : vy634 10 ((fc6.drop 12).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa68 : vy634 10 (fc6.drop 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa69 : vy634 10 fc6 := (flink fc6 0 12 fa66 (flink fc6 12 5 fa67 fa68))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa65 : vy634 11 fb6 := shTransfer (p := vy634 11) shfb6 (@fstep 33294251999 qy634 8 svfb6 (by decide +kernel) fa69)
abbrev fb7 := ((ey634.drop 4).take 1)
abbrev svfb7 : List St := [sx76]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb7 : fb7 = svfb7 := by decide +kernel
abbrev fc7 := uy634 10 svfb7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa71 : vy634 10 ((fc7.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa72 : vy634 10 ((fc7.drop 5).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa73 : vy634 10 ((fc7.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa74 : vy634 10 ((fc7.drop 11).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa75 : vy634 10 ((fc7.drop 19).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa76 : vy634 10 (fc7.drop 34) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa77 : vy634 10 fc7 := (flink fc7 0 5 fa71 (flink fc7 5 3 fa72 (flink fc7 8 3 fa73 (flink fc7 11 8 fa74 (flink fc7 19 15 fa75 fa76)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa70 : vy634 11 fb7 := shTransfer (p := vy634 11) shfb7 (@fstep 33294251999 qy634 8 svfb7 (by decide +kernel) fa77)
abbrev fb8 := (ey634.drop 5)
abbrev svfb8 : List St := [sx85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb8 : fb8 = svfb8 := by decide +kernel
abbrev fc8 := uy634 10 svfb8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa79 : vy634 10 ((fc8.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa80 : vy634 10 ((fc8.drop 6).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa81 : vy634 10 ((fc8.drop 8).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa82 : vy634 10 ((fc8.drop 9).take 5) := by decide +kernel
abbrev fb9 := ((fc8.drop 14).take 1)
abbrev svfb9 : List St := [sx77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb9 : fb9 = svfb9 := by decide +kernel
abbrev fc9 := uy634 9 svfb9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa84 : vy634 9 ((fc9.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa85 : vy634 9 ((fc9.drop 12).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa86 : vy634 9 ((fc9.drop 14).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa87 : vy634 9 (fc9.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa88 : vy634 9 fc9 := (flink fc9 0 12 fa84 (flink fc9 12 2 fa85 (flink fc9 14 6 fa86 fa87)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa83 : vy634 10 fb9 := shTransfer (p := vy634 10) shfb9 (@fstep 33294251999 qy634 7 svfb9 (by decide +kernel) fa88)
abbrev fb10 := ((fc8.drop 15).take 1)
abbrev svfb10 : List St := [sx78]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb10 : fb10 = svfb10 := by decide +kernel
abbrev fc10 := uy634 9 svfb10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa90 : vy634 9 ((fc10.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa91 : vy634 9 ((fc10.drop 7).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa92 : vy634 9 (fc10.drop 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa93 : vy634 9 fc10 := (flink fc10 0 7 fa90 (flink fc10 7 7 fa91 fa92))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa89 : vy634 10 fb10 := shTransfer (p := vy634 10) shfb10 (@fstep 33294251999 qy634 7 svfb10 (by decide +kernel) fa93)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa94 : vy634 10 ((fc8.drop 16).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa95 : vy634 10 ((fc8.drop 22).take 1) := by decide +kernel
abbrev fb11 := ((fc8.drop 23).take 1)
abbrev svfb11 : List St := [sx79]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb11 : fb11 = svfb11 := by decide +kernel
abbrev fc11 := uy634 9 svfb11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa97 : vy634 9 ((fc11.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa98 : vy634 9 ((fc11.drop 15).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa99 : vy634 9 (fc11.drop 27) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa100 : vy634 9 fc11 := (flink fc11 0 15 fa97 (flink fc11 15 12 fa98 fa99))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa96 : vy634 10 fb11 := shTransfer (p := vy634 10) shfb11 (@fstep 33294251999 qy634 7 svfb11 (by decide +kernel) fa100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa101 : vy634 10 ((fc8.drop 24).take 3) := by decide +kernel
abbrev fb12 := ((fc8.drop 27).take 1)
abbrev svfb12 : List St := [sx80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb12 : fb12 = svfb12 := by decide +kernel
abbrev fc12 := uy634 9 svfb12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa103 : vy634 9 ((fc12.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa104 : vy634 9 ((fc12.drop 15).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa105 : vy634 9 (fc12.drop 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa106 : vy634 9 fc12 := (flink fc12 0 15 fa103 (flink fc12 15 6 fa104 fa105))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa102 : vy634 10 fb12 := shTransfer (p := vy634 10) shfb12 (@fstep 33294251999 qy634 7 svfb12 (by decide +kernel) fa106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa107 : vy634 10 ((fc8.drop 28).take 1) := by decide +kernel
abbrev fb13 := ((fc8.drop 29).take 1)
abbrev svfb13 : List St := [sx81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb13 : fb13 = svfb13 := by decide +kernel
abbrev fc13 := uy634 9 svfb13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa109 : vy634 9 ((fc13.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa110 : vy634 9 (fc13.drop 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa111 : vy634 9 fc13 := (flink fc13 0 9 fa109 fa110)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa108 : vy634 10 fb13 := shTransfer (p := vy634 10) shfb13 (@fstep 33294251999 qy634 7 svfb13 (by decide +kernel) fa111)
abbrev fb14 := ((fc8.drop 30).take 1)
abbrev svfb14 : List St := [sx82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb14 : fb14 = svfb14 := by decide +kernel
abbrev fc14 := uy634 9 svfb14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa113 : vy634 9 ((fc14.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa114 : vy634 9 ((fc14.drop 18).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa115 : vy634 9 (fc14.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa116 : vy634 9 fc14 := (flink fc14 0 18 fa113 (flink fc14 18 2 fa114 fa115))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa112 : vy634 10 fb14 := shTransfer (p := vy634 10) shfb14 (@fstep 33294251999 qy634 7 svfb14 (by decide +kernel) fa116)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa117 : vy634 10 ((fc8.drop 31).take 1) := by decide +kernel
abbrev fb15 := ((fc8.drop 32).take 1)
abbrev svfb15 : List St := [sx83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb15 : fb15 = svfb15 := by decide +kernel
abbrev fc15 := uy634 9 svfb15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa119 : vy634 9 ((fc15.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa120 : vy634 9 (fc15.drop 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa121 : vy634 9 fc15 := (flink fc15 0 12 fa119 fa120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa118 : vy634 10 fb15 := shTransfer (p := vy634 10) shfb15 (@fstep 33294251999 qy634 7 svfb15 (by decide +kernel) fa121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa122 : vy634 10 ((fc8.drop 33).take 10) := by decide +kernel
abbrev fb16 := ((fc8.drop 43).take 1)
abbrev svfb16 : List St := [sx84]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb16 : fb16 = svfb16 := by decide +kernel
abbrev fc16 := uy634 9 svfb16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa124 : vy634 9 ((fc16.drop 0).take 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa125 : vy634 9 (fc16.drop 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa126 : vy634 9 fc16 := (flink fc16 0 16 fa124 fa125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa123 : vy634 10 fb16 := shTransfer (p := vy634 10) shfb16 (@fstep 33294251999 qy634 7 svfb16 (by decide +kernel) fa126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa127 : vy634 10 ((fc8.drop 44).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa128 : vy634 10 (fc8.drop 58) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa129 : vy634 10 fc8 := (flink fc8 0 6 fa79 (flink fc8 6 2 fa80 (flink fc8 8 1 fa81 (flink fc8 9 5 fa82 (flink fc8 14 1 fa83 (flink fc8 15 1 fa89 (flink fc8 16 6 fa94 (flink fc8 22 1 fa95 (flink fc8 23 1 fa96 (flink fc8 24 3 fa101 (flink fc8 27 1 fa102 (flink fc8 28 1 fa107 (flink fc8 29 1 fa108 (flink fc8 30 1 fa112 (flink fc8 31 1 fa117 (flink fc8 32 1 fa118 (flink fc8 33 10 fa122 (flink fc8 43 1 fa123 (flink fc8 44 14 fa127 fa128)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa78 : vy634 11 fb8 := shTransfer (p := vy634 11) shfb8 (@fstep 33294251999 qy634 8 svfb8 (by decide +kernel) fa129)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa130 : vy634 11 ey634 := (flink ey634 0 1 fa40 (flink ey634 1 1 fa49 (flink ey634 2 1 fa60 (flink ey634 3 1 fa65 (flink ey634 4 1 fa70 fa78)))))
abbrev qy491 : List (ℕ × ℕ) := [(1023663997,10),(31625172829,10),(49073544045,10),(62159822457,10),(65431392060,10),(65498505085,10),(66521665405,10),(66521911357,10),(66521915200,10),(755161965,9),(956538489,9),(1006882620,9),(31138633565,9),(31625054045,9),(31625170973,9),(49073544000,9),(56908537205,9),(62159588985,9),(65431392000,9),(14176801600,8),(30064887580,8),(30534649600,8),(31138514781,8),(55834791220,8),(56908320117,8),(253821,8),(486659933,8),(889412981,8),(1023660093,8),(1023663936,8),(40349358437,8),(44711451241,8),(49073359725,8),(53435636849,8),(57797726261,8),(57797729600,8),(61203521145,8),(62159818809,8),(62159822400,8),(65431146300,8),(65431388220,8),(65498501181,8),(66521661501,8),(120669,7),(220533,7),(237177,7),(249660,7),(218157901,7),(620910949,7),(688036457,7),(738380588,7),(755159085,7),(755161920,7),(822287473,7),(872631604,7),(956534841,7),(956538432,7),(1006878780,7),(1006882560,7),(13958697805,7),(14176748365,7),(14176800781,7),(22548665685,7)]
abbrev vy491 := fl 66521915261 qy491
abbrev uy491 := fk 66521915261 qy491
abbrev sw56 := packW 61 549755813887 (appendWord (appendWord 98316 27024896701808646) 13512448350904323) ((appendWord (appendWord ((appendWord (68736253953 * 2^38) 262145) * 2^34) 4611686018427404292) 1152925902653358081) * 2^48) 0
abbrev sw57 := packW 3904 (549755813887 * 2^39) (appendWord (appendWord 393264 108099586807234584) 54049793403617292) ((appendWord ((appendWord ((appendWord 4611686293372403716 4161) * 2^8) 18014467228958721) * 2^62) 4398046511105) * 2^42) 0
abbrev sw58 := packW 249856 (549755813887 * 2^78) (appendWord (appendWord 1573056 432398347228938336) 216199173614469168) ((appendWord (appendWord ((appendWord (2^104) 1152925902653358081) * 2^28) 17596481011716) 4398046511105) * 2^36) 0
abbrev sw59 := packW 1023410176 (8191 * 2^117) (appendWord (appendWord 31461120 8647966944578766720) 4323983472289383360) ((appendWord (appendWord ((appendWord (262145 * 2^74) 1171221777213292545) * 2^58) 73201361075830788) 4398046511105) * 2^30) 0
abbrev sw60 := packW 1090523201 (appendWord ((appendWord 1 18442240474082189311) * 2^14) 8191) (appendWord (appendWord 2228496 612564325240995976) 306282162620497988) ((appendWord ((appendWord ((appendWord 1143492159995908 4398046511169) * 2^62) 1074008065) * 2^20) 4398046511105) * 2^24) 0
abbrev sw61 := packW 4362092804 ((appendWord 1 18442240474082189311) * 2^39) (appendWord (appendWord 37786116 10386568632395122946) 5193284316197561473) ((appendWord ((appendWord ((appendWord ((appendWord 4 1153202979600334849) * 2^20) 4467839733761) * 2^20) 1) * 2^20) 4398046511105) * 2^18) 0
abbrev sw62 := packW 8724185608 ((appendWord 9006099743113216 4503049871564799) * 2^13) (appendWord (appendWord 67641409 146384857134796832) 9296564465422174224) ((appendWord (appendWord ((appendWord 17592186044416 1170935903133106177) * 2^40) 1143766971842564) 285873023221761) * 2^96) 0
abbrev sw63 := packW 17448371216 (4503049871564799 * 2^104) (appendWord (appendWord 8717352 2396207507560366612) 1198103753780183306) ((appendWord ((appendWord ((appendWord ((appendWord 1065216 1090785345) * 2^38) 4161) * 2^26) 16777217) * 2^14) 4398046511105) * 2^12) 0
abbrev sx86 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901415209512 11712218459565236878) 1756832768924719201) 9662651715062628888) 7027313204272849286) 1756546826091235425),[sw56,sw57,sw58,sw59,sw60,sw61,sw62,sw63]⟩
abbrev sw64 := packW 65498251264 (67108863 * 2^130) ((appendWord (appendWord 229404 63058092304220174) 31529046152110087) * 2^10) (appendWord (appendWord ((appendWord ((appendWord 68174084 1171221845949812801) * 2^44) 17043521) * 2^22) 4) 1170935903116328961) 0
abbrev sx87 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160056517949752856 7027331075767050894) 1774847167450978401) 9662580229358585384) 7099370802605744770) 585610924048648288),[sw56,sw57,sw58,sw64,sw60,sw61,sw62,sw63]⟩
abbrev sx88 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155554000654140952 7027331075765985674) 2909758671578077282) 9662580229354390056) 7027313479150772610) 585610991694383200),[sw56,sw57,sw59,sw64,sw60,sw61,sw62,sw63]⟩
abbrev sx89 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155623269890886168 7028456975672828298) 2928050148091504737) 9662581328865952280) 7027313204273897858) 585615321021417568),[sw56,sw58,sw59,sw64,sw60,sw61,sw62,sw63]⟩
abbrev sx90 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901411014168 7099388669803913610) 1756832837644458081) 9662650598098502168) 11640142714860233090) 585892397951617120),[sw57,sw58,sw59,sw64,sw60,sw61,sw62,sw63]⟩
abbrev sx91 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901142513176 7027331075765985674) 1756832768924719201) 9662580229354324504) 7027313204272849282) 585610922974906464),[sw56,sw57,sw58,sw59,sw64,sw60,sw61,sw62,sw63]⟩
abbrev sw65 := packW 34896742432 (4503049871564799 * 2^26) (appendWord (appendWord 152062082 4905018751378269249) 2452509375689134624) (appendWord ((appendWord ((appendWord ((appendWord 1143771265761280 16777217) * 2^38) 1) * 2^20) 1171221776139554881) * 2^8) 64) 0
abbrev sx92 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151049301787839016 11785419824868926090) 1756832768924719202) 9955385690573275656) 2343569591873577094) 1774561224600721441),[sw56,sw57,sw58,sw59,sw60,sw61,sw62,sw65]⟩
abbrev sx93 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552918322382360 7100532441070740106) 1774847167450978402) 9955314204869232152) 2415627190206472578) 603625322558134304),[sw56,sw57,sw58,sw64,sw60,sw61,sw62,sw65]⟩
abbrev sx94 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151050401026770456 7100532441069674886) 2909758671578077283) 9955314204865036824) 2343569866751500418) 603625390203869216),[sw56,sw57,sw59,sw64,sw60,sw61,sw62,sw65]⟩
abbrev sx95 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151119670263515672 7101658340976517510) 2928050148091504738) 9955315304376599048) 2343569591874625666) 603629719530903584),[sw56,sw58,sw59,sw64,sw60,sw61,sw62,sw65]⟩
abbrev sx96 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151049301783643672 7172590035107602822) 1756832837644458082) 9955384573609148936) 6956399102460960898) 603906796461103136),[sw57,sw58,sw59,sw64,sw60,sw61,sw62,sw65]⟩
abbrev sx97 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151049301515142680 7100532441069674886) 1756832768924719202) 9955314204864971272) 2343569591873577090) 603625321484392480),[sw56,sw57,sw58,sw59,sw64,sw60,sw61,sw62,sw65]⟩
abbrev sx98 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481415979534904 16323904482220483466) 1756832768924985505) 9667155331601499656) 2342443696194592902) 1756546826091235361),[sw56,sw57,sw58,sw59,sw60,sw61,sw63,sw65]⟩
abbrev sx99 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 159985032514078248 11639017098422297482) 1774847167451244705) 9667083845897456152) 2414501294527488386) 585610924048648224),[sw56,sw57,sw58,sw64,sw60,sw61,sw63,sw65]⟩
abbrev sx100 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155482515218466344 11639017098421232262) 2909758671578343586) 9667083845893260824) 2342443971072516226) 585610991694383136),[sw56,sw57,sw59,sw64,sw60,sw61,sw63,sw65]⟩
abbrev sx101 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155551784455211560 11640142998328074886) 2928050148091771041) 9667084945404823048) 2342443696195641474) 585615321021417504),[sw56,sw58,sw59,sw64,sw60,sw61,sw63,sw65]⟩
abbrev sx102 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481415975339560 11711074692459160198) 1756832837644724385) 9667154214637372936) 6955273206781976706) 585892397951617056),[sw57,sw58,sw59,sw64,sw60,sw61,sw63,sw65]⟩
abbrev sx103 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481415706838568 11639017098421232262) 1756832768924985505) 9667083845893195272) 2342443696194592898) 585610922974906400),[sw56,sw57,sw58,sw59,sw64,sw60,sw61,sw63,sw65]⟩
abbrev sx104 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816352230952 16323904752803439242) 1756832838734715041) 9950882090945905160) 2342443966777532550) 2909468330698344481),[sw56,sw57,sw58,sw59,sw60,sw62,sw63,sw65]⟩
abbrev sx105 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481432886774296 11639017369005253258) 1774847237260974241) 9950810605241861656) 2414501565110428034) 1738532428655757344),[sw56,sw57,sw58,sw64,sw60,sw62,sw63,sw65]⟩
abbrev sx106 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150978915591162392 11639017369004188038) 2909758741388073122) 9950810605237666328) 2342444241655455874) 1738532496301492256),[sw56,sw57,sw59,sw64,sw60,sw62,sw63,sw65]⟩
abbrev sx107 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151048184827907608 11640143268911030662) 2928050217901500577) 9950811704749228552) 2342443966778581122) 1738536825628526624),[sw56,sw58,sw59,sw64,sw60,sw62,sw63,sw65]⟩
abbrev sx108 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816348035608 11711074963042115974) 1756832907454453921) 9950880973981778440) 6955273477364916354) 1738813902558726176),[sw57,sw58,sw59,sw64,sw60,sw62,sw63,sw65]⟩
abbrev sx109 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816079534616 11639017369004188038) 1756832838734715041) 9950810605237600776) 2342443966777532546) 1738532427582015520),[sw56,sw57,sw58,sw59,sw64,sw60,sw62,sw63,sw65]⟩
abbrev sx110 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816624794168 11712236051685221002) 1757118641947940961) 9662651714794194440) 7026204896550985866) 1756546826108012577),[sw56,sw57,sw58,sw59,sw61,sw62,sw63,sw65]⟩
abbrev sx111 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481433159337512 7027348667887035018) 1775133040474200161) 9662580229090150936) 7098262494883881350) 585610924065425440),[sw56,sw57,sw58,sw64,sw61,sw62,sw63,sw65]⟩
abbrev sx112 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150978915863725608 7027348667885969798) 2910044544601299042) 9662580229085955608) 7026205171428909190) 585610991711160352),[sw56,sw57,sw59,sw64,sw61,sw62,sw63,sw65]⟩
abbrev sx113 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151048185100470824 7028474567792812422) 2928336021114726497) 9662581328597517832) 7026204896552034438) 585615321038194720),[sw56,sw58,sw59,sw64,sw61,sw62,sw63,sw65]⟩
abbrev sx114 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816620598824 7099406261923897734) 1757118710667679841) 9662650597830067720) 11639034407138369670) 585892397968394272),[sw57,sw58,sw59,sw64,sw61,sw62,sw63,sw65]⟩
abbrev sx115 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816352097832 7027348667885969798) 1757118641947940961) 9662580229085890056) 7026204896550985862) 585610922991683616),[sw56,sw57,sw58,sw59,sw64,sw61,sw62,sw63,sw65]⟩
abbrev sx116 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816352164392 11712218459498128010) 1756832768924719201) 9662651714794193416) 2342443691899625606) 1756546826091235361),[sw56,sw57,sw58,sw59,sw60,sw61,sw62,sw63,sw65]⟩
abbrev sx117 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155481432886707736 7027331075699942026) 1774847167450978401) 9662580229090149912) 2414501290232521090) 585610924048648224),[sw56,sw57,sw58,sw64,sw60,sw61,sw62,sw63,sw65]⟩
abbrev sx118 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150978915591095832 7027331075698876806) 2909758671578077282) 9662580229085954584) 2342443966777548930) 585610991694383136),[sw56,sw57,sw59,sw64,sw60,sw61,sw62,sw63,sw65]⟩
abbrev sx119 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 151048184827841048 7028456975605719430) 2928050148091504737) 9662581328597516808) 2342443691900674178) 585615321021417504),[sw56,sw58,sw59,sw64,sw60,sw61,sw62,sw63,sw65]⟩
abbrev sx120 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816347969048 7099388669736804742) 1756832837644458081) 9662650597830066696) 6955273202487009410) 585892397951617056),[sw57,sw58,sw59,sw64,sw60,sw61,sw62,sw63,sw65]⟩
abbrev sx121 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 150977816079468056 7027331075698876806) 1756832768924719201) 9662580229085889032) 2342443691899625602) 585610922974906400),[sw56,sw57,sw58,sw59,sw64,sw60,sw61,sw62,sw63,sw65]⟩
abbrev ey491 : List St := [sx86,sx87,sx88,sx89,sx90,sx91,sx92,sx93,sx94,sx95,sx96,sx97,sx98,sx99,sx100,sx101,sx102,sx103,sx104,sx105,sx106,sx107,sx108,sx109,sx110,sx111,sx112,sx113,sx114,sx115,sx116,sx117,sx118,sx119,sx120,sx121]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy491 : rootsFor 66521915261 11 qy491 (inpA 4095) [] = ey491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa131 : vy491 11 ((ey491.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa132 : vy491 11 ((ey491.drop 7).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa133 : vy491 11 ((ey491.drop 19).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa134 : vy491 11 ((ey491.drop 25).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa135 : vy491 11 ((ey491.drop 31).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa136 : vy491 11 ((ey491.drop 34).take 1) := by decide +kernel
abbrev fb17 := (ey491.drop 35)
abbrev svfb17 : List St := [sx121]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb17 : fb17 = svfb17 := by decide +kernel
abbrev fc17 := uy491 10 svfb17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa138 : vy491 10 ((fc17.drop 0).take 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa139 : vy491 10 (fc17.drop 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa140 : vy491 10 fc17 := (flink fc17 0 19 fa138 fa139)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa137 : vy491 11 fb17 := shTransfer (p := vy491 11) shfb17 (@fstep 66521915261 qy491 8 svfb17 (by decide +kernel) fa140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa141 : vy491 11 ey491 := (flink ey491 0 7 fa131 (flink ey491 7 12 fa132 (flink ey491 19 6 fa133 (flink ey491 25 6 fa134 (flink ey491 31 3 fa135 (flink ey491 34 1 fa136 fa137))))))
abbrev qy350 : List (ℕ × ℕ) := [(755161965,9),(251720655,8),(721599211,8),(771943342,8),(788721711,8),(788724672,8),(62415,7),(162279,7),(218157901,7),(251719695,7),(251720640,7),(620910949,7),(688036457,7),(738380588,7),(755159085,7),(755161920,7),(54093,6),(153957,6),(218157069,6),(218157888,6),(688036416,6),(738377772,6),(178923,6),(191406,6),(721596459,6),(754977645,6),(771943296,6),(29127,5),(45771,5),(58254,5),(145635,5),(158118,5),(170601,5),(183084,5),(184365,5),(187200,5),(151032393,5),(184594443,5),(201376524,5),(234939264,5),(620759397,5),(620908581,5),(620910912,5),(845,4),(2405,4),(20805,4),(37449,4),(49932,4),(53261,4),(54080,4),(137313,4),(149796,4),(151589,4),(153920,4),(170560,4),(180268,4),(151031817,4),(151032384,4),(201375756,4),(201376512,4),(218157056,4),(325,3),(37440,3)]
abbrev vy350 := fl 788724719 qy350
abbrev uy350 := fk 788724719 qy350
abbrev sw66 := packW 47 8589934591 (appendWord 50356236 108139193397417987) ((appendWord ((appendWord ((appendWord ((appendWord 16388 1153202980674076673) * 2^20) 4398063288321) * 2^32) 4398046511169) * 2^20) 1152921505680588801) * 2^30) 0
abbrev sw67 := packW 3008 73786976286248271872 (appendWord 201424944 432556773589671948) ((appendWord ((appendWord ((appendWord ((appendWord 256 1153207377646845953) * 2^20) 4398046773249) * 2^32) 68719738881) * 2^20) 1152921505680588801) * 2^24) 0
abbrev sw68 := packW 192512 (4194303 * 2^66) (appendWord 1879966144 4037196553503604848) ((appendWord ((appendWord 4611686018427387904 17039361) * 2^26) 1) * 2^150) 0
abbrev sw69 := packW 16781377 (appendWord 8188 2047) (appendWord 2215674384 4758124509486391428) ((appendWord ((appendWord ((appendWord ((appendWord 260 281474993487873) * 2^20) 69793218561) * 2^8) 1153202980657303553) * 2^44) 1152921504606846977) * 2^18) 0
abbrev sw70 := packW 67125508 (36011204832921599 * 2^33) (appendWord 8627701769 81104395048063490) ((appendWord ((appendWord ((appendWord ((appendWord 4294967300 1153202979600334849) * 2^20) 1090519041) * 2^8) 1153202979600338945) * 2^44) 1152921504606846977) * 2^12) 0
abbrev sw71 := packW 134251016 ((appendWord 16769024 17583596111871) * 2^11) (appendWord 537133184 1153484729572458528) ((appendWord ((appendWord ((appendWord 4611686018427404548 1152921505697370177) * 2^14) 17039361) * 2^56) 1152921504623624193) * 2^42) 0
abbrev sw72 := packW 537004064 73750947506404982784 (appendWord 18262528258 2324992658044486720) (appendWord ((appendWord (appendWord (appendWord (appendWord 1065220 1171217378093039681) 292804361703130128) 4683743612465332484) 266241) * 2^32) 1171217446812516416) 0
abbrev sx122 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160126869786758712 16397105843297379214) 2928050215754545379) 9955385690304907816) 7027331354871751046) 585896864717604896),[sw66,sw67,sw68,sw69,sw70,sw71,sw72]⟩
abbrev sw73 := packW 788529152 (2047 * 2^88) (appendWord 32227991043 13868851553218856832) ((appendWord (appendWord (appendWord ((appendWord 1143492092887300 1171221845949812801) * 2^30) 71485708370960) 4611686297600262148) 1152921504606847041) * 2^36) 0
abbrev sx123 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155623270159387176 11712218459498128270) 2928331690730989730) 9662580229094344216) 7027331075698876806) 585892397951617056),[sw66,sw67,sw73,sw69,sw70,sw71,sw72]⟩
abbrev sx124 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155554001195339304 11784276057831023242) 2946064615337506978) 9662580229090215448) 11639034686313357702) 603906796477876256),[sw66,sw68,sw73,sw69,sw70,sw71,sw72]⟩
abbrev sx125 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 160057617738271288 16323904752803422858) 4080976118407899298) 9662580229358585368) 7100514569710756230) 1738813903632205856),[sw67,sw68,sw73,sw69,sw70,sw71,sw72]⟩
abbrev sx126 : St := ⟨0,(appendWord (appendWord (appendWord (appendWord (appendWord 155552901415209512 11712218459498128010) 2928050215754279074) 9662580229090149912) 7027331075698876806) 585892397951617056),[sw66,sw67,sw68,sw73,sw69,sw70,sw71,sw72]⟩
abbrev ey350 : List St := [sx122,sx123,sx124,sx125,sx126]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy350 : rootsFor 788724719 9 qy350 (inpA 4095) [] = ey350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa142 : vy350 9 ((ey350.drop 0).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa143 : vy350 9 (ey350.drop 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa144 : vy350 9 ey350 := (flink ey350 0 4 fa142 fa143)
abbrev qy635 : List (ℕ × ℕ) := [(788724719,10),(66521915261,12),(33294251999,12),(64356093691,11),(65514495869,12),(453095451,7),(14114165,9),(460173312,7),(30534649600,8),(251719695,7),(29451091968,7),(511303680,7),(1056698302,11),(33814343711,11),(251720640,7)]
abbrev vy635 := fl 68719476735 qy635
abbrev uy635 := fk 68719476735 qy635
abbrev sw74 := packW 4095 (2^132 - 1) (appendWord (appendWord (appendWord (appendWord 67645751040 70931711042523072) 17732927760630768) 4433231940157692) 1108307985039423) 74939902197491564544 0
abbrev sw75 := packW 63 73786976294838206463 (appendWord (appendWord (appendWord (appendWord 7516194560 7881301226947008) 1970325306736752) 492581326684188) 123145331671047) (4398063550529 * 2^42) 0
abbrev sw76 := packW 258048 ((2^66 - 1) * 2^132) (appendWord ((appendWord (appendWord (appendWord 1879048640 1970325306736752) 492581326684188) 123145331671047) * 2^8) 7881301226947008) 1152921504607109120 0
abbrev sw77 := packW 16515072 (17592186044415 * 2^198) ((appendWord (appendWord (appendWord (appendWord 16106131200 16888502629172160) 4222125657293040) 1055531414323260) 263882853580815) * 2^9) (appendWord 1048576 18295874559934529) 0
abbrev sw78 := packW 67645734912 (17592186044415 * 2^264) ((appendWord (appendWord (appendWord (appendWord 16106131200 16888502629172160) 4222125657293040) 1055531414323260) 263882853580815) * 2^18) (appendWord 1048836 18018866349211649) 0
abbrev sw79 := packW 1090785345 (appendWord ((appendWord (4194303 * 2^68) 4194303) * 2^68) 4194303) (appendWord (appendWord (appendWord ((appendWord 18270392580 19157895169967169) * 2^9) 2452210581755797632) 613052645438949408) 153263161359737352) (17039361 * 2^48) 0
abbrev sw80 := packW 4363141380 ((appendWord 70368727400448 4194303) * 2^66) (appendWord (appendWord (appendWord (appendWord 600335639380514 2308244892937224328) 9800433260089081890) 2450108315022270472) 9835899115610343426) 1152925903727362048 0
abbrev sw81 := packW 8726282760 ((appendWord (appendWord ((appendWord 3 18446726481527701503) * 2^48) 16777212) 4194303) * 2^22) (appendWord (appendWord (appendWord (appendWord 1126037614264384 144396697479421968) 36099174369855492) 9024793592463873) 2256198398115968) 68719476736 0
abbrev sw82 := packW 17452565520 ((appendWord (appendWord 15 18446673704965373955) 18446726481527701503) * 2^176) (appendWord (appendWord (appendWord (appendWord 70407415669764 40549998500251905) 10137499625062976) 4614220393333653648) 1153555098333413412) (appendWord 1048576 18014398509481985) 0
abbrev sw83 := packW 34905131040 ((appendWord 16777212 4194303) * 2^44) ((appendWord (appendWord (appendWord (appendWord 9364104679680 9818975428600693824) 2454743857150173456) 613685964287543364) 153421491071885841) * 2^8) ((appendWord 260 18300341326184449) * 2^12) 0
abbrev sx127 : St := ⟨4095,(appendWord 34087042 603625460013860896),[sw74,sw75,sw76,sw77,sw78,sw79,sw80,sw81,sw82,sw83]⟩
abbrev sw84 := packW 16515135 (appendWord (appendWord (17592186044415 * 2^70) 3) 18446744073709551615) (appendWord (appendWord (appendWord (appendWord 8253855368960 8654794647363092928) 2163698661840773232) 540924665460193308) 135231166365048327) (68719476737 * 2^48) 0
abbrev sw85 := packW 4032 ((2^66 - 1) * 2^66) (appendWord (appendWord (appendWord ((appendWord 117440540 123145331671047) * 2^9) 15762602453894016) 3940650613473504) 985162653368376) (281544786710529 * 2^30) 0
abbrev sx128 : St := ⟨16515135,(appendWord 34087042 603625460013860896),[sw84,sw75,sw85,sw76,sw78,sw79,sw80,sw81,sw82,sw83]⟩
abbrev sw86 := packW 4363141439 (appendWord (appendWord 281474909601792 16777215) 18446744073709551615) (appendWord (appendWord (appendWord (appendWord 600341008090914 2313874393813615048) 9801840635308179570) 2450460158827044892) 9835987076561537031) 1152925902653358080 0
abbrev sx129 : St := ⟨4363141439,maskWord307,[sw86,sw85,sw76,sw77,sw78,sw79,sw81,sw82,sw83]⟩
abbrev sw87 := packW 8726282815 (appendWord (appendWord ((appendWord 3 18446726481527701503) * 2^70) 70368727400451) 18446744073709551615) (appendWord (appendWord (appendWord (appendWord 1126045130458944 152277998706368976) 38069499676592244) 9517374919148061) 2379343729787015) 0 0
abbrev sx130 : St := ⟨8726282815,maskWord310,[sw87,sw81,sw85,sw76,sw77,sw78,sw79,sw80,sw82,sw83]⟩
abbrev sw88 := packW 17452565567 (appendWord (appendWord ((appendWord (appendWord 15 18446673704965373955) 18446726481527701503) * 2^48) 3) 18446744073709551615) (appendWord (appendWord (appendWord (appendWord 70410636896004 43927699026086337) 10981924756521584) 4614431499616518300) 1153607874904129575) (2^84) 0
abbrev sx131 : St := ⟨17452565567,maskWord307,[sw88,sw85,sw76,sw77,sw78,sw79,sw80,sw81,sw83]⟩
abbrev sw89 := packW 1090789313 (appendWord (appendWord (appendWord (4194303 * 2^72) 67108863) 18446744073709551612) 4194303) (appendWord (appendWord (appendWord ((appendWord 18371055900 19263448311399495) * 2^9) 2465721383859135360) 616430345964783840) 154107586491195960) 73786976294838206464 0
abbrev sx132 : St := ⟨4363141439,maskWord307,[sw86,sw89,sw76,sw77,sw78,sw81,sw82,sw83]⟩
abbrev sw90 := packW 34905258016 ((appendWord (appendWord 67108863 18446744073709551612) 4194303) * 2^44) (appendWord (appendWord (appendWord (appendWord 2397416956477576 5116688530932002850) 1279172132733000712) 9543165070038025986) 2385791267509506496) 1152921504606846976 0
abbrev sx133 : St := ⟨34905258016,maskWord307,[sw90,sw89,sw75,sw77,sw78,sw80,sw81,sw82]⟩
abbrev sx134 : St := ⟨1090789313,maskWord307,[sw89,sw75,sw76,sw77,sw78,sw80,sw81,sw82,sw83]⟩
abbrev sw91 := packW 8726286280 ((appendWord (appendWord ((appendWord 3 18446726481527701503) * 2^48) 70368744177663) 18446726481527701503) * 2^22) (appendWord (appendWord (appendWord (appendWord 1126097743820864 207447107294998032) 51861776823749508) 12965444205937377) 3241361051484344) 0 0
abbrev sx135 : St := ⟨8726286280,maskWord310,[sw91,sw81,sw75,sw76,sw77,sw78,sw79,sw80,sw82,sw83]⟩
abbrev sw92 := packW 17452568528 ((appendWord (appendWord (appendWord 1125899638407168 281474909601807) 18446673704965373955) 18446744073709551615) * 2^66) (appendWord (appendWord (appendWord (appendWord 70433185479684 67571602706927361) 16892900676731840) 4615909243596570864) 1153977310899142716) 18014398509481984 0
abbrev sx136 : St := ⟨17452568528,maskWord307,[sw92,sw75,sw76,sw77,sw78,sw79,sw80,sw81,sw83]⟩
abbrev sw93 := packW 528222175 (appendWord (appendWord ((2^66 - 1) * 2^70) 70368744177660) 17592186044415) (appendWord (appendWord (appendWord (appendWord 135857364156167 13329562961450864577) 17167448795644879856) 8903548217338607868) 2225887054334651967) 0 0
abbrev sw94 := packW 68191254560 ((appendWord (appendWord (appendWord (17592186044415 * 2^28) 67108863) 18446744073709551612) 4194303) * 2^44) (appendWord (appendWord (appendWord (appendWord 4367742263214328 5117181112258687038) 1279295278064671759) 9543195856370943747) 16220857019374899648) 0 0
abbrev sx137 : St := ⟨528222175,(appendWord 35135622 603911333037082656),[sw93,sw94,sw90,sw75,sw85,sw77,sw79,sw80,sw81,sw82]⟩
abbrev sx138 : St := ⟨68191254560,(appendWord 35135622 603911333037082656),[sw94,sw90,sw75,sw85,sw77,sw79,sw80,sw81,sw82]⟩
abbrev sx139 : St := ⟨34905258016,maskWord307,[sw90,sw75,sw85,sw77,sw78,sw79,sw80,sw81,sw82]⟩
abbrev sw95 := packW 1107038273 (appendWord ((appendWord (appendWord 67108848 70368744177660) 4194303) * 2^68) 4194303) (appendWord (appendWord (appendWord ((appendWord 33302781700 34920497623861185) * 2^9) 4469823695854231680) 1117455923963557920) 279363980990889480) 281474976710656 0
abbrev sx140 : St := ⟨1107038273,maskWord307,[sw95,sw75,sw85,sw76,sw78,sw80,sw81,sw82,sw83]⟩
abbrev sw96 := packW 4378607876 ((appendWord ((appendWord 16777215 18446726481527701503) * 2^24) 4194303) * 2^66) (appendWord (appendWord (appendWord (appendWord 606382954775074 8649314680103731336) 11385700706880708642) 2846425176720177160) 9934978331034820098) 1073741824 0
abbrev sx141 : St := ⟨4378607876,maskWord307,[sw96,sw75,sw85,sw76,sw78,sw79,sw81,sw82,sw83]⟩
abbrev sw97 := packW 8740700680 ((appendWord (appendWord ((2^66 - 1) * 2^48) 16777212) 4194303) * 2^22) (appendWord (appendWord (appendWord (appendWord 1134283953438784 8791310043615567888) 2197827510903891972) 549456877725972993) 137364219431493248) 0 0
abbrev sx142 : St := ⟨8740700680,maskWord310,[sw97,sw81,sw75,sw85,sw76,sw78,sw79,sw80,sw82,sw83]⟩
abbrev sw98 := packW 9817068105 (appendWord ((appendWord (appendWord (appendWord 63 18446744073642442767) 18446673704965373955) 18446726481527701503) * 2^24) 17592186044415) (appendWord (appendWord (appendWord (appendWord 1135392055265344 9953239024502612496) 2488309756125653124) 622077439031413281) 155519359757853320) 0 0
abbrev sx143 : St := ⟨9817068105,maskWord310,[sw98,sw81,sw75,sw85,sw76,sw77,sw78,sw80,sw82,sw83]⟩
abbrev sw99 := packW 13089424140 ((appendWord (appendWord (appendWord 1125899638407231 18446462598799949808) 16777215) 18446726481527701503) * 2^22) (appendWord (appendWord (appendWord (appendWord 1726373253644898 2452641590416646296) 9836532434458937382) 2459133108614734345) 9838155314008459394) 0 0
abbrev sx144 : St := ⟨13089424140,maskWord310,[sw99,sw81,sw75,sw85,sw76,sw77,sw78,sw79,sw82,sw83]⟩
abbrev sx145 : St := ⟨0,maskWord307,[sw75,sw85,sw76,sw77,sw78,sw79,sw80,sw81,sw82,sw83]⟩
abbrev ey635 : List St := [sx145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy635 : rootsFor 68719476735 13 qy635 (inpA 4095) [] = ey635 := by decide +kernel
abbrev fb18 := ey635
abbrev svfb18 : List St := [sx145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb18 : fb18 = svfb18 := by decide +kernel
abbrev fc18 := uy635 12 svfb18
abbrev fb19 := ((fc18.drop 0).take 1)
abbrev svfb19 : List St := [sx127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb19 : fb19 = svfb19 := by decide +kernel
abbrev fc19 := uy635 11 svfb19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa147 : vy635 11 ((fc19.drop 0).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa148 : vy635 11 (fc19.drop 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa149 : vy635 11 fc19 := (flink fc19 0 14 fa147 fa148)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa146 : vy635 12 fb19 := shTransfer (p := vy635 12) shfb19 (@fstep 68719476735 qy635 9 svfb19 (by decide +kernel) fa149)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa150 : vy635 12 ((fc18.drop 1).take 1) := by decide +kernel
abbrev fb20 := ((fc18.drop 2).take 1)
abbrev svfb20 : List St := [sx128]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb20 : fb20 = svfb20 := by decide +kernel
abbrev fc20 := uy635 11 svfb20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa152 : vy635 11 ((fc20.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa153 : vy635 11 (fc20.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa154 : vy635 11 fc20 := (flink fc20 0 13 fa152 fa153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa151 : vy635 12 fb20 := shTransfer (p := vy635 12) shfb20 (@fstep 68719476735 qy635 9 svfb20 (by decide +kernel) fa154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa155 : vy635 12 ((fc18.drop 3).take 1) := by decide +kernel
abbrev fb21 := ((fc18.drop 4).take 1)
abbrev svfb21 : List St := [sx129]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb21 : fb21 = svfb21 := by decide +kernel
abbrev fc21 := uy635 11 svfb21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa157 : vy635 11 ((fc21.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa158 : vy635 11 ((fc21.drop 6).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa159 : vy635 11 (fc21.drop 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa160 : vy635 11 fc21 := (flink fc21 0 6 fa157 (flink fc21 6 1 fa158 fa159))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa156 : vy635 12 fb21 := shTransfer (p := vy635 12) shfb21 (@fstep 68719476735 qy635 9 svfb21 (by decide +kernel) fa160)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa161 : vy635 12 ((fc18.drop 5).take 1) := by decide +kernel
abbrev fb22 := ((fc18.drop 6).take 1)
abbrev svfb22 : List St := [sx130]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb22 : fb22 = svfb22 := by decide +kernel
abbrev fc22 := uy635 11 svfb22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa163 : vy635 11 ((fc22.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa164 : vy635 11 ((fc22.drop 8).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa165 : vy635 11 ((fc22.drop 10).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa166 : vy635 11 (fc22.drop 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa167 : vy635 11 fc22 := (flink fc22 0 8 fa163 (flink fc22 8 2 fa164 (flink fc22 10 4 fa165 fa166)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa162 : vy635 12 fb22 := shTransfer (p := vy635 12) shfb22 (@fstep 68719476735 qy635 9 svfb22 (by decide +kernel) fa167)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa168 : vy635 12 ((fc18.drop 7).take 1) := by decide +kernel
abbrev fb23 := ((fc18.drop 8).take 1)
abbrev svfb23 : List St := [sx131]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb23 : fb23 = svfb23 := by decide +kernel
abbrev fc23 := uy635 11 svfb23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa170 : vy635 11 ((fc23.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa171 : vy635 11 (fc23.drop 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa172 : vy635 11 fc23 := (flink fc23 0 6 fa170 fa171)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa169 : vy635 12 fb23 := shTransfer (p := vy635 12) shfb23 (@fstep 68719476735 qy635 9 svfb23 (by decide +kernel) fa172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa173 : vy635 12 ((fc18.drop 9).take 1) := by decide +kernel
abbrev fb24 := ((fc18.drop 10).take 1)
abbrev svfb24 : List St := [sx134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb24 : fb24 = svfb24 := by decide +kernel
abbrev fc24 := uy635 11 svfb24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa175 : vy635 11 ((fc24.drop 0).take 5) := by decide +kernel
abbrev fb25 := ((fc24.drop 5).take 1)
abbrev svfb25 : List St := [sx132]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb25 : fb25 = svfb25 := by decide +kernel
abbrev fc25 := uy635 10 svfb25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa177 : vy635 10 ((fc25.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa178 : vy635 10 (fc25.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa179 : vy635 10 fc25 := (flink fc25 0 11 fa177 fa178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa176 : vy635 11 fb25 := shTransfer (p := vy635 11) shfb25 (@fstep 68719476735 qy635 8 svfb25 (by decide +kernel) fa179)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa180 : vy635 11 ((fc24.drop 6).take 4) := by decide +kernel
abbrev fb26 := ((fc24.drop 10).take 1)
abbrev svfb26 : List St := [sx133]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb26 : fb26 = svfb26 := by decide +kernel
abbrev fc26 := uy635 10 svfb26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa182 : vy635 10 ((fc26.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa183 : vy635 10 (fc26.drop 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa184 : vy635 10 fc26 := (flink fc26 0 9 fa182 fa183)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa181 : vy635 11 fb26 := shTransfer (p := vy635 11) shfb26 (@fstep 68719476735 qy635 8 svfb26 (by decide +kernel) fa184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa185 : vy635 11 ((fc24.drop 11).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa186 : vy635 11 (fc24.drop 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa187 : vy635 11 fc24 := (flink fc24 0 5 fa175 (flink fc24 5 1 fa176 (flink fc24 6 4 fa180 (flink fc24 10 1 fa181 (flink fc24 11 5 fa185 fa186)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa174 : vy635 12 fb24 := shTransfer (p := vy635 12) shfb24 (@fstep 68719476735 qy635 9 svfb24 (by decide +kernel) fa187)
abbrev fb27 := ((fc18.drop 11).take 1)
abbrev svfb27 : List St := [sx135]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb27 : fb27 = svfb27 := by decide +kernel
abbrev fc27 := uy635 11 svfb27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa189 : vy635 11 ((fc27.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa190 : vy635 11 ((fc27.drop 7).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa191 : vy635 11 ((fc27.drop 10).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa192 : vy635 11 (fc27.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa193 : vy635 11 fc27 := (flink fc27 0 7 fa189 (flink fc27 7 3 fa190 (flink fc27 10 10 fa191 fa192)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa188 : vy635 12 fb27 := shTransfer (p := vy635 12) shfb27 (@fstep 68719476735 qy635 9 svfb27 (by decide +kernel) fa193)
abbrev fb28 := ((fc18.drop 12).take 1)
abbrev svfb28 : List St := [sx136]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb28 : fb28 = svfb28 := by decide +kernel
abbrev fc28 := uy635 11 svfb28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa195 : vy635 11 ((fc28.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa196 : vy635 11 ((fc28.drop 7).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa197 : vy635 11 (fc28.drop 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa198 : vy635 11 fc28 := (flink fc28 0 7 fa195 (flink fc28 7 3 fa196 fa197))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa194 : vy635 12 fb28 := shTransfer (p := vy635 12) shfb28 (@fstep 68719476735 qy635 9 svfb28 (by decide +kernel) fa198)
abbrev fb29 := ((fc18.drop 13).take 1)
abbrev svfb29 : List St := [sx139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb29 : fb29 = svfb29 := by decide +kernel
abbrev fc29 := uy635 11 svfb29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa200 : vy635 11 ((fc29.drop 0).take 1) := by decide +kernel
abbrev fb30 := ((fc29.drop 1).take 1)
abbrev svfb30 : List St := [sx138]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb30 : fb30 = svfb30 := by decide +kernel
abbrev fc30 := uy635 10 svfb30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa202 : vy635 10 ((fc30.drop 0).take 5) := by decide +kernel
abbrev fb31 := (fc30.drop 5)
abbrev svfb31 : List St := [sx137]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb31 : fb31 = svfb31 := by decide +kernel
abbrev fc31 := uy635 9 svfb31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa204 : vy635 9 ((fc31.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa205 : vy635 9 ((fc31.drop 3).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa206 : vy635 9 (fc31.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa207 : vy635 9 fc31 := (flink fc31 0 3 fa204 (flink fc31 3 10 fa205 fa206))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa203 : vy635 10 fb31 := shTransfer (p := vy635 10) shfb31 (@fstep 68719476735 qy635 7 svfb31 (by decide +kernel) fa207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa208 : vy635 10 fc30 := (flink fc30 0 5 fa202 fa203)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa201 : vy635 11 fb30 := shTransfer (p := vy635 11) shfb30 (@fstep 68719476735 qy635 8 svfb30 (by decide +kernel) fa208)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa209 : vy635 11 (fc29.drop 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa210 : vy635 11 fc29 := (flink fc29 0 1 fa200 (flink fc29 1 1 fa201 fa209))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa199 : vy635 12 fb29 := shTransfer (p := vy635 12) shfb29 (@fstep 68719476735 qy635 9 svfb29 (by decide +kernel) fa210)
abbrev fb32 := ((fc18.drop 14).take 1)
abbrev svfb32 : List St := [sx140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb32 : fb32 = svfb32 := by decide +kernel
abbrev fc32 := uy635 11 svfb32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa212 : vy635 11 ((fc32.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa213 : vy635 11 (fc32.drop 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa214 : vy635 11 fc32 := (flink fc32 0 12 fa212 fa213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa211 : vy635 12 fb32 := shTransfer (p := vy635 12) shfb32 (@fstep 68719476735 qy635 9 svfb32 (by decide +kernel) fa214)
abbrev fb33 := ((fc18.drop 15).take 1)
abbrev svfb33 : List St := [sx141]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb33 : fb33 = svfb33 := by decide +kernel
abbrev fc33 := uy635 11 svfb33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa216 : vy635 11 ((fc33.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa217 : vy635 11 ((fc33.drop 9).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa218 : vy635 11 ((fc33.drop 13).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa219 : vy635 11 (fc33.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa220 : vy635 11 fc33 := (flink fc33 0 9 fa216 (flink fc33 9 4 fa217 (flink fc33 13 7 fa218 fa219)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa215 : vy635 12 fb33 := shTransfer (p := vy635 12) shfb33 (@fstep 68719476735 qy635 9 svfb33 (by decide +kernel) fa220)
abbrev fb34 := ((fc18.drop 16).take 1)
abbrev svfb34 : List St := [sx142]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb34 : fb34 = svfb34 := by decide +kernel
abbrev fc34 := uy635 11 svfb34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa222 : vy635 11 ((fc34.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa223 : vy635 11 ((fc34.drop 11).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa224 : vy635 11 (fc34.drop 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa225 : vy635 11 fc34 := (flink fc34 0 11 fa222 (flink fc34 11 6 fa223 fa224))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa221 : vy635 12 fb34 := shTransfer (p := vy635 12) shfb34 (@fstep 68719476735 qy635 9 svfb34 (by decide +kernel) fa225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa226 : vy635 12 ((fc18.drop 17).take 3) := by decide +kernel
abbrev fb35 := ((fc18.drop 20).take 1)
abbrev svfb35 : List St := [sx143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb35 : fb35 = svfb35 := by decide +kernel
abbrev fc35 := uy635 11 svfb35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa228 : vy635 11 ((fc35.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa229 : vy635 11 ((fc35.drop 7).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa230 : vy635 11 (fc35.drop 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa231 : vy635 11 fc35 := (flink fc35 0 7 fa228 (flink fc35 7 8 fa229 fa230))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa227 : vy635 12 fb35 := shTransfer (p := vy635 12) shfb35 (@fstep 68719476735 qy635 9 svfb35 (by decide +kernel) fa231)
abbrev fb36 := ((fc18.drop 21).take 1)
abbrev svfb36 : List St := [sx144]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb36 : fb36 = svfb36 := by decide +kernel
abbrev fc36 := uy635 11 svfb36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa233 : vy635 11 ((fc36.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa234 : vy635 11 (fc36.drop 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa235 : vy635 11 fc36 := (flink fc36 0 15 fa233 fa234)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa232 : vy635 12 fb36 := shTransfer (p := vy635 12) shfb36 (@fstep 68719476735 qy635 9 svfb36 (by decide +kernel) fa235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa236 : vy635 12 ((fc18.drop 22).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa237 : vy635 12 (fc18.drop 23) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa238 : vy635 12 fc18 := (flink fc18 0 1 fa146 (flink fc18 1 1 fa150 (flink fc18 2 1 fa151 (flink fc18 3 1 fa155 (flink fc18 4 1 fa156 (flink fc18 5 1 fa161 (flink fc18 6 1 fa162 (flink fc18 7 1 fa168 (flink fc18 8 1 fa169 (flink fc18 9 1 fa173 (flink fc18 10 1 fa174 (flink fc18 11 1 fa188 (flink fc18 12 1 fa194 (flink fc18 13 1 fa199 (flink fc18 14 1 fa211 (flink fc18 15 1 fa215 (flink fc18 16 1 fa221 (flink fc18 17 3 fa226 (flink fc18 20 1 fa227 (flink fc18 21 1 fa232 (flink fc18 22 1 fa236 fa237)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa145 : vy635 13 fb18 := shTransfer (p := vy635 13) shfb18 (@fstep 68719476735 qy635 10 svfb18 (by decide +kernel) fa238)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y31 : X 872418612 4095 3 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y135 : X 822086769 4095 3 := moveCond 181897 181905 false y31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y28 : X 872631552 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y134 : X 53435433009 4095 4 := moveCond 183113 181905 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y2 : X 14909496 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y118 : X 52613352561 4095 5 := moveCond 183053 186650 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y136 : X 53435436145 4095 6 := xx (cc y118 (cc y134 (cc y135 ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y323 : X 251720640 4095 6 := moveCond 183058 182985 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y17 : X 99864 4095 3 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y19 : X 229432 4095 3 := moveCond 186155 182041 true y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y18 : X 199728 4095 3 := moveCond 181896 182920 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y10 : X 183084 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y16 : X 14683704 4095 4 := moveCond 187165 186082 true y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y1 : X 245820 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y15 : X 12782640 4095 4 := moveCond 183085 182444 true y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y8 : X 249600 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y14 : X 6391320 4095 4 := moveCond 182040 182508 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y13 : X 14913024 4095 5 := moveCond 181897 181896 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y20 : X 14913080 4095 6 := xx (cc y2 (cc y13 (cc y14 (cc y15 (cc y16 (cc y17 (cc y18 (cc y19 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y234 : X 27263078425 4095 6 := moveCond 186666 187217 false y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y283 : X 453095451 4095 6 := moveCond 182944 182984 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y289 : X 29444124699 4095 7 := xx (cc y283 (cc y234 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y296 : X 29451202560 4095 7 := moveCond 181915 181900 false y289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y0 : X 15978240 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y25 : X 7456540 4095 6 := moveCond 182424 186220 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y63 : X 124830 4095 6 := moveCond 182946 187161 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y67 : X 7989150 4095 7 := xx (cc y63 (cc y25 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y163 : X 29451091995 4095 7 := moveCond 182116 181898 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y279 : X 426086425 4095 6 := moveCond 182489 186217 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y288 : X 27269632025 4095 7 := xx (cc y279 (cc y234 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y554 : X 51552190512 4095 3 := moveCond 187115 186504 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y553 : X 51539610672 4095 3 := moveCond 187208 182920 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y552 : X 21480080640 4095 3 := moveCond 186219 182472 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y551 : X 13634816 4095 3 := moveCond 186666 182544 true y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y550 : X 12586032 4095 3 := moveCond 181960 182920 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y124 : X 51552193584 4095 4 := moveCond 183085 186082 true y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y3 : X 13844532 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y457 : X 55834578228 4095 5 := moveCond 183140 182426 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y22 : X 13634868 4095 5 := moveCond 183140 182946 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y555 : X 55848209716 4095 6 := xx (cc y22 (cc y457 (cc y124 (cc y550 (cc y551 (cc y552 (cc y553 (cc y554 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y392 : X 956538432 4095 6 := moveCond 187101 183064 true y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y37 : X 1006882560 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y302 : X 755161920 4095 6 := moveCond 181896 181921 false y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y484 : X 1023663936 4095 7 := xx (cc y302 (cc y392 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y291 : X 14180208653 4095 7 := moveCond 182473 181963 true y484 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y77 : X 477216796 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y285 : X 221564941 4095 5 := moveCond 181899 181921 false y77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y215 : X 7720989 4095 6 := moveCond 181905 182633 false y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y286 : X 494260253 4095 7 := xx (cc y215 (cc y279 (cc y285 (cc y77 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y284 : X 460173339 4095 7 := moveCond 181924 181898 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y379 : X 39728601445 4095 6 := moveCond 187017 181923 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y52 : X 7989120 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y299 : X 620910949 4095 6 := moveCond 187209 181987 true y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y380 : X 40349358437 4095 7 := xx (cc y299 (cc y379 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y253 : X 8253471 4095 7 := moveCond 187164 186506 true y380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y290 : X 29451202587 4095 8 := xx (cc y284 (cc y288 (cc y289 ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y287 : X 528347167 4095 8 := xx (cc y253 (cc y284 (cc y286 ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y397 : X 22548665664 4095 4 := moveCond 187029 186009 false y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y578 : X 21480162560 4095 4 := moveCond 182432 181920 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y531 : X 9853248 4095 4 := moveCond 182408 182425 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y451 : X 220480 4095 4 := moveCond 181904 186009 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y445 : X 55834791168 4095 5 := moveCond 187209 181960 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y112 : X 52626197568 4095 5 := moveCond 186185 181905 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y357 : X 39728601408 4095 5 := moveCond 187209 182553 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y497 : X 22554084672 4095 5 := moveCond 186185 183001 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y21 : X 13847808 4095 5 := moveCond 181961 181960 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y540 : X 13048896 4095 5 := moveCond 181897 181905 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y563 : X 56922213696 4095 6 := moveCond 182560 182480 true y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y455 : X 56908537152 4095 6 := moveCond 183136 182552 true y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y534 : X 39738300736 4095 6 := moveCond 182442 186570 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y7 : X 15732540 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y506 : X 22554170688 4095 6 := moveCond 182560 181984 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y577 : X 14114112 4095 6 := moveCond 182416 186521 false y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y579 : X 56922430784 4095 8 := xx (cc y577 (cc y506 (cc y534 (cc y455 (cc y563 (cc y540 (cc y21 (cc y497 (cc y357 (cc y112 (cc y445 (cc y451 (cc y531 (cc y578 (cc y397 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y278 : X 31632773120 4095 8 := moveCond 186649 187117 true y579 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y246 : X 31625170973 4095 8 := moveCond 186073 186189 true y579 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y308 : X 170601 4095 4 := moveCond 181897 181905 false y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y225 : X 22554169365 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y307 : X 754977645 4095 5 := moveCond 181960 182032 true y225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y33 : X 738377772 4095 5 := moveCond 182410 182600 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y306 : X 688036416 4095 5 := moveCond 182418 182609 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y305 : X 218157888 4095 5 := moveCond 182546 187233 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y244 : X 218157069 4095 5 := moveCond 182538 182625 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y107 : X 7456512 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y304 : X 153957 4095 5 := moveCond 181915 187097 false y107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y303 : X 54093 4095 5 := moveCond 181915 182049 false y107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y301 : X 755159085 4095 6 := moveCond 181897 182049 false y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y27 : X 738380588 4095 6 := moveCond 187229 183083 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y300 : X 688036457 4095 6 := moveCond 187101 182059 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y298 : X 218157901 4095 6 := moveCond 181977 187115 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y309 : X 755161965 4095 8 := xx (cc y298 (cc y299 (cc y300 (cc y27 (cc y301 (cc y302 (cc y303 (cc y304 (cc y244 (cc y305 (cc y306 (cc y33 (cc y307 (cc y308 (cc y10 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y228 : X 31146233885 4095 8 := moveCond 182496 181960 true y309 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y260 : X 25776193560 4095 4 := moveCond 182496 181985 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y259 : X 22554083349 4095 4 := moveCond 182049 186705 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y204 : X 20406075411 4095 4 := moveCond 181922 186705 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y258 : X 13962051597 4095 4 := moveCond 182473 182417 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y176 : X 11814043659 4095 4 := moveCond 182482 182417 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y257 : X 9666072585 4095 4 := moveCond 181961 182561 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y227 : X 7720960 4095 4 := moveCond 181968 187177 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y72 : X 6922266 4095 4 := moveCond 181984 183009 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y256 : X 5058579 4095 4 := moveCond 181922 182945 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y248 : X 2928651 4095 4 := moveCond 182426 183073 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y226 : X 118813 4095 4 := moveCond 181905 187241 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y69 : X 12249984 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y255 : X 6123543 4095 5 := moveCond 181905 186571 false y69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y254 : X 24702185495 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y224 : X 30064885788 4095 5 := moveCond 187016 182920 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y211 : X 26850099225 4095 5 := moveCond 186185 181905 false y107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y223 : X 13962104832 4095 5 := moveCond 187035 182945 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y5 : X 7454748 4095 5 := moveCond 182427 186209 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y222 : X 6656025 4095 5 := moveCond 181897 181905 false y107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y221 : X 3461133 4095 5 := moveCond 181962 182625 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y220 : X 31146233856 4095 6 := moveCond 186197 182441 false y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y219 : X 31146115101 4095 6 := moveCond 186185 181905 false y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y218 : X 31138631709 4095 6 := moveCond 187029 187049 false y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y217 : X 30072225820 4095 6 := moveCond 182496 181985 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y159 : X 28998107163 4095 6 := moveCond 186185 181898 false y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y216 : X 13962104845 4095 6 := moveCond 182473 182561 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y88 : X 7987230 4095 6 := moveCond 183060 187147 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y252 : X 7188507 4095 6 := moveCond 181897 181898 false y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y251 : X 3993615 4095 6 := moveCond 183056 187144 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y261 : X 33294250015 4095 9 := xx (cc y228 (cc y253 (cc y251 (cc y252 (cc y215 (cc y88 (cc y216 (cc y159 (cc y217 (cc y218 (cc y219 (cc y220 (cc y221 (cc y222 (cc y5 (cc y223 (cc y211 (cc y224 (cc y254 (cc y255 (cc y225 (cc y226 (cc y248 (cc y256 (cc y72 (cc y227 (cc y257 (cc y176 (cc y258 (cc y204 (cc y259 (cc y260 ee)))))))))))))))))))))))))))))))) (@fdone 33294250015 9 4095 [] qy261 (by decide +kernel) (shTransfer (p := vy261 9) shy261 fa4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y247 : X 31632773149 4095 9 := xx (cc y228 (cc y246 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y297 : X 33814343711 4095 10 := xx (cc y247 (cc y261 (cc y228 (cc y246 (cc y278 (cc y287 (cc y290 (cc y253 (cc y284 (cc y286 (cc y291 (cc y288 (cc y289 (cc y163 (cc y296 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y64 : X 158118 4095 4 := moveCond 186192 187171 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y61 : X 58254 4095 4 := moveCond 182480 187171 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y80 : X 771943296 4095 5 := moveCond 182408 181896 false y69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y68 : X 191406 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y108 : X 973319866 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y39 : X 939757056 4095 5 := moveCond 182418 187208 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y34 : X 939753528 4095 5 := moveCond 182410 187208 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y44 : X 477216768 4095 5 := moveCond 182034 182600 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y38 : X 469878528 4095 5 := moveCond 182546 187208 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y4 : X 11714604 4095 5 := moveCond 181898 182600 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y9 : X 216372 4095 5 := moveCond 186669 186723 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y11 : X 116508 4095 5 := moveCond 182555 186723 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y49 : X 1022607360 4095 6 := moveCond 186644 183003 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y36 : X 1006878780 4095 6 := moveCond 187229 183065 true y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y106 : X 954437120 4095 6 := moveCond 186136 187112 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y43 : X 954433592 4095 6 := moveCond 186136 187113 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y105 : X 886263040 4095 6 := moveCond 182938 186002 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y32 : X 872631604 4095 6 := moveCond 182985 181906 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y101 : X 511303680 4095 6 := moveCond 183060 183003 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y58 : X 503441280 4095 6 := moveCond 182946 182985 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y54 : X 477218560 4095 6 := moveCond 182424 186216 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y96 : X 15445632 4095 6 := moveCond 186091 183067 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y75 : X 15441978 4095 6 := moveCond 186091 183051 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y92 : X 14380416 4095 6 := moveCond 186026 187154 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y24 : X 11717420 4095 6 := moveCond 187229 187116 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y12 : X 249660 4095 6 := moveCond 182571 186723 true y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y65 : X 224694 4095 6 := moveCond 181922 187161 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y84 : X 1040445312 4095 7 := xx (cc y58 (cc y37 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y83 : X 1022611200 4095 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y82 : X 954437176 4095 7 := xx (cc y20 (cc y43 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y70 : X 3195660 4095 4 := moveCond 181912 186732 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y71 : X 12250030 4095 7 := xx (cc y24 (cc y4 (cc y68 (cc y69 (cc y61 (cc y64 (cc y10 (cc y70 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y81 : X 771943342 4095 7 := moveCond 182408 181896 false y71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y59 : X 511305600 4095 7 := moveCond 181900 181896 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y131 : X 26850100825 4095 6 := moveCond 182489 186018 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y167 : X 27262977625 4095 5 := moveCond 183121 182033 false y77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y158 : X 27269529625 4095 6 := moveCond 182489 186001 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y166 : X 27269531200 4095 5 := moveCond 182089 181905 false y77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y168 : X 27269531225 4095 7 := xx (cc y166 (cc y158 (cc y167 (cc y131 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y79 : X 477218588 4095 7 := moveCond 182089 181906 false y168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y53 : X 16510848 4095 7 := moveCond 181923 186505 true y380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y76 : X 15445690 4095 7 := moveCond 187107 186571 false y289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y421 : X 52613553265 4095 6 := moveCond 187242 186065 false y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y389 : X 822287473 4095 6 := moveCond 182984 181896 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y422 : X 53435636849 4095 7 := xx (cc y389 (cc y421 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y66 : X 257982 4095 7 := moveCond 181986 187161 true y422 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y164 : X 62174527545 4095 7 := moveCond 186137 186065 true y83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y165 : X 64356089915 4095 8 := xx (cc y163 (cc y164 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y60 : X 1056698240 4095 8 := moveCond 182089 181898 false y165 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y6 : X 15974460 4095 7 := xx (cc y1 (cc y2 (cc y3 (cc y4 (cc y5 ee))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y23 : X 13847860 4095 7 := moveCond 186669 187116 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y138 : X 44711283264 4095 5 := moveCond 187080 182032 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y113 : X 44034165312 4095 5 := moveCond 187080 182480 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y152 : X 27269529600 4095 5 := moveCond 182475 185992 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y114 : X 26850100800 4095 5 := moveCond 182475 186128 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y156 : X 62174527488 4095 6 := moveCond 186660 181979 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y145 : X 62159588928 4095 6 := moveCond 187101 186128 true y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y151 : X 61083749888 4095 6 := moveCond 186136 186064 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y115 : X 61218229824 4095 7 := moveCond 186185 181905 false y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y157 : X 62174531136 4095 8 := xx (cc y115 (cc y151 (cc y145 (cc y156 (cc y114 (cc y152 (cc y113 (cc y138 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y51 : X 1022607420 4095 8 := moveCond 182089 181906 false y157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y41 : X 1006882620 4095 8 := moveCond 186515 187053 false y579 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y26 : X 15978300 4095 8 := xx (cc y0 (cc y6 (cc y7 (cc y12 (cc y20 (cc y23 (cc y24 (cc y25 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y42 : X 1022611260 4095 9 := xx (cc y26 (cc y41 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y109 : X 1056698302 4095 10 := xx (cc y42 (cc y26 (cc y41 (cc y51 (cc y23 (cc y6 (cc y60 (cc y66 (cc y67 (cc y71 (cc y76 (cc y53 (cc y79 (cc y59 (cc y81 (cc y82 (cc y83 (cc y84 (cc y63 (cc y65 (cc y12 (cc y25 (cc y88 (cc y52 (cc y24 (cc y92 (cc y20 (cc y75 (cc y96 (cc y7 (cc y0 (cc y54 (cc y58 (cc y101 (cc y27 (cc y32 (cc y105 (cc y43 (cc y106 (cc y36 (cc y37 (cc y49 (cc y11 (cc y9 (cc y5 (cc y107 (cc y4 (cc y22 (cc y3 (cc y21 (cc y2 (cc y13 (cc y38 (cc y44 (cc y33 (cc y34 (cc y39 (cc y108 (cc y68 (cc y69 (cc y80 (cc y61 (cc y64 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@fdone 1056698302 10 4095 [] qy109 (by decide +kernel) (shTransfer (p := vy109 10) shy109 fa11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y199 : X 29451091968 4095 6 := moveCond 182948 181979 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y312 : X 251719695 4095 6 := moveCond 183056 182984 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y442 : X 30534649600 4095 7 := moveCond 182555 186200 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y295 : X 460173312 4095 6 := moveCond 182948 183003 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y499 : X 31146116928 4095 7 := moveCond 186185 182121 false y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y403 : X 31138514781 4095 7 := moveCond 187217 186153 false y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y500 : X 31146116957 4095 8 := xx (cc y403 (cc y499 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y543 : X 14114165 4095 8 := moveCond 182560 181984 true y500 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y523 : X 11980845 4095 6 := moveCond 182409 182049 false y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y522 : X 10918505 4095 6 := moveCond 187101 182508 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y521 : X 9853285 4095 6 := moveCond 187209 182556 true y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y494 : X 7722816 4095 6 := moveCond 181904 182441 false y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y493 : X 6657625 4095 6 := moveCond 182489 182060 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y492 : X 3461965 4095 6 := moveCond 181977 183084 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y386 : X 237177 4095 6 := moveCond 186155 186211 true y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y460 : X 220533 4095 6 := moveCond 181971 186073 false y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y404 : X 120669 4095 6 := moveCond 181971 187241 false y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y587 : X 65514242109 4095 7 := moveCond 182496 181960 true y380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y363 : X 44711451200 4095 6 := moveCond 182540 186705 false y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y133 : X 44711283305 4095 6 := moveCond 187101 186650 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y375 : X 44711451241 4095 7 := xx (cc y300 (cc y133 (cc y363 ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y467 : X 65498501181 4095 7 := moveCond 182496 181960 true y375 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y586 : X 64440487680 4095 7 := moveCond 186002 182610 false y286 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y408 : X 26843649625 4095 6 := moveCond 187242 187217 false y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y424 : X 61203517497 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y426 : X 44023585385 4095 4 := moveCond 181960 182552 true y424 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y423 : X 61203521088 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y425 : X 60129775160 4095 4 := moveCond 182496 182552 true y423 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y121 : X 61203287673 4095 6 := moveCond 186155 186650 true y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y427 : X 61203521145 4095 7 := xx (cc y423 (cc y424 (cc y121 (cc y386 (cc y425 (cc y421 (cc y426 (cc y408 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y377 : X 49073359725 4095 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y583 : X 56922427445 4095 7 := moveCond 182048 181960 true y377 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y582 : X 48330181485 4095 7 := moveCond 182408 181896 false y377 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y548 : X 44034333289 4095 7 := moveCond 182408 181896 false y375 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y581 : X 39738300773 4095 7 := moveCond 182408 181896 false y380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y511 : X 26850203225 4095 7 := moveCond 181920 181896 false y288 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y510 : X 22554170709 4095 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y580 : X 15994749 4095 7 := moveCond 181984 182480 true y510 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y464 : X 253821 4095 7 := moveCond 181960 182552 true y288 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y459 : X 56908320117 4095 7 := moveCond 187217 187161 false y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y462 : X 55834791220 4095 7 := moveCond 186669 186723 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y129 : X 52626197617 4095 7 := moveCond 183053 186082 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y406 : X 30064887580 4095 7 := moveCond 182555 186723 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y508 : X 13962105664 4095 7 := moveCond 181963 186720 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y545 : X 15179328 4095 7 := moveCond 181897 181905 false y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y542 : X 13048945 4095 7 := moveCond 183053 182508 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y574 : X 64440483900 4095 8 := moveCond 186129 182637 false y157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y561 : X 64440241980 4095 8 := moveCond 181984 182480 true y579 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y132 : X 61218229881 4095 8 := moveCond 187165 186082 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y513 : X 22554084693 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y571 : X 39738149221 4095 6 := moveCond 182440 182477 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y567 : X 13897077 4095 6 := moveCond 182560 182480 true y513 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y566 : X 56922210357 4095 6 := moveCond 186216 182413 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y572 : X 56922213749 4095 8 := xx (cc y563 (cc y566 (cc y459 (cc y567 (cc y555 (cc y129 (cc y571 (cc y513 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y463 : X 56908537205 4095 8 := moveCond 183140 181987 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y538 : X 48330365760 4095 8 := moveCond 186649 183085 true y157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y509 : X 31146235712 4095 8 := moveCond 186005 182441 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y410 : X 31138633565 4095 8 := moveCond 181988 181987 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y547 : X 15179385 4095 8 := moveCond 181897 181905 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y527 : X 11983725 4095 8 := moveCond 182408 181896 false y309 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y385 : X 104025 4095 5 := moveCond 182027 186211 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y495 : X 7722845 4095 8 := xx (cc y404 (cc y492 (cc y493 (cc y25 (cc y215 (cc y494 (cc y303 (cc y385 ee)))))))) (@fdone 7722845 8 4095 [] qy495 (by decide +kernel) (shTransfer (p := vy495 8) shy495 fa14))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y416 : X 31625054045 4095 8 := moveCond 181962 182092 false y157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y417 : X 31625172829 4095 9 := xx (cc y410 (cc y416 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y576 : X 65514495808 4095 9 := moveCond 186138 186066 true y417 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y364 : X 49073544000 4095 8 := moveCond 186649 187117 true y157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y365 : X 49073544045 4095 9 := xx (cc y309 (cc y364 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y575 : X 65514491965 4095 9 := moveCond 182496 181960 true y365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y544 : X 56922430837 4095 9 := xx (cc y543 (cc y463 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y573 : X 65514246013 4095 9 := moveCond 181984 182480 true y544 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y398 : X 31138514752 4095 4 := moveCond 187209 183145 false y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y230 : X 26843648025 4095 4 := moveCond 182500 181977 true y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y405 : X 25769903640 4095 4 := moveCond 182043 186019 true y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y407 : X 9663713865 4095 4 := moveCond 181961 181987 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y471 : X 5368729925 4095 4 := moveCond 181897 181923 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y382 : X 237120 4095 4 := moveCond 181897 181905 false y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y383 : X 233529 4095 4 := moveCond 181897 181905 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y470 : X 217141 4095 4 := moveCond 181905 186073 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y328 : X 187200 4095 4 := moveCond 181896 181921 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y327 : X 184365 4095 4 := moveCond 181897 182049 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y396 : X 120640 4095 4 := moveCond 181904 187049 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y468 : X 249917 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y469 : X 253760 4095 5 := moveCond 181897 181898 false y468 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y461 : X 55834787892 4095 5 := moveCond 187016 181896 false y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y458 : X 39728449893 4095 5 := moveCond 187217 187161 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y395 : X 30064887552 4095 5 := moveCond 187209 183112 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y401 : X 30064772892 4095 5 := moveCond 181988 182426 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y120 : X 26843547225 4095 5 := moveCond 182027 186650 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y402 : X 22548579669 4095 5 := moveCond 182410 186522 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y352 : X 13958697792 4095 5 := moveCond 187209 183137 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y368 : X 13958644557 4095 5 := moveCond 187217 182113 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y384 : X 203889 4095 5 := moveCond 183053 186211 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y466 : X 64424755260 4095 6 := moveCond 181922 182617 true y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y456 : X 56908533813 4095 6 := moveCond 187029 186009 false y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y400 : X 31138633536 4095 6 := moveCond 181984 182552 true y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y409 : X 22548665685 4095 6 := moveCond 182564 181987 true y7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y367 : X 13958697805 4095 6 := moveCond 181897 181923 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y472 : X 65498505085 4095 9 := xx (cc y410 (cc y463 (cc y406 (cc y403 (cc y462 (cc y459 (cc y464 (cc y427 (cc y467 (cc y404 (cc y460 (cc y386 (cc y12 (cc y367 (cc y409 (cc y408 (cc y218 (cc y400 (cc y379 (cc y421 (cc y456 (cc y455 (cc y121 (cc y466 (cc y303 (cc y385 (cc y11 (cc y304 (cc y384 (cc y9 (cc y368 (cc y352 (cc y402 (cc y120 (cc y401 (cc y224 (cc y395 (cc y458 (cc y357 (cc y118 (cc y457 (cc y461 (cc y445 (cc y468 (cc y469 (cc y226 (cc y396 (cc y308 (cc y10 (cc y327 (cc y328 (cc y470 (cc y451 (cc y383 (cc y382 (cc y1 (cc y8 (cc y471 (cc y407 (cc y397 (cc y405 (cc y230 (cc y398 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y562 : X 64440487740 4095 9 := moveCond 186515 186523 false y417 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y549 : X 61218463353 4095 9 := moveCond 182496 181984 true y472 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y539 : X 48330365805 4095 9 := moveCond 182408 181896 false y365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y528 : X 16244605 4095 9 := xx (cc y495 (cc y527 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y519 : X 2396745 4095 4 := moveCond 181977 183084 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y518 : X 25776195096 4095 5 := moveCond 182043 186019 true y468 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y517 : X 9666073161 4095 5 := moveCond 181963 186528 true y468 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y515 : X 5592405 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y516 : X 7604061 4095 5 := moveCond 182480 182416 true y515 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y496 : X 30072112896 4095 5 := moveCond 186185 182088 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y498 : X 13962052416 4095 5 := moveCond 181960 182480 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y502 : X 6657600 4095 5 := moveCond 182475 186208 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y507 : X 3461952 4095 5 := moveCond 181970 187233 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y501 : X 30072227584 4095 6 := moveCond 181920 181920 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y514 : X 30072112924 4095 6 := moveCond 182040 186594 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y505 : X 26850203200 4095 6 := moveCond 186218 182609 false y20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y512 : X 13962052429 4095 6 := moveCond 182489 186530 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y520 : X 31146235741 4095 10 := xx (cc y495 (cc y410 (cc y500 (cc y228 (cc y509 (cc y508 (cc y406 (cc y403 (cc y499 (cc y510 (cc y511 (cc y404 (cc y492 (cc y493 (cc y25 (cc y215 (cc y494 (cc y367 (cc y512 (cc y216 (cc y409 (cc y513 (cc y506 (cc y408 (cc y131 (cc y505 (cc y514 (cc y217 (cc y501 (cc y218 (cc y400 (cc y219 (cc y220 (cc y303 (cc y385 (cc y11 (cc y221 (cc y507 (cc y222 (cc y502 (cc y5 (cc y107 (cc y368 (cc y352 (cc y498 (cc y223 (cc y402 (cc y497 (cc y120 (cc y211 (cc y114 (cc y401 (cc y224 (cc y395 (cc y496 (cc y515 (cc y516 (cc y517 (cc y225 (cc y518 (cc y226 (cc y396 (cc y519 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@fdone 31146235741 10 4095 [] qy520 (by decide +kernel) (shTransfer (p := vy520 10) shy520 fa36))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y588 : X 65514495869 4095 11 := xx (cc y520 (cc y528 (cc y539 (cc y544 (cc y549 (cc y562 (cc y472 (cc y573 (cc y575 (cc y576 (cc y495 (cc y527 (cc y543 (cc y547 (cc y26 (cc y410 (cc y500 (cc y228 (cc y509 (cc y538 (cc y463 (cc y572 (cc y579 (cc y132 (cc y561 (cc y574 (cc y542 (cc y23 (cc y545 (cc y6 (cc y508 (cc y406 (cc y403 (cc y499 (cc y129 (cc y462 (cc y459 (cc y115 (cc y464 (cc y580 (cc y510 (cc y511 (cc y581 (cc y548 (cc y582 (cc y583 (cc y427 (cc y586 (cc y467 (cc y587 (cc y404 (cc y460 (cc y386 (cc y12 (cc y492 (cc y493 (cc y25 (cc y215 (cc y494 (cc y521 (cc y522 (cc y24 (cc y523 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y214 : X 64356093691 4095 10 := moveCond 182089 181898 false y109 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y195 : X 28998108864 4095 6 := moveCond 182948 182427 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y171 : X 28991031003 4095 6 := moveCond 182944 182480 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y632 : X 16106189760 4095 6 := moveCond 187162 186578 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y372 : X 16106128335 4095 6 := moveCond 183059 186576 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y604 : X 7190208 4095 6 := moveCond 182948 187163 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y600 : X 3994560 4095 6 := moveCond 183058 187145 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y596 : X 112347 4095 6 := moveCond 182944 187160 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y310 : X 62415 4095 6 := moveCond 181915 182028 false y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y633 : X 33286125504 4095 7 := moveCond 187034 186578 true y422 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y630 : X 32220243840 4095 7 := moveCond 186005 182408 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y626 : X 28998219456 4095 7 := moveCond 182427 181900 false y289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y172 : X 28998108891 4095 7 := moveCond 186185 181898 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y614 : X 28991141595 4095 7 := moveCond 182424 181896 false y289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y625 : X 24702186944 4095 7 := moveCond 186005 186507 false y71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y623 : X 24696157655 4095 7 := moveCond 187029 185995 false y71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y373 : X 16106189775 4095 7 := moveCond 187029 182412 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y605 : X 8255424 4095 7 := moveCond 187036 186514 true y380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y597 : X 7190235 4095 7 := moveCond 181897 181898 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y89 : X 5858688 4095 4 := moveCond 181920 182944 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y593 : X 5506389 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y326 : X 29127 4095 4 := moveCond 182483 187043 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y592 : X 6124992 4095 5 := moveCond 181904 186507 false y69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y591 : X 95703 4095 5 := moveCond 181971 186059 false y69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y594 : X 6125015 4095 7 := xx (cc y591 (cc y515 (cc y255 (cc y592 (cc y326 (cc y256 (cc y593 (cc y89 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y590 : X 3994575 4095 7 := moveCond 181915 182028 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y589 : X 128991 4095 7 := moveCond 187034 186522 true y380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y366 : X 14176801613 4095 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y313 : X 251720655 4095 7 := moveCond 182436 182028 false y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y374 : X 16357848015 4095 8 := xx (cc y313 (cc y366 (cc y373 ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y617 : X 32220243870 4095 8 := moveCond 182411 181900 false y374 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y615 : X 28998219483 4095 8 := moveCond 181920 181896 false y290 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y613 : X 24702186967 4095 8 := xx (cc y594 (cc y510 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y612 : X 16110121935 4095 8 := moveCond 182408 181896 false y374 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y125 : X 25776096792 4095 4 := moveCond 182040 186082 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y169 : X 11811160779 4095 4 := moveCond 182482 182426 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y175 : X 9666036297 4095 4 := moveCond 181977 186530 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y609 : X 32220120960 4095 6 := moveCond 187091 186523 true y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y610 : X 33294125023 4095 9 := xx (cc y500 (cc y403 (cc y499 (cc y172 (cc y512 (cc y372 (cc y513 (cc y131 (cc y171 (cc y159 (cc y195 (cc y514 (cc y219 (cc y609 (cc y368 (cc y498 (cc y402 (cc y497 (cc y120 (cc y211 (cc y114 (cc y401 (cc y496 (cc y516 (cc y593 (cc y175 (cc y169 (cc y176 (cc y258 (cc y204 (cc y259 (cc y125 ee)))))))))))))))))))))))))))))))) (@fdone 33294125023 9 4095 [] qy610 (by decide +kernel) (shTransfer (p := vy610 9) shy610 fa39))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y606 : X 8255455 4095 9 := xx (cc y495 (cc y589 (cc y590 (cc y594 (cc y597 (cc y67 (cc y253 (cc y605 (cc y310 (cc y596 (cc y404 (cc y63 (cc y492 (cc y251 (cc y600 (cc y493 (cc y252 (cc y604 (cc y25 (cc y215 (cc y494 (cc y88 (cc y52 (cc y303 (cc y385 (cc y11 (cc y221 (cc y507 (cc y222 (cc y502 (cc y5 (cc y107 ee)))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y634 : X 33294251999 4095 11 := xx (cc y520 (cc y606 (cc y610 (cc y261 (cc y495 (cc y410 (cc y500 (cc y228 (cc y509 (cc y508 (cc y406 (cc y403 (cc y499 (cc y612 (cc y613 (cc y615 (cc y617 (cc y589 (cc y590 (cc y594 (cc y597 (cc y67 (cc y253 (cc y605 (cc y373 (cc y510 (cc y623 (cc y625 (cc y511 (cc y614 (cc y172 (cc y626 (cc y630 (cc y633 (cc y310 (cc y596 (cc y404 (cc y63 (cc y492 (cc y251 (cc y600 (cc y493 (cc y252 (cc y604 (cc y25 (cc y215 (cc y494 (cc y88 (cc y52 (cc y367 (cc y512 (cc y216 (cc y372 (cc y632 (cc y409 (cc y513 (cc y506 (cc y408 (cc y131 (cc y505 (cc y171 (cc y159 (cc y195 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@fdone 33294251999 11 4095 [] qy634 (by decide +kernel) (shTransfer (p := vy634 11) shy634 fa130))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y229 : X 14176800781 4095 6 := moveCond 182473 181977 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y411 : X 14176748365 4095 6 := moveCond 182489 186010 true y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y390 : X 956534841 4095 6 := moveCond 181897 181905 false y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y482 : X 66521661501 4095 7 := moveCond 183113 181905 false y84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y240 : X 30534647836 4095 6 := moveCond 187029 187016 false y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y481 : X 65431388220 4095 7 := xx (cc y36 (cc y240 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y147 : X 61069066296 4095 5 := moveCond 183012 182033 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y412 : X 30534534912 4095 5 := moveCond 181988 182032 true y3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y490 : X 65431146300 4095 7 := xx (cc y401 (cc y412 (cc y457 (cc y147 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y439 : X 27263080000 4095 4 := moveCond 186073 186066 true y423 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y432 : X 62159818752 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y438 : X 53435636800 4095 4 := moveCond 186001 186066 true y432 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y437 : X 61069299200 4095 6 := moveCond 182540 183112 false y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y440 : X 62159822400 4095 7 := xx (cc y432 (cc y145 (cc y423 (cc y392 (cc y437 (cc y438 (cc y363 (cc y439 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y430 : X 61069295672 4095 6 := moveCond 182564 183112 false y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y431 : X 62159818809 4095 7 := xx (cc y390 (cc y234 (cc y430 ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y485 : X 57797729600 4095 7 := moveCond 185994 186530 true y289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y480 : X 57797726261 4095 7 := moveCond 183140 182561 true y71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y474 : X 1023660093 4095 7 := moveCond 181897 181898 false y484 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y489 : X 889412981 4095 7 := moveCond 183140 181987 true y67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y488 : X 486659933 4095 7 := moveCond 181912 182024 false y286 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y354 : X 14176801600 4095 7 := moveCond 181963 186200 true y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y449 : X 65431392000 4095 8 := moveCond 186072 187117 true y157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y149 : X 62159588985 4095 8 := moveCond 182442 187213 false y579 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y393 : X 956538489 4095 8 := moveCond 186579 187213 false y579 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y448 : X 56707206400 4095 6 := moveCond 181930 186002 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y360 : X 40349358400 4095 6 := moveCond 181930 186570 false y136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y415 : X 31625054016 4095 6 := moveCond 186074 186128 true y555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y486 : X 66521915200 4095 9 := xx (cc y364 (cc y449 (cc y354 (cc y442 (cc y484 (cc y485 (cc y440 (cc y302 (cc y392 (cc y37 (cc y400 (cc y415 (cc y360 (cc y363 (cc y448 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y483 : X 66521911357 4095 9 := xx (cc y246 (cc y474 (cc y480 (cc y431 (cc y481 (cc y467 (cc y482 (cc y301 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y473 : X 66521665405 4095 9 := xx (cc y416 (cc y149 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y450 : X 65431392060 4095 9 := xx (cc y41 (cc y449 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y146 : X 27262976025 4095 5 := moveCond 182027 186065 true y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y231 : X 419532825 4095 5 := moveCond 182538 187217 false y2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y137 : X 62159585337 4095 6 := moveCond 183113 181905 false y37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y441 : X 62159822457 4095 9 := xx (cc y393 (cc y149 (cc y375 (cc y422 (cc y427 (cc y431 (cc y440 (cc y386 (cc y300 (cc y389 (cc y390 (cc y392 (cc y408 (cc y234 (cc y133 (cc y363 (cc y421 (cc y136 (cc y430 (cc y437 (cc y121 (cc y137 (cc y145 (cc y385 (cc y384 (cc y231 (cc y306 (cc y34 (cc y39 (cc y120 (cc y146 (cc y138 ee)))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y394 : X 1023663997 4095 9 := moveCond 181960 182552 true y247 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y491 : X 66521915261 4095 11 := xx (cc y394 (cc y417 (cc y365 (cc y441 (cc y450 (cc y472 (cc y473 (cc y483 (cc y486 (cc y309 (cc y393 (cc y41 (cc y410 (cc y416 (cc y246 (cc y364 (cc y463 (cc y149 (cc y449 (cc y354 (cc y406 (cc y442 (cc y403 (cc y462 (cc y459 (cc y464 (cc y488 (cc y489 (cc y474 (cc y484 (cc y380 (cc y375 (cc y377 (cc y422 (cc y480 (cc y485 (cc y427 (cc y431 (cc y440 (cc y490 (cc y481 (cc y467 (cc y482 (cc y404 (cc y460 (cc y386 (cc y12 (cc y298 (cc y299 (cc y300 (cc y27 (cc y301 (cc y302 (cc y389 (cc y32 (cc y390 (cc y392 (cc y36 (cc y37 (cc y367 (cc y411 (cc y229 (cc y409 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@fdone 66521915261 11 4095 [] qy491 (by decide +kernel) (shTransfer (p := vy491 11) shy491 fa141))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y348 : X 325 4095 2 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y349 : X 37440 4095 2 := moveCond 181905 181963 false y348 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y266 : X 218157056 4095 3 := moveCond 181968 181960 true y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y332 : X 845 4095 3 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y347 : X 201376512 4095 3 := moveCond 181914 182546 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y236 : X 201375756 4095 3 := moveCond 182432 182024 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y346 : X 151032384 4095 3 := moveCond 182433 182033 false y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y345 : X 151031817 4095 3 := moveCond 181976 182538 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y344 : X 180268 4095 3 := moveCond 186027 182041 true y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y343 : X 170560 4095 3 := moveCond 187115 182040 true y17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y342 : X 153920 4095 3 := moveCond 181905 187213 false y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y341 : X 151589 4095 3 := moveCond 181904 187021 false y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y340 : X 149796 4095 3 := moveCond 187221 181912 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y339 : X 137313 4095 3 := moveCond 187245 181913 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y338 : X 54080 4095 3 := moveCond 181905 181963 false y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y337 : X 53261 4095 3 := moveCond 181904 181899 false y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y336 : X 49932 4095 3 := moveCond 181971 181912 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y335 : X 37449 4095 3 := moveCond 181979 181913 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y334 : X 20805 4095 3 := moveCond 181904 181976 true y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y333 : X 2405 4095 3 := moveCond 181896 187016 false y332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y331 : X 620910912 4095 4 := moveCond 181896 182425 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y330 : X 620908581 4095 4 := moveCond 181897 182489 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y329 : X 620759397 4095 4 := moveCond 181898 182617 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y55 : X 234939264 4095 4 := moveCond 182424 187096 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y40 : X 201376524 4095 4 := moveCond 181912 186219 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y280 : X 184594443 4095 4 := moveCond 182426 187097 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y318 : X 151032393 4095 4 := moveCond 181977 187115 true y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y317 : X 145635 4095 4 := moveCond 186194 183011 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y316 : X 45771 4095 4 := moveCond 182482 183011 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y315 : X 721596459 4095 5 := moveCond 182409 181898 false y69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y314 : X 178923 4095 5 := moveCond 181897 181898 false y68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y325 : X 162279 4095 6 := moveCond 181915 187083 false y52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y324 : X 788724672 4095 7 := moveCond 181896 181900 false y84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y320 : X 788721711 4095 7 := moveCond 181897 182028 false y84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y319 : X 721599211 4095 7 := moveCond 182409 181898 false y71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y350 : X 788724719 4095 9 := xx (cc y309 (cc y313 (cc y319 (cc y81 (cc y320 (cc y324 (cc y310 (cc y325 (cc y298 (cc y312 (cc y323 (cc y299 (cc y300 (cc y27 (cc y301 (cc y302 (cc y303 (cc y304 (cc y244 (cc y305 (cc y306 (cc y33 (cc y314 (cc y68 (cc y315 (cc y307 (cc y80 (cc y326 (cc y316 (cc y61 (cc y317 (cc y64 (cc y308 (cc y10 (cc y327 (cc y328 (cc y318 (cc y280 (cc y40 (cc y55 (cc y329 (cc y330 (cc y331 (cc y332 (cc y333 (cc y334 (cc y335 (cc y336 (cc y337 (cc y338 (cc y339 (cc y340 (cc y341 (cc y342 (cc y343 (cc y344 (cc y345 (cc y346 (cc y236 (cc y347 (cc y266 (cc y348 (cc y349 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@fdone 788724719 9 4095 [] qy350 (by decide +kernel) (shTransfer (p := vy350 9) shy350 fa144))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y635 : X 68719476735 4095 13 := xx (cc y350 (cc y491 (cc y634 (cc y214 (cc y588 (cc y283 (cc y543 (cc y295 (cc y442 (cc y312 (cc y199 (cc y101 (cc y109 (cc y297 (cc y323 ee))))))))))))))) (@fdone 68719476735 13 4095 [] qy635 (by decide +kernel) (shTransfer (p := vy635 13) shy635 fa145))
lemma main_refute : SubRefute CELL_FULL 13 := subRefute_of_all y635


theorem refute_core (lower : SubRefute CELL_FULL 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (18394209065 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact lower hb


open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [13, 5]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.and, [14, 17]⟩,
        ⟨GateOp.or, [12, 0]⟩,
        ⟨GateOp.or, [11, 16]⟩,
        ⟨GateOp.or, [16, 0]⟩,
        ⟨GateOp.and, [15, 21]⟩,
        ⟨GateOp.or, [18, 22]⟩,
        ⟨GateOp.and, [20, 19]⟩,
        ⟨GateOp.or, [24, 23]⟩ ]
    output := 25 }

theorem upper : ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18394209065 (6 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]

end CircP
end PEqualNP.Outside.V_meta_125484__k14_aux

open PEqualNP.Outside.V_meta_125484__k14_aux in
theorem PEqualNP.Outside.V_meta_125484__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18394209065 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18394209065 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨upper, ?_⟩
  intro C hF _ hrep
  by_contra h
  exact refute_core main_refute C (fun g hg => ⟨(hF g hg).1,(hF g hg).2⟩) (by omega) hrep
