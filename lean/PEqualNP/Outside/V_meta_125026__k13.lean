import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125026__k13_aux

private def appendWord (high low : Nat) : Nat := high * 2^64 + low
private def maskWord43 : Nat := (appendWord 1075843080 288794427768446992)
private def maskWord47 : Nat := ((appendWord ((appendWord 17592186044416 18014398509481985) * 2^44) 281474976714817) * 2^18)
private def maskWord58 : Nat := (appendWord (appendWord (appendWord 151975850027170 10248119666352491048) 11640160865459151242) 1756828370878208032)
private def maskWord61 : Nat := (appendWord (appendWord (appendWord 151976940550371 10243616066725120552) 7100532441070740102) 1756832767833937952)
private def maskWord64 : Nat := (appendWord (appendWord (appendWord 156374987061475 10248119666352491048) 11712218459498128010) 1756832768924719136)
private def maskWord69 : Nat := (appendWord (appendWord (appendWord 156374987061475 9959889290200712728) 11712218459498128010) 1756832700204980256)
private def maskWord96 : Nat := (appendWord (appendWord (appendWord 156305193580707 10248049280428444200) 11711092284645220998) 1738818370415233056)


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

def KWSpanSpec (step source packed n : ℕ) : Prop :=
  ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true

def kwSpanLinear (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))

def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => kwSpanLinear s x n
  | f+1, n =>
    if n ≤ 1 then kwSpanLinear s x n else
    let h := n/2
    let a := kwSpanCore s x f h
    let b := a ||| (a >>> (h*s))
    if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))

def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n

def kwRowStarts (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwRowStarts d n ||| 2 ^ (n*d)

def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x

def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x

def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))

def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b

def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b

def qUnsignedCovers : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: rest =>
    let c := qUnsignedCovers rest
    (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)

def qSignedMasks (dup : ℕ) (w : W) : ℕ × ℕ :=
  let u := w.s1 ^^^ (w.s1 &&& dup)
  let p := u &&& w.s0
  (p,u ^^^ p)

def qSide (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2

def qPairOr (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)

def qForceFold (dup : ℕ) : List W → ℕ × ℕ
  | [] => (0,0)
  | w::ws =>
    let x := qSignedMasks dup w
    let tail := qForceFold dup ws
    if x.1 == 0 || x.2 == 0 then tail else qPairOr x tail

def qForceMasks (ws : List W) := qForceFold (qUnsignedCovers ws).2 ws

def QForcePrivate (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
  w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w

def kwForce (n d rowStarts : ℕ) (ws : List W) : Bool :=
  let a := qForceMasks ws
  (kwRowBits rowStarts d a.1 &&& kwRowBits rowStarts d a.2 == 0) &&
  (kwColBits n d a.1 &&& kwColBits n d a.2 == 0)

def kwGuard (cell target k : ℕ) (ws : List W) : Bool :=
  let n := (kwPos cell target (List.range 25)).length
  let d := (kwNeg cell target (List.range 25)).length
  let rows := kwRowStarts d n
  if Nat.beq k (lenW ws + 1) then kwForce n d rows ws
  else true

lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
  cases c <;> simp_all

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => kwGuard cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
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
  change !(kwGuard cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  apply kwNoReach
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

theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
  intro r
  simp

theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
  intro r
  simp

theorem kwSpanMerge {step src a b n m : ℕ}
    (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
    KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
  intro r
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨n+j, by omega, ?_⟩
      simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · rintro ⟨j, hj, h⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, h⟩
    · right
      refine ⟨j-n, by omega, ?_⟩
      have he : n + (j-n) = j := by omega
      have hw : r + j*step = n*step+r+(j-n)*step := by
        conv_lhs => rw [← he, Nat.add_mul]
        ac_rfl
      rwa [← hw]

theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
  induction n with
  | zero => exact kwSpanZero _ _
  | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)

theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
  induction f generalizing n with
  | zero => exact kwSpanLinear_spec _ _ _
  | succ f ih =>
    simp only [kwSpanCore]
    split
    · exact kwSpanLinear_spec _ _ _
    · have h := kwSpanMerge (ih (n/2)) (ih (n/2))
      split
      · rename_i hn
        have hn' : n/2+n/2 = n := by omega
        rwa [hn'] at h
      · rename_i hn
        have hn' : n/2+n/2+1 = n := by omega
        have hh := kwSpanMerge h (kwSpanOne s x)
        rwa [hn'] at hh

theorem kwSpan_testBit (step n x r : ℕ) :
    (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
  kwSpanCore_spec step x 5 n r

theorem kwRowStarts_bit (d n r : ℕ) :
    (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
  induction n with
  | zero => simp [kwRowStarts]
  | succ n ih =>
    rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | he)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases hl : i < n
      · exact Or.inl ⟨i, hl, h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h.symm

theorem kwRows_overlap {n d x y : ℕ}
    (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
    ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
  obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
  subst r
  exact ⟨i,hi,hx,hy⟩

theorem kwCols_overlap {n d x y : ℕ}
    (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
    ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
  obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
  exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩

theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    i * ns.length + j < (kwPairs ps ns).length := by
  rw [kwPairs_length]
  calc
    _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
    _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi

theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
    | succ i =>
      have h' : i < ps.length := by simpa using hi
      have hh := ih h'
      simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh

def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d

structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
  word : ℕ
  color : ℕ → Option Bool
  mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
  covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
    ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j

def QUnate (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
  ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j

theorem q2_of_unate {ps s sg} (h : QUnate ps s sg) : Nonempty (Q2Fact ps s) := by
  refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
  · intro i j hh; simp [QDir] at hh
  · intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩

theorem qDir_ne {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
  obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide

theorem qDir_bop {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
    QDir d a i j ∨ QDir d b i j := by
  cases d
  · exact bopM_anti M i j a b z hz h
  · exact bopM_mon M i j a b z hz h

theorem q2_pure {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
    (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
    Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let color := fun w => if w = a ∨ w = b then old.color z else old.color w
  have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
      (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases qDir_bop hz hd with ha | hb
      · exact ⟨a,by simp,by simp [color,hc],ha⟩
      · exact ⟨b,by simp,by simp [color,hc],hb⟩
    · have hna : w ≠ a := fun e => na (e ▸ hw)
      have hnb : w ≠ b := fun e => nb (e ▸ hw)
      exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
  refine ⟨⟨old.word,color,?_,?_⟩⟩
  · intro i j hq
    obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
    exact move hw hc hd
  · intro i j hij; rcases old.covers i j hij with hq | ⟨w,hw,d,hc,hd⟩
    · exact Or.inl hq
    · obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩

theorem q2_unary {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
    (hz : z ∈ uopM M a) (old : QUnate ps (insert z r) sg) :
    Nonempty (Q2Fact ps (insert a r)) := by
  let c := fun v => if v = a then none else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl (uopM_sep M i j (hm _ hij).1 (hm _ hij).2 a v hz (qDir_ne hd))
  · by_cases eq : v = a
    · exact Or.inl (eq ▸ qDir_ne hd)
    · exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩

theorem q2_shared {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
    (old : QUnate ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases qDir_bop hz hd with ha | hb'
    · exact Or.inl (qDir_ne ha)
    · exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
  · by_cases ea : v = a
    · exact Or.inl (ea ▸ qDir_ne hd)
    · refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
      by_cases eb : v = b
      · subst v; simp [c,Ne.symm hab,hb hv]
      · simp [c,ea,eb]

theorem qUnate_tight {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
    QUnate ps s (fun _ => true) := by
  intro i j him
  exact liveTrace_tight (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => qDir_bop hz h) h hc

theorem qUnate_slack {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QUnate ps s sg := by
  have card := liveTrace_card h
  by_cases eq : s.card = zs.length+1
  · exact ⟨_,qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
  · obtain ⟨R,S,hR,hS,hd,hc'⟩ := liveTrace_slack1_split hp zs s h (by omega)
    refine ⟨fun w => decide (w ∈ R),?_⟩
    intro i j hm
    obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
    rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
    · exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
    · have nr := Finset.disjoint_right.mp hd hw
      exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩

theorem q2_of_trace {M target : ℕ} {ps : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
    Nonempty (Q2Fact ps s) := by
  induction zs generalizing s with
  | nil =>
    obtain ⟨sg,hs⟩ := qUnate_slack hp h (by simp); exact q2_of_unate hs
  | cons z zs ih =>
    by_cases small : (z::zs).length ≤ s.card
    · obtain ⟨sg,hs⟩ := qUnate_slack hp h small; exact q2_of_unate hs
    have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
    rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
    have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
    have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
      rw [hset] at exactCard ⊢
      by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
      · have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
        exact q2_shared hab hz (fun _ => rfl) (qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        exact q2_shared hab hz (fun h => (hb h).elim) hsg
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
        rw [Finset.insert_comm a b]
        exact q2_shared (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
      · have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨ft⟩ := ih ht (by omega)
        exact q2_pure ha hb hz ft
    · have hset : s = insert a r := by rw [hs]; ext; simp
      rw [hset] at exactCard ⊢
      have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
      obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
      exact q2_unary (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg

def QUniq (s : Finset ℕ) (w i j : ℕ) : Prop :=
  ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w

theorem qUniqueQDir {ps s w i j} (q : Q2Fact ps s) (hu : QUniq s w i j)
    (diff : q.word.testBit i ≠ q.word.testBit j) :
    q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
  cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
    have eq := hu v hv (by simp [v0,v1])
    subst w; exact ⟨vc,v0.symm,v1.symm⟩
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
    have eq := hu v hv (by simp [v1,v0])
    subst w; exact ⟨vc,v1.symm,v0.symm⟩

theorem qUnique_alt {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QUniq s w i j) :
    (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
    (∃ d, q.color w = some d ∧ QDir d w i j) := by
  rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
  · exact Or.inl (qUniqueQDir q hu hd)
  · have eq := hu v hv (qDir_ne vd)
    subst w; exact Or.inr ⟨d,vc,vd⟩

theorem qShared_forced {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
    (hu : QUniq s w i j) (hu' : QUniq s w i' j') (opp : w.testBit i ≠ w.testBit i') :
    q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
  rcases qUnique_alt q hp hu with hh | ⟨d,hd,hi,_⟩
  · exact hh.2
  · rcases qUnique_alt q hp' hu' with hh | ⟨d',hd',hi',_⟩
    · simp [hd] at hh
    · have he : d = d' := Option.some.inj (hd.symm.trans hd')
      exact (opp (hi.trans (he.trans hi'.symm))).elim

theorem qCover_mem {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
    (qUnsignedCovers ws).1.testBit r = true := by
  induction ws with
  | nil => simp at hm
  | cons a t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he | ht
    · subst w; exact Or.inl hw
    · exact Or.inr (ih ht)

theorem qCover_double {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
    (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (qUnsignedCovers ws).2.testBit r = true := by
  induction ws with
  | nil => simp at ha
  | cons w t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
    · exact False.elim (hne (e1.trans e2.symm))
    · subst a; exact Or.inl ⟨h1,qCover_mem t2 h2⟩
    · subst b; exact Or.inl ⟨h2,qCover_mem t1 h1⟩
    · exact Or.inr (ih t1 t2)

theorem qSigned_true {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (qSide d (qSignedMasks dup w)).testBit r = true) :
    w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
  cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
    simp_all [qSide,qSignedMasks,Nat.testBit_xor]

theorem qSide_or (d : Bool) (a b : ℕ × ℕ) :
    qSide d (qPairOr a b) = qSide d a ||| qSide d b := by cases d <;> rfl

theorem qForceFold_bit {dup r : ℕ} {ws : List W} {d : Bool} :
    (qSide d (qForceFold dup ws)).testBit r = true →
    ∃ w ∈ ws, (qSide d (qSignedMasks dup w)).testBit r = true ∧ qSide (!d) (qSignedMasks dup w) ≠ 0 := by
  induction ws with
  | nil => cases d <;> simp [qForceFold,qSide]
  | cons w t ih =>
    intro h
    simp only [qForceFold] at h
    split at h
    · obtain ⟨u,ht,hb,hm⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
    · rename_i hn
      rw [qSide_or,Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with hw | ht
      · refine ⟨w,List.mem_cons_self,hw,?_⟩
        cases d <;> simp_all [qSide,Bool.or_eq_true]
      · obtain ⟨u,hu,hb,hm⟩ := ih ht
        exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩

theorem qSigned_private {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
    (h : (qSide d (qSignedMasks (qUnsignedCovers ws).2 w)).testBit r = true) : QForcePrivate ws w r d := by
  obtain ⟨hw,hd,h0⟩ := qSigned_true h
  refine ⟨hm,hw,h0,?_⟩
  intro u hu hb
  by_contra hn
  have hh := qCover_double hu hm hn hb hw
  simp_all

theorem qForce_private {ws : List W} {r : ℕ} {d : Bool}
    (h : (qSide d (qForceMasks ws)).testBit r = true) :
    ∃ w, QForcePrivate ws w r d ∧ ∃ s, QForcePrivate ws w s (!d) := by
  obtain ⟨w,hm,hw,hn⟩ := qForceFold_bit h
  obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
  exact ⟨w,qSigned_private hm hw,s,qSigned_private hm hs⟩

theorem kwForce_sound {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
    (hp : ∀ i < n, ∀ j < d, (qForceMasks ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
    (hn : ∀ i < n, ∀ j < d, (qForceMasks ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
    kwForce n d (kwRowStarts d n) ws = true := by
  simp only [kwForce,Bool.and_eq_true,beq_iff_eq]
  constructor
  · by_contra h
    obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := kwRows_overlap h
    have := (hp i hi j hj h1).1
    have := (hn i hi j' hj' h2).1
    simp_all
  · by_contra h
    obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := kwCols_overlap h
    have := (hp i hi j hj h1).2
    have := (hn i' hi' j hj h2).2
    simp_all

theorem qForce_private_data {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
    (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QForcePrivate ws w r d) :
    ∃ hr : r < ps.length,
      QUniq (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
  obtain ⟨hm,h1,h0,hu⟩ := hp
  rw [WWF_testBit_s1 (hf w hm)] at h1
  by_cases hr : r < ps.length
  · rw [dite_eq_left hr] at h1
    rw [WWF_testBit_s0 (hf w hm),dite_eq_left hr] at h0
    refine ⟨hr,?_,?_⟩
    · intro v hv hne
      obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hot : u.s1.testBit r = true := by
        rw [WWF_testBit_s1 (hf u hmu),dite_eq_left hr]
        simpa using hne
      exact congrArg W.tt (hu u hmu hot)
    · unfold QDir
      cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
  · simp [hr] at h1

theorem qForce_endpoints {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
    {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
    (h : (qSide d (qForceMasks ws)).testBit (i*ns.length+j) = true) :
    q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
  obtain ⟨v,pv,r,pr⟩ := qForce_private h
  obtain ⟨_,u1,d1⟩ := qForce_private_data hf pv
  obtain ⟨hr,u2,d2⟩ := qForce_private_data hf pr
  rw [kwPairs_get hi hj] at u1 d1
  have hm : (ps[i],ns[j]) ∈ kwPairs ps ns := kwPairs_get hi hj ▸ List.getElem_mem (kwPairs_index_lt hi hj)
  have hm' := List.getElem_mem hr
  have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (kwPairs ps ns)[r].1 := by
    rw [d1.1, d2.1]; cases d <;> decide
  obtain ⟨hpos,hneg⟩ := qShared_forced q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
  exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩

theorem qForce_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
  let ps := kwPos M t cells; let ns := kwNeg M t cells
  let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
  let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
  apply kwForce_sound rows cols
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := true) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := false) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 25))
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
        change (kwGuard M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · have hcard : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          unfold kwGuard
          dsimp only
          split_ifs with hq
          · rw [lenW_eq, Nat.beq_eq] at hq
            obtain ⟨q⟩ := q2_of_trace hp (livePor_to_trace hpor) (by omega)
            exact qForce_mkPairs (hpLayout ▸ q) (hpLayout ▸ hwf)
          · rfl
        · have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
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

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 17544640

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def INP_ALL : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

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

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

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
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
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

end CircP


def gridAxis (code : Nat) (rows : Bool) : List (Nat × Nat) := (List.range 5).flatMap fun i =>
  let j := code / (8 ^ i) % 8
  if i == j then [] else (List.range 5).map fun h =>
    if rows then (5*i+h,5*j+h) else (5*h+i,5*h+j)
def gridSwap (x y : Nat) (tr : Bool) : List (Nat × Nat) :=
  let s := if tr then (List.range 5).flatMap (fun i => (List.range i).map (fun j => (5*i+j,5*j+i))) else []
  (s ++ gridAxis x true ++ gridAxis y false).reverse

theorem transportFullMask (xs : List (ℕ × ℕ)) {M M' k : ℕ}
    (hm : permGateWord xs M = M')
    (ht : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (ha : (avMA M INP_ALL).image (permGateWord xs) = avMA M' INP_ALL)
    (h : SubRefute M' k) : SubRefute M k :=
  subRefute_of_all (transportA xs hm ht ha (subRefuteFrom_all h))

theorem moveMask (r c : Nat) (t : Bool) {M M' k : Nat} (h : SubRefute M' k)
    (ok : permGateWord (gridSwap r c t) M = M' ∧ permGateWord (gridSwap r c t) (TARGET_FULL &&& M) = TARGET_FULL &&& M' ∧
      (avMA M INP_ALL).image (permGateWord (gridSwap r c t)) = avMA M' INP_ALL) : SubRefute M k :=
  transportFullMask _ ok.1 ok.2.1 ok.2.2 h

def passMask (m k t mask g b : Nat) (ls : List (Nat × Nat)) : Bool :=
  checkNodeS m t (m ^^^ t) mask g b k ls &&
    (((mkInpwA m t ls INP_ALL).sublists.filter (okRoot mask g b k)).map
      (fun l => (⟨0, Nat.sub b (sumC l), l⟩ : St))).all
      (fun s => !noptF m t (m ^^^ t) mask g k s.ls s.pz s.ws)

theorem proveMask {m k : Nat} (t mask g b : Nat) (ls : List (Nat × Nat))
    (hs : ∀ p ∈ ls, SubRefute p.1 (p.2 - 1)) (h : passMask m k t mask g b ls = true) : SubRefute m k :=
  by
    simp only [passMask, Bool.and_eq_true] at h
    exact prove_submatS h.1 hs h.2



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



theorem moveCond {m m' a a' k k' : ℕ} (r c : ℕ) (tr : Bool) (h : X m' a' k')
    (ok : let xs := gridSwap r c tr
      permGateWord xs m = m' ∧ permGateWord xs (TARGET_FULL &&& m) = TARGET_FULL &&& m' ∧
      (avMA m (inpA a)).image (permGateWord xs) ⊆ avMA m' (inpA a') ∧ k ≤ k') : X m a k := by
  obtain ⟨hm, ht, ha, hk⟩ := ok
  intro hb
  have t := permGateWord_build (gridSwap r c tr) m (TARGET_FULL &&& m) k (avMA m (inpA a)) hb
  rw [hm, ht] at t
  exact h (build_mono (build_subset t ha) hk)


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
abbrev qz4 : List (ℕ × ℕ) := [(372075,7),(845625,7),(879450,7),(913275,8),(27059225,7),(27060000,8),(27060025,8),(28115802,7),(28142400,8),(28142426,8),(29224800,9),(11627,5),(360811,5),(371723,5),(372064,6),(844825,5),(845600,6),(852826,5),(879424,6),(913248,7),(11906400,7),(11906411,7),(26240800,6),(26240825,6),(27034400,6)]
abbrev vz4 := fl 29224827 qz4
abbrev uz4 := fk 29224827 qz4
abbrev sw0 := packW 864 16777215 (appendWord 50343939 13514098222497840) ((appendWord 4 18014398509481985) * 2^24) 0
abbrev sw1 := packW 27648 281474959933440 (appendWord 201375756 54056392889991360) ((appendWord 274877906944 1152921505680588801) * 2^42) 0
abbrev sw2 := packW 884736 (68719476735 * 2^48) ((appendWord 1048832 1153203048319815681) * 2^8) ((appendWord 260 1) * 2^66) 0
abbrev sw3 := packW 28311552 (4095 * 2^84) ((appendWord 7341824 8072421338238709767) * 2^9) (appendWord 1143771333935364 266305) 0
abbrev sw4 := packW 1082401 1152640098332835840 (appendWord 554832161 1301858128767291921) ((appendWord 4362076160 4467839729665) * 2^12) 0
abbrev sw5 := packW 2164802 (appendWord 255 17293822569102708735) (appendWord 1143226948 2612725656349582402) (appendWord (18300271532703809 * 2^26) 69809995840) 0
abbrev sw6 := packW 8659208 281406274007040 (appendWord 2420704400 5261488907959159044) 0 0
abbrev sw7 := packW 17318416 (16777215 * 2^72) (appendWord 176203786 9270671380633518248) (appendWord 4683743612466381060 1) 0
abbrev sx0 : St := ⟨0,(appendWord (appendWord 2197016 7027331075698876806) 585610922974906400),[sw0,sw1,sw2,sw3,sw4,sw5,sw6,sw7]⟩
abbrev ez4 : List St := [sx0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz4 : rootsFor 29224827 9 qz4 (inpA 1022) [17318416,8659208,2164802,1082401] = ez4 := by decide +kernel
abbrev fb0 := ez4
abbrev svfb0 : List St := [sx0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb0 : fb0 = svfb0 := by decide +kernel
abbrev fc0 := uz4 8 svfb0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa2 : vz4 8 ((fc0.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa3 : vz4 8 (fc0.drop 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa4 : vz4 8 fc0 := (flink fc0 0 9 fa2 fa3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa1 : vz4 9 fb0 := shTransfer (p := vz4 9) shfb0 (@fstep 29224827 qz4 6 svfb0 (by decide +kernel) fa4)
abbrev qz63 : List (ℕ × ℕ) := [(845625,7),(980925,8),(27059225,7),(27060000,8),(27060025,8),(30278556,7),(30306332,7),(30307228,8),(31389600,9),(426413,5),(844825,5),(845600,6),(918428,5),(946204,5),(947100,6),(980896,7),(22042272,6),(22042293,6),(22730400,7),(22730421,7),(26240800,6),(26240825,6),(27034400,6),(27034425,6),(27059200,6)]
abbrev vz63 := fl 31389629 qz63
abbrev uz63 := fk 31389629 qz63
abbrev sw8 := packW 928 4194303 (appendWord 805699776 1730227094358687792) ((appendWord (appendWord 16 4) 281474993487873) * 2^12) 0
abbrev sw9 := packW 29696 36028797014769664 (appendWord 1074266368 2306969459144917056) ((appendWord 17867063951360 4398063288321) * 2^30) 0
abbrev sw10 := packW 950272 (8589934591 * 2^55) (appendWord 2148532736 4613938918289834112) (1090519105 * 2^96) 0
abbrev sw11 := packW 30408704 (2047 * 2^88) ((appendWord 117497884 252324784593975303) * 2^8) (appendWord 68174084 1170935903116329025) 0
abbrev sw12 := packW 1082401 73750947506404982784 (appendWord 4582417476 9840666599165036817) (18300271532707905 * 2^30) 0
abbrev sw13 := packW 4329604 (appendWord 8188 17583596111871) (appendWord 8627701769 81104395048063490) (appendWord (appendWord 66576 4683743612465315844) 1152921504623890433) 0
abbrev sw14 := packW 8659208 36011204837111808 (appendWord 19403936274 4776147708385961092) (266305 * 2^96) 0
abbrev sw15 := packW 17318416 (4194303 * 2^77) (appendWord 1745682848 3748825371110490216) 18014398509481984 0
abbrev sx1 : St := ⟨0,(appendWord (appendWord 2197016 7027331075698876806) 1756546826091235360),[sw8,sw9,sw10,sw11,sw12,sw13,sw14,sw15]⟩
abbrev ez63 : List St := [sx1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz63 : rootsFor 31389629 9 qz63 (inpA 1022) [17318416,8659208,4329604,1082401] = ez63 := by decide +kernel
abbrev fb1 := ez63
abbrev svfb1 : List St := [sx1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb1 : fb1 = svfb1 := by decide +kernel
abbrev fc1 := uz63 8 svfb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa6 : vz63 8 ((fc1.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa7 : vz63 8 (fc1.drop 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa8 : vz63 8 fc1 := (flink fc1 0 9 fa6 fa7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa5 : vz63 9 fb1 := shTransfer (p := vz63 9) shfb1 (@fstep 31389629 qz63 6 svfb1 (by decide +kernel) fa8)
abbrev qz149 : List (ℕ × ℕ) := [(31359904,9),(31389600,10),(32472000,9),(507360,8),(980896,8),(1048544,9),(16236000,9),(24141536,8),(24895200,9),(30278528,7),(33522656,9),(1014720,7),(22042272,6),(22730400,7),(23091904,6),(23812800,7),(27060000,8),(28142400,8),(29224800,9),(30307200,7),(32538592,8),(777952,7),(7576800,7),(14057888,6),(14071200,7),(22708896,6),(27034400,7),(28115776,7),(29197152,8),(32441280,7),(913248,7),(11906400,7),(26240800,6),(27290432,6),(28340064,7),(30306304,6),(30439328,6),(31488960,6),(32471040,7),(32736,6)]
abbrev vz149 := fl 33554400 qz149
abbrev uz149 := fk 33554400 qz149
abbrev sw16 := packW 1047552 (9223372036854775807 * 2^27) (appendWord 1882725390 505390248594782236) 0 0
abbrev sw17 := packW 1015808 (68719476735 * 2^54) maskWord43 ((appendWord ((appendWord 1126179080782080 1) * 2^14) 4399120252929) * 2^42) 0
abbrev sw18 := packW 32505856 (511 * 2^90) (appendWord 32275292400 8663832833053409760) maskWord47 0
abbrev sw19 := packW 1082400 9205357706930552832 (appendWord 2218926352 9819010544127197729) ((appendWord ((appendWord ((appendWord 4 1153203048303038465) * 2^14) 1074004033) * 2^8) 18018796555993089) * 2^12) 0
abbrev sw20 := packW 2164800 (appendWord 255 9223372036854776319) (appendWord 4572333090 1227376318015899716) (appendWord ((appendWord (appendWord 66560 72057594038993156) 4398063288385) * 2^8) 18014398526259265) 0
abbrev sw21 := packW 8659200 17979214271348736 (appendWord 18289332360 4909505272063598864) ((appendWord 17592254201856 285942816440385) * 2^42) 0
abbrev sw22 := packW 17318400 (262143 * 2^81) (appendWord 672401925 180496517355279370) ((appendWord (18014398509486145 * 2^50) 262145) * 2^18) 0
abbrev sx2 : St := ⟨1047552,maskWord58,[sw16,sw17,sw18,sw19,sw20,sw21,sw22]⟩
abbrev sw23 := packW 32537600 ((appendWord 255 9223372036988993535) * 2^27) (appendWord 33082174710 8880428653879745004) 0 0
abbrev sx3 : St := ⟨32537600,maskWord61,[sw23,sw18,sw17,sw19,sw20,sw21,sw22]⟩
abbrev sw24 := packW 8682752 18014398509219840 (appendWord 19096214670 5126101092889934108) (2^150) 0
abbrev sx4 : St := ⟨8682752,maskWord64,[sw24,sw17,sw18,sw19,sw20,sw22]⟩
abbrev sx5 : St := ⟨8682752,(appendWord (appendWord (appendWord 156374987061475 10248119666348296728) 7100532441002566026) 1756546895901497376),[sw24,sw21,sw17,sw18,sw19,sw20,sw22]⟩
abbrev sw25 := packW 17333760 ((appendWord 255 18428729675334287359) * 2^27) (appendWord 941362695 252695124297391118) (2^138) 0
abbrev sx6 : St := ⟨17333760,maskWord69,[sw25,sw22,sw17,sw18,sw19,sw20,sw21]⟩
abbrev sw26 := packW 2065440 (9223372036720558591 * 2^27) (appendWord 3294769432 10107804971895644721) ((appendWord (16777217 * 2^50) 1) * 2^84) 0
abbrev sw27 := packW 31744 18014398375264256 (appendWord 806882310 216595820826335244) (appendWord (69810262017 * 2^74) 1170935903116328961) 0
abbrev sx7 : St := ⟨2065440,maskWord58,[sw26,sw17,sw27,sw18,sw20,sw21,sw22]⟩
abbrev sx8 : St := ⟨2065440,(appendWord (appendWord (appendWord 151906056546402 10248049280428444200) 11639034690606244230) 1738813972368721952),[sw26,sw17,sw19,sw27,sw18,sw20,sw21,sw22]⟩
abbrev sw28 := packW 4164704 (appendWord 67108863 18428729743785329151) (appendWord 7867102522 11335181289911544437) 0 0
abbrev sw29 := packW 3115072 (appendWord 67108863 18428729675200070143) (appendWord 5648176170 1516170745784346708) ((appendWord (16777217 * 2^56) 1) * 2^72) 0
abbrev sx9 : St := ⟨4164704,(appendWord (appendWord (appendWord 156374970284258 10248119666352491048) 11712218459498127754) 1756832768924719136),[sw28,sw29,sw27,sw18,sw21,sw22]⟩
abbrev sw30 := packW 262144 0 maskWord43 ((appendWord ((appendWord 67108868 16777281) * 2^20) 285942816440385) * 2^42) 0
abbrev sx10 : St := ⟨262144,(appendWord (appendWord (appendWord 156374953507041 10248119666348296728) 7100532441002566026) 1756546895901497376),[sw30,sw29,sw27,sw18,sw19,sw22]⟩
abbrev sx11 : St := ⟨8682752,maskWord64,[sw24,sw29,sw18,sw19,sw22]⟩
abbrev sx12 : St := ⟨3115072,maskWord64,[sw29,sw27,sw18,sw19,sw21,sw22]⟩
abbrev sx13 : St := ⟨8682752,maskWord58,[sw24,sw29,sw17,sw18,sw19,sw22]⟩
abbrev sx14 : St := ⟨3115072,maskWord58,[sw29,sw17,sw27,sw18,sw19,sw21,sw22]⟩
abbrev sw31 := packW 262144 0 maskWord43 ((appendWord ((appendWord 1126179080782080 1073745985) * 2^14) 285942816440385) * 2^42) 0
abbrev sx15 : St := ⟨262144,(appendWord (appendWord (appendWord 147576712992865 10248119666348296728) 6956417252926710154) 1756546895901497376),[sw31,sw17,sw27,sw18,sw19,sw20,sw22]⟩
abbrev sw32 := packW 17809920 (35184372088831 * 2^54) (appendWord 1748245005 469290945123726362) 0 0
abbrev sx16 : St := ⟨17809920,maskWord58,[sw32,sw17,sw27,sw18,sw19,sw20,sw21]⟩
abbrev sw33 := packW 32539680 ((appendWord 255 9223372105440035327) * 2^27) (appendWord 32342532592 17905254521643713505) 73786976294838206464 0
abbrev sx17 : St := ⟨32539680,maskWord64,[sw33,sw27,sw17,sw20,sw21,sw22]⟩
abbrev sw34 := packW 32776448 ((appendWord 130816 68585259519) * 2^18) (appendWord 33351135480 8952627260821856752) (2^126) 0
abbrev sx18 : St := ⟨32776448,maskWord61,[sw34,sw18,sw27,sw17,sw19,sw20,sw22]⟩
abbrev sw35 := packW 3247200 (appendWord 255 18428729743785329151) (appendWord 6791259442 11046386862143097445) ((appendWord (2^92) 1152921504606846977) * 2^54) 0
abbrev sx19 : St := ⟨3247200,maskWord96,[sw35,sw19,sw27,sw17,sw18,sw21,sw22]⟩
abbrev sw36 := packW 9741600 9223336921201901568 (appendWord 20508258712 14728515816190796593) (65 * 2^84) 0
abbrev sx20 : St := ⟨9741600,maskWord96,[sw36,sw19,sw27,sw17,sw18,sw20,sw22]⟩
abbrev sw37 := packW 19483200 (appendWord 34359607551 9223372036854776319) (appendWord 5244735015 1407872835371179086) (65 * 2^138) 0
abbrev sx21 : St := ⟨19483200,maskWord69,[sw37,sw22,sw27,sw17,sw18,sw19,sw21]⟩
abbrev sw38 := packW 1048544 (2^90 - 1) (appendWord 2084445967 9782911240656141855) 0 maskWord47
abbrev sx22 : St := ⟨1048544,maskWord61,[sw38,sw27,sw17,sw19,sw20,sw21,sw22]⟩
abbrev sx23 : St := ⟨0,maskWord64,[sw27,sw17,sw18,sw19,sw20,sw21,sw22]⟩
abbrev ez149 : List St := [sx23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz149 : rootsFor 33554400 11 qz149 (inpA 893) [17318416,8659208,2164802,1082401,32505856,1015808,31744] = ez149 := by decide +kernel
abbrev fb2 := ez149
abbrev svfb2 : List St := [sx23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb2 : fb2 = svfb2 := by decide +kernel
abbrev fc2 := uz149 10 svfb2
abbrev fb3 := ((fc2.drop 0).take 1)
abbrev svfb3 : List St := [sx2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb3 : fb3 = svfb3 := by decide +kernel
abbrev fc3 := uz149 9 svfb3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa11 : vz149 9 ((fc3.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa12 : vz149 9 ((fc3.drop 9).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa13 : vz149 9 ((fc3.drop 11).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa14 : vz149 9 (fc3.drop 22) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa15 : vz149 9 fc3 := (flink fc3 0 9 fa11 (flink fc3 9 2 fa12 (flink fc3 11 11 fa13 fa14)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa10 : vz149 10 fb3 := shTransfer (p := vz149 10) shfb3 (@fstep 33554400 qz149 7 svfb3 (by decide +kernel) fa15)
abbrev fb4 := ((fc2.drop 1).take 1)
abbrev svfb4 : List St := [sx3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb4 : fb4 = svfb4 := by decide +kernel
abbrev fc4 := uz149 9 svfb4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa17 : vz149 9 ((fc4.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa18 : vz149 9 (fc4.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa19 : vz149 9 fc4 := (flink fc4 0 11 fa17 fa18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa16 : vz149 10 fb4 := shTransfer (p := vz149 10) shfb4 (@fstep 33554400 qz149 7 svfb4 (by decide +kernel) fa19)
abbrev fb5 := ((fc2.drop 2).take 1)
abbrev svfb5 : List St := [sx4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb5 : fb5 = svfb5 := by decide +kernel
abbrev fc5 := uz149 9 svfb5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa21 : vz149 9 ((fc5.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa22 : vz149 9 ((fc5.drop 3).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa23 : vz149 9 ((fc5.drop 8).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa24 : vz149 9 ((fc5.drop 10).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa25 : vz149 9 ((fc5.drop 11).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa26 : vz149 9 ((fc5.drop 15).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa27 : vz149 9 ((fc5.drop 18).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa28 : vz149 9 (fc5.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa29 : vz149 9 fc5 := (flink fc5 0 3 fa21 (flink fc5 3 5 fa22 (flink fc5 8 2 fa23 (flink fc5 10 1 fa24 (flink fc5 11 4 fa25 (flink fc5 15 3 fa26 (flink fc5 18 2 fa27 fa28)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa20 : vz149 10 fb5 := shTransfer (p := vz149 10) shfb5 (@fstep 33554400 qz149 7 svfb5 (by decide +kernel) fa29)
abbrev fb6 := ((fc2.drop 3).take 1)
abbrev svfb6 : List St := [sx5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb6 : fb6 = svfb6 := by decide +kernel
abbrev fc6 := uz149 9 svfb6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa31 : vz149 9 ((fc6.drop 0).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa32 : vz149 9 (fc6.drop 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa33 : vz149 9 fc6 := (flink fc6 0 17 fa31 fa32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa30 : vz149 10 fb6 := shTransfer (p := vz149 10) shfb6 (@fstep 33554400 qz149 7 svfb6 (by decide +kernel) fa33)
abbrev fb7 := ((fc2.drop 4).take 1)
abbrev svfb7 : List St := [sx6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb7 : fb7 = svfb7 := by decide +kernel
abbrev fc7 := uz149 9 svfb7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa35 : vz149 9 ((fc7.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa36 : vz149 9 ((fc7.drop 8).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa37 : vz149 9 ((fc7.drop 10).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa38 : vz149 9 (fc7.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa39 : vz149 9 fc7 := (flink fc7 0 8 fa35 (flink fc7 8 2 fa36 (flink fc7 10 1 fa37 fa38)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa34 : vz149 10 fb7 := shTransfer (p := vz149 10) shfb7 (@fstep 33554400 qz149 7 svfb7 (by decide +kernel) fa39)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa40 : vz149 10 ((fc2.drop 5).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa41 : vz149 10 ((fc2.drop 6).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa42 : vz149 10 ((fc2.drop 7).take 1) := by decide +kernel
abbrev fb8 := ((fc2.drop 8).take 1)
abbrev svfb8 : List St := [sx7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb8 : fb8 = svfb8 := by decide +kernel
abbrev fc8 := uz149 9 svfb8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa44 : vz149 9 ((fc8.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa45 : vz149 9 ((fc8.drop 9).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa46 : vz149 9 ((fc8.drop 10).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa47 : vz149 9 ((fc8.drop 13).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa48 : vz149 9 (fc8.drop 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa49 : vz149 9 fc8 := (flink fc8 0 9 fa44 (flink fc8 9 1 fa45 (flink fc8 10 3 fa46 (flink fc8 13 2 fa47 fa48))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa43 : vz149 10 fb8 := shTransfer (p := vz149 10) shfb8 (@fstep 33554400 qz149 7 svfb8 (by decide +kernel) fa49)
abbrev fb9 := ((fc2.drop 9).take 1)
abbrev svfb9 : List St := [sx8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb9 : fb9 = svfb9 := by decide +kernel
abbrev fc9 := uz149 9 svfb9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa51 : vz149 9 ((fc9.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa52 : vz149 9 (fc9.drop 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa53 : vz149 9 fc9 := (flink fc9 0 15 fa51 fa52)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa50 : vz149 10 fb9 := shTransfer (p := vz149 10) shfb9 (@fstep 33554400 qz149 7 svfb9 (by decide +kernel) fa53)
abbrev fb10 := ((fc2.drop 10).take 1)
abbrev svfb10 : List St := [sx12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb10 : fb10 = svfb10 := by decide +kernel
abbrev fc10 := uz149 9 svfb10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa55 : vz149 9 ((fc10.drop 0).take 2) := by decide +kernel
abbrev fb11 := ((fc10.drop 2).take 1)
abbrev svfb11 : List St := [sx9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb11 : fb11 = svfb11 := by decide +kernel
abbrev fc11 := uz149 8 svfb11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa57 : vz149 8 ((fc11.drop 0).take 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa58 : vz149 8 ((fc11.drop 16).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa59 : vz149 8 (fc11.drop 24) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa60 : vz149 8 fc11 := (flink fc11 0 16 fa57 (flink fc11 16 8 fa58 fa59))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa56 : vz149 9 fb11 := shTransfer (p := vz149 9) shfb11 (@fstep 33554400 qz149 6 svfb11 (by decide +kernel) fa60)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa61 : vz149 9 ((fc10.drop 3).take 1) := by decide +kernel
abbrev fb12 := ((fc10.drop 4).take 1)
abbrev svfb12 : List St := [sx10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb12 : fb12 = svfb12 := by decide +kernel
abbrev fc12 := uz149 8 svfb12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa63 : vz149 8 ((fc12.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa64 : vz149 8 (fc12.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa65 : vz149 8 fc12 := (flink fc12 0 18 fa63 fa64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa62 : vz149 9 fb12 := shTransfer (p := vz149 9) shfb12 (@fstep 33554400 qz149 6 svfb12 (by decide +kernel) fa65)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa66 : vz149 9 ((fc10.drop 5).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa67 : vz149 9 ((fc10.drop 8).take 1) := by decide +kernel
abbrev fb13 := ((fc10.drop 9).take 1)
abbrev svfb13 : List St := [sx11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb13 : fb13 = svfb13 := by decide +kernel
abbrev fc13 := uz149 8 svfb13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa69 : vz149 8 ((fc13.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa70 : vz149 8 ((fc13.drop 8).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa71 : vz149 8 (fc13.drop 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa72 : vz149 8 fc13 := (flink fc13 0 8 fa69 (flink fc13 8 11 fa70 fa71))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa68 : vz149 9 fb13 := shTransfer (p := vz149 9) shfb13 (@fstep 33554400 qz149 6 svfb13 (by decide +kernel) fa72)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa73 : vz149 9 ((fc10.drop 10).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa74 : vz149 9 ((fc10.drop 11).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa75 : vz149 9 ((fc10.drop 15).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa76 : vz149 9 ((fc10.drop 17).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa77 : vz149 9 ((fc10.drop 19).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa78 : vz149 9 ((fc10.drop 24).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa79 : vz149 9 (fc10.drop 29) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa80 : vz149 9 fc10 := (flink fc10 0 2 fa55 (flink fc10 2 1 fa56 (flink fc10 3 1 fa61 (flink fc10 4 1 fa62 (flink fc10 5 3 fa66 (flink fc10 8 1 fa67 (flink fc10 9 1 fa68 (flink fc10 10 1 fa73 (flink fc10 11 4 fa74 (flink fc10 15 2 fa75 (flink fc10 17 2 fa76 (flink fc10 19 5 fa77 (flink fc10 24 5 fa78 fa79)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa54 : vz149 10 fb10 := shTransfer (p := vz149 10) shfb10 (@fstep 33554400 qz149 7 svfb10 (by decide +kernel) fa80)
abbrev fb14 := ((fc2.drop 11).take 1)
abbrev svfb14 : List St := [sx14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb14 : fb14 = svfb14 := by decide +kernel
abbrev fc14 := uz149 9 svfb14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa82 : vz149 9 ((fc14.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa83 : vz149 9 ((fc14.drop 9).take 3) := by decide +kernel
abbrev fb15 := ((fc14.drop 12).take 1)
abbrev svfb15 : List St := [sx13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb15 : fb15 = svfb15 := by decide +kernel
abbrev fc15 := uz149 8 svfb15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa85 : vz149 8 ((fc15.drop 0).take 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa86 : vz149 8 (fc15.drop 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa87 : vz149 8 fc15 := (flink fc15 0 16 fa85 fa86)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa84 : vz149 9 fb15 := shTransfer (p := vz149 9) shfb15 (@fstep 33554400 qz149 6 svfb15 (by decide +kernel) fa87)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa88 : vz149 9 ((fc14.drop 13).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa89 : vz149 9 (fc14.drop 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa90 : vz149 9 fc14 := (flink fc14 0 9 fa82 (flink fc14 9 3 fa83 (flink fc14 12 1 fa84 (flink fc14 13 8 fa88 fa89))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa81 : vz149 10 fb14 := shTransfer (p := vz149 10) shfb14 (@fstep 33554400 qz149 7 svfb14 (by decide +kernel) fa90)
abbrev fb16 := ((fc2.drop 12).take 1)
abbrev svfb16 : List St := [sx15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb16 : fb16 = svfb16 := by decide +kernel
abbrev fc16 := uz149 9 svfb16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa92 : vz149 9 ((fc16.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa93 : vz149 9 ((fc16.drop 1).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa94 : vz149 9 ((fc16.drop 6).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa95 : vz149 9 ((fc16.drop 8).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa96 : vz149 9 (fc16.drop 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa97 : vz149 9 fc16 := (flink fc16 0 1 fa92 (flink fc16 1 5 fa93 (flink fc16 6 2 fa94 (flink fc16 8 13 fa95 fa96))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa91 : vz149 10 fb16 := shTransfer (p := vz149 10) shfb16 (@fstep 33554400 qz149 7 svfb16 (by decide +kernel) fa97)
abbrev fb17 := ((fc2.drop 13).take 1)
abbrev svfb17 : List St := [sx16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb17 : fb17 = svfb17 := by decide +kernel
abbrev fc17 := uz149 9 svfb17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa99 : vz149 9 ((fc17.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa100 : vz149 9 ((fc17.drop 6).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa101 : vz149 9 (fc17.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa102 : vz149 9 fc17 := (flink fc17 0 6 fa99 (flink fc17 6 5 fa100 fa101))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa98 : vz149 10 fb17 := shTransfer (p := vz149 10) shfb17 (@fstep 33554400 qz149 7 svfb17 (by decide +kernel) fa102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa103 : vz149 10 ((fc2.drop 14).take 1) := by decide +kernel
abbrev fb18 := ((fc2.drop 15).take 1)
abbrev svfb18 : List St := [sx17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb18 : fb18 = svfb18 := by decide +kernel
abbrev fc18 := uz149 9 svfb18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa105 : vz149 9 ((fc18.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa106 : vz149 9 (fc18.drop 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa107 : vz149 9 fc18 := (flink fc18 0 6 fa105 fa106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa104 : vz149 10 fb18 := shTransfer (p := vz149 10) shfb18 (@fstep 33554400 qz149 7 svfb18 (by decide +kernel) fa107)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa108 : vz149 10 ((fc2.drop 16).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa109 : vz149 10 ((fc2.drop 18).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa110 : vz149 10 ((fc2.drop 19).take 1) := by decide +kernel
abbrev fb19 := ((fc2.drop 20).take 1)
abbrev svfb19 : List St := [sx18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb19 : fb19 = svfb19 := by decide +kernel
abbrev fc19 := uz149 9 svfb19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa112 : vz149 9 ((fc19.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa113 : vz149 9 (fc19.drop 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa114 : vz149 9 fc19 := (flink fc19 0 8 fa112 fa113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa111 : vz149 10 fb19 := shTransfer (p := vz149 10) shfb19 (@fstep 33554400 qz149 7 svfb19 (by decide +kernel) fa114)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa115 : vz149 10 ((fc2.drop 21).take 1) := by decide +kernel
abbrev fb20 := ((fc2.drop 22).take 1)
abbrev svfb20 : List St := [sx19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb20 : fb20 = svfb20 := by decide +kernel
abbrev fc20 := uz149 9 svfb20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa117 : vz149 9 ((fc20.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa118 : vz149 9 ((fc20.drop 8).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa119 : vz149 9 (fc20.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa120 : vz149 9 fc20 := (flink fc20 0 8 fa117 (flink fc20 8 5 fa118 fa119))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa116 : vz149 10 fb20 := shTransfer (p := vz149 10) shfb20 (@fstep 33554400 qz149 7 svfb20 (by decide +kernel) fa120)
abbrev fb21 := ((fc2.drop 23).take 1)
abbrev svfb21 : List St := [sx20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb21 : fb21 = svfb21 := by decide +kernel
abbrev fc21 := uz149 9 svfb21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa122 : vz149 9 ((fc21.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa123 : vz149 9 (fc21.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa124 : vz149 9 fc21 := (flink fc21 0 18 fa122 fa123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa121 : vz149 10 fb21 := shTransfer (p := vz149 10) shfb21 (@fstep 33554400 qz149 7 svfb21 (by decide +kernel) fa124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa125 : vz149 10 ((fc2.drop 24).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa126 : vz149 10 ((fc2.drop 25).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa127 : vz149 10 ((fc2.drop 27).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa128 : vz149 10 ((fc2.drop 29).take 1) := by decide +kernel
abbrev fb22 := ((fc2.drop 30).take 1)
abbrev svfb22 : List St := [sx21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb22 : fb22 = svfb22 := by decide +kernel
abbrev fc22 := uz149 9 svfb22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa130 : vz149 9 ((fc22.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa131 : vz149 9 (fc22.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa132 : vz149 9 fc22 := (flink fc22 0 13 fa130 fa131)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa129 : vz149 10 fb22 := shTransfer (p := vz149 10) shfb22 (@fstep 33554400 qz149 7 svfb22 (by decide +kernel) fa132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa133 : vz149 10 ((fc2.drop 31).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa134 : vz149 10 ((fc2.drop 32).take 3) := by decide +kernel
abbrev fb23 := ((fc2.drop 35).take 1)
abbrev svfb23 : List St := [sx22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb23 : fb23 = svfb23 := by decide +kernel
abbrev fc23 := uz149 9 svfb23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa136 : vz149 9 ((fc23.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa137 : vz149 9 (fc23.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa138 : vz149 9 fc23 := (flink fc23 0 13 fa136 fa137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa135 : vz149 10 fb23 := shTransfer (p := vz149 10) shfb23 (@fstep 33554400 qz149 7 svfb23 (by decide +kernel) fa138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa139 : vz149 10 (fc2.drop 36) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa140 : vz149 10 fc2 := (flink fc2 0 1 fa10 (flink fc2 1 1 fa16 (flink fc2 2 1 fa20 (flink fc2 3 1 fa30 (flink fc2 4 1 fa34 (flink fc2 5 1 fa40 (flink fc2 6 1 fa41 (flink fc2 7 1 fa42 (flink fc2 8 1 fa43 (flink fc2 9 1 fa50 (flink fc2 10 1 fa54 (flink fc2 11 1 fa81 (flink fc2 12 1 fa91 (flink fc2 13 1 fa98 (flink fc2 14 1 fa103 (flink fc2 15 1 fa104 (flink fc2 16 2 fa108 (flink fc2 18 1 fa109 (flink fc2 19 1 fa110 (flink fc2 20 1 fa111 (flink fc2 21 1 fa115 (flink fc2 22 1 fa116 (flink fc2 23 1 fa121 (flink fc2 24 1 fa125 (flink fc2 25 2 fa126 (flink fc2 27 2 fa127 (flink fc2 29 1 fa128 (flink fc2 30 1 fa129 (flink fc2 31 1 fa133 (flink fc2 32 3 fa134 (flink fc2 35 1 fa135 fa139)))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa9 : vz149 11 fb2 := shTransfer (p := vz149 11) shfb2 (@fstep 33554400 qz149 8 svfb2 (by decide +kernel) fa140)
abbrev qz197 : List (ℕ × ℕ) := [(31389600,9),(32472000,9),(24141536,8),(24895200,9),(980896,7),(1014720,7),(1048544,8),(22042272,6),(22730400,7),(23091904,6),(23812800,7),(27060000,8),(28142400,8),(29224800,9),(30278528,6),(30306304,6),(30307200,7),(31359904,7),(32471040,7),(32538592,8),(22708896,6),(23812096,6),(372064,6),(507360,6),(845600,6)]
abbrev vz197 := fl 33554400 qz197
abbrev uz197 := fk 33554400 qz197
abbrev sw39 := packW 992 134217727 (appendWord 201720577 9277520992061359619) (68719738881 * 2^90) 0
abbrev sw40 := packW 31744 18014398375264256 (appendWord 806882310 216595820826335244) (68719738881 * 2^84) 0
abbrev sw41 := packW 1015808 (68719476735 * 2^54) maskWord43 ((appendWord 274877906944 4399120252929) * 2^12) 0
abbrev sw42 := packW 32505856 (511 * 2^90) (appendWord 32275292400 8663832833053409760) ((appendWord 73201086130814976 4161) * 2^24) 0
abbrev sw43 := packW 1082400 9205357706930552832 (appendWord 2218926352 9819010544127197729) (appendWord 4611703614976557312 1170935904190070848) 0
abbrev sw44 := packW 2164800 (appendWord 255 9223372036854776319) (appendWord 4572333090 1227376318015899716) (appendWord (appendWord 65536 72057873278959620) 285873039998977) 0
abbrev sw45 := packW 8659200 17979214271348736 (appendWord 18289332360 4909505272063598864) ((appendWord 1143492092887040 285942816440385) * 2^12) 0
abbrev sw46 := packW 17318400 (262143 * 2^81) (appendWord 672401925 180496517355279370) (65 * 2^132) 0
abbrev sx24 : St := ⟨0,(appendWord (appendWord 2263592 7027331075698876806) 1756832768924452896),[sw39,sw40,sw41,sw42,sw43,sw44,sw45,sw46]⟩
abbrev ez197 : List St := [sx24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz197 : rootsFor 33554400 10 qz197 (inpA 895) [17318416,8659208,2164802,1082401,32505856,1015808,31744,992] = ez197 := by decide +kernel
abbrev fb24 := ez197
abbrev svfb24 : List St := [sx24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb24 : fb24 = svfb24 := by decide +kernel
abbrev fc24 := uz197 9 svfb24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa142 : vz197 9 ((fc24.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa143 : vz197 9 ((fc24.drop 7).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa144 : vz197 9 ((fc24.drop 10).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa145 : vz197 9 ((fc24.drop 17).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa146 : vz197 9 ((fc24.drop 20).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa147 : vz197 9 ((fc24.drop 24).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa148 : vz197 9 ((fc24.drop 26).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa149 : vz197 9 (fc24.drop 36) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa150 : vz197 9 fc24 := (flink fc24 0 7 fa142 (flink fc24 7 3 fa143 (flink fc24 10 7 fa144 (flink fc24 17 3 fa145 (flink fc24 20 4 fa146 (flink fc24 24 2 fa147 (flink fc24 26 10 fa148 fa149)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa141 : vz197 10 fb24 := shTransfer (p := vz197 10) shfb24 (@fstep 33554400 qz197 7 svfb24 (by decide +kernel) fa150)
abbrev qy102 : List (ℕ × ℕ) := [(27060000,8),(28142400,8),(29197152,8),(913248,7),(11906400,7),(28340064,7),(29223936,7),(20565600,7),(27034400,7),(28115776,7),(372064,6),(845600,6),(879424,6),(26240800,6),(27059200,6),(27290432,6),(28141568,6),(3247200,6),(9741600,6),(11545952,6),(11895136,6),(19483200,6),(19943008,6),(885600,5),(912384,5),(11906048,5),(25977600,5),(11616,5),(28512,5),(101472,5),(304416,5),(360800,5),(642656,5),(852800,5),(3148896,5),(9732384,5),(10824000,5),(18893376,5),(19464768,5),(20546144,5)]
abbrev vy102 := fl 29224800 qy102
abbrev uy102 := fk 29224800 qy102
abbrev sw47 := packW 27648 4294901760 868082074056920076 ((appendWord ((appendWord 1143492160012292 262145) * 2^44) 4466765987841) * 2^12) 0
abbrev sw48 := packW 884736 72057589742960640 1157442765409226768 ((appendWord ((appendWord 17592253153280 18295873486454785) * 2^20) 1153202979583557633) * 2^30) 0
abbrev sw49 := packW 28311552 18374686479671623680 16204198715729174752 ((appendWord (1171221845949546561 * 2^56) 18300271532703745) * 2^18) 0
abbrev sw50 := packW 1082400 1095233372160 2387225703656530209 (appendWord ((appendWord ((appendWord 260 1152925902653358081) * 2^20) 18014398526521345) * 2^8) 18014398509482048) 0
abbrev sw51 := packW 2164800 280375465083135 4919131752989213764 (appendWord (appendWord (18014398526259201 * 2^28) 17592187109380) 281474976710657) 0
abbrev sw52 := packW 8659200 4278255360 10416984888683040912 ((appendWord ((appendWord 17871358935044 281474976710721) * 2^20) 1152921504606846977) * 2^42) 0
abbrev sx25 : St := ⟨0,(appendWord (appendWord (appendWord 151837353846882 9955385690581862936) 7100532441003614598) 2891458468781623328),[sw47,sw48,sw49,sw50,sw51,sw52]⟩
abbrev sw53 := packW 17318400 18446462598732840960 723401728380766730 ((appendWord ((appendWord 1143766971859200 1153202979583823937) * 2^14) 68719476737) * 2^24) 0
abbrev sx26 : St := ⟨0,(appendWord (appendWord (appendWord 156305176537187 9662651697618717224) 11639017373300187526) 1738541362204510240),[sw47,sw48,sw49,sw50,sw51,sw53]⟩
abbrev sx27 : St := ⟨0,(appendWord (appendWord (appendWord 151837337065570 9667084928770345496) 7027348672182002058) 1738818439134709793),[sw47,sw48,sw49,sw50,sw52,sw53]⟩
abbrev sx28 : St := ⟨0,(appendWord (appendWord (appendWord 151907146799266 9662581329142975000) 11639017102784356998) 1756551362667481184),[sw47,sw48,sw49,sw51,sw52,sw53]⟩
abbrev sx29 : St := ⟨0,(appendWord (appendWord (appendWord 151837336803426 9662581328874539544) 7027331079994892678) 1738536964157999136),[sw47,sw48,sw49,sw50,sw51,sw52,sw53]⟩
abbrev ey102 : List St := [sx25,sx26,sx27,sx28,sx29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy102 : rootsFor 29224800 9 qy102 (inpA 1021) [] = ey102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa151 : vy102 9 ((ey102.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa152 : vy102 9 ((ey102.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa153 : vy102 9 ((ey102.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa154 : vy102 9 (ey102.drop 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa155 : vy102 9 ey102 := (flink ey102 0 2 fa151 (flink ey102 2 1 fa152 (flink ey102 3 1 fa153 fa154)))
abbrev qz318 : List (ℕ × ℕ) := [(31389629,10),(32472030,10),(1048575,10),(24141559,9),(24895223,10),(980925,8),(1014750,8),(29224827,10),(30278556,7),(30306332,7),(30307228,8),(31389600,9),(32472000,9),(33554400,10),(507375,8)]
abbrev vz318 := fl 33554431 qz318
abbrev uz318 := fk 33554431 qz318
abbrev sw54 := packW 17318896 (appendWord (268435455 * 2^62) 4398046511103) (appendWord (appendWord 1507420 103589114007280641) 8072069112154292592) 0 0
abbrev sw55 := packW 17318416 (268435455 * 2^126) (appendWord (appendWord 1376340 94581364963169281) 5766085356861784400) (2^84) 0
abbrev sw56 := packW 31744 (4398046511103 * 2^42) (appendWord (appendWord 1572960 108092988529336321) 9225060989800546688) 281474976710656 0
abbrev sw57 := packW 1015808 (72057594037927935 * 2^84) ((appendWord (appendWord 4096 4611967510585016384) 72061992352890881) * 2^9) 262144 0
abbrev sw58 := packW 32505856 (16383 * 2^140) ((appendWord (appendWord 61443 13839280437646590912) 1080929885293363215) * 2^10) ((appendWord 256 17039361) * 2^12) 0
abbrev sw59 := packW 1082401 (72053195991433215 * 2^42) (appendWord (appendWord 4329736 4909223229040691268) 2382549622167454753) (appendWord 256 1171217446812516416) 0
abbrev sw60 := packW 2164802 (appendWord 281457796841472 16383) (appendWord (appendWord 8921632 9836461956169605256) 9377066754919925890) 74958193674004987905 0
abbrev sw61 := packW 8659208 (72053195991433215 * 2^28) (appendWord (appendWord 35686530 2452359677259317794) 614778872260600328) 17039360 0
abbrev sx30 : St := ⟨17318896,(appendWord 34103686 1756832768907675680),[sw54,sw55,sw56,sw57,sw58,sw59,sw60,sw61]⟩
abbrev sw62 := packW 992 4398046511103 (appendWord ((appendWord 192 216185977058672643) * 2^11) 6917951265877524576) 18014398509481984 0
abbrev sx31 : St := ⟨0,(appendWord 35152262 1756832768907675680),[sw62,sw56,sw57,sw58,sw59,sw60,sw61,sw55]⟩
abbrev ez318 : List St := [sx31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz318 : rootsFor 33554431 11 qz318 (inpA 894) [17318416,8659208,2164802,1082401] = ez318 := by decide +kernel
abbrev fb25 := ez318
abbrev svfb25 : List St := [sx31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb25 : fb25 = svfb25 := by decide +kernel
abbrev fc25 := uz318 10 svfb25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa157 : vz318 10 ((fc25.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa158 : vz318 10 ((fc25.drop 2).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa159 : vz318 10 ((fc25.drop 5).take 2) := by decide +kernel
abbrev fb26 := ((fc25.drop 7).take 1)
abbrev svfb26 : List St := [sx30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb26 : fb26 = svfb26 := by decide +kernel
abbrev fc26 := uz318 9 svfb26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa161 : vz318 9 ((fc26.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa162 : vz318 9 (fc26.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa163 : vz318 9 fc26 := (flink fc26 0 13 fa161 fa162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa160 : vz318 10 fb26 := shTransfer (p := vz318 10) shfb26 (@fstep 33554431 qz318 7 svfb26 (by decide +kernel) fa163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa164 : vz318 10 ((fc25.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa165 : vz318 10 ((fc25.drop 11).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa166 : vz318 10 ((fc25.drop 13).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa167 : vz318 10 ((fc25.drop 15).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa168 : vz318 10 (fc25.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa169 : vz318 10 fc25 := (flink fc25 0 2 fa157 (flink fc25 2 3 fa158 (flink fc25 5 2 fa159 (flink fc25 7 1 fa160 (flink fc25 8 3 fa164 (flink fc25 11 2 fa165 (flink fc25 13 2 fa166 (flink fc25 15 3 fa167 fa168))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa156 : vz318 11 fb25 := shTransfer (p := vz318 11) shfb25 (@fstep 33554431 qz318 8 svfb25 (by decide +kernel) fa169)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z206 : E 33554431 860 12 [] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z207 : E 33554431 828 12 [1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z208 : E 33554431 636 12 [2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z209 : E 33554431 380 12 [8659208,2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z210 : E 33554431 892 12 [17318416,8659208,2164802,1082401] := zz ee (by decide +kernel)
lemma z211 : E 33554431 892 12 [8659208,2164802,1082401] := rootFree_split 17318416 (by decide) z209 z210
lemma z212 : E 33554431 892 12 [2164802,1082401] := rootFree_split 8659208 (by decide) z208 z211
lemma z213 : E 33554431 892 12 [1082401] := rootFree_split 2164802 (by decide) z207 z212
lemma z214 : E 33554431 892 12 [] := rootFree_split 1082401 (by decide) z206 z213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z215 : E 33554431 857 12 [31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z216 : E 33554431 825 12 [1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z217 : E 33554431 633 12 [2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z218 : E 33554431 377 12 [8659208,2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z219 : E 33554431 889 12 [17318416,8659208,2164802,1082401,31] := zz ee (by decide +kernel)
lemma z220 : E 33554431 889 12 [8659208,2164802,1082401,31] := rootFree_split 17318416 (by decide) z218 z219
lemma z221 : E 33554431 889 12 [2164802,1082401,31] := rootFree_split 8659208 (by decide) z217 z220
lemma z222 : E 33554431 889 12 [1082401,31] := rootFree_split 2164802 (by decide) z216 z221
lemma z223 : E 33554431 889 12 [31] := rootFree_split 1082401 (by decide) z215 z222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z224 : E 33554431 853 12 [31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z225 : E 33554431 821 12 [1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z226 : E 33554431 629 12 [2164802,1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z227 : E 33554431 373 12 [8659208,2164802,1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z228 : E 33554431 885 12 [17318416,8659208,2164802,1082401,31744,31] := zz ee (by decide +kernel)
lemma z229 : E 33554431 885 12 [8659208,2164802,1082401,31744,31] := rootFree_split 17318416 (by decide) z227 z228
lemma z230 : E 33554431 885 12 [2164802,1082401,31744,31] := rootFree_split 8659208 (by decide) z226 z229
lemma z231 : E 33554431 885 12 [1082401,31744,31] := rootFree_split 2164802 (by decide) z225 z230
lemma z232 : E 33554431 885 12 [31744,31] := rootFree_split 1082401 (by decide) z224 z231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z233 : E 33554431 845 12 [1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z234 : E 33554431 813 12 [1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z235 : E 33554431 621 12 [2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z236 : E 33554431 365 12 [8659208,2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z237 : E 33554431 877 12 [17318416,8659208,2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
lemma z238 : E 33554431 877 12 [8659208,2164802,1082401,1015808,31744,31] := rootFree_split 17318416 (by decide) z236 z237
lemma z239 : E 33554431 877 12 [2164802,1082401,1015808,31744,31] := rootFree_split 8659208 (by decide) z235 z238
lemma z240 : E 33554431 877 12 [1082401,1015808,31744,31] := rootFree_split 2164802 (by decide) z234 z239
lemma z241 : E 33554431 877 12 [1015808,31744,31] := rootFree_split 1082401 (by decide) z233 z240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z242 : E 33554431 861 12 [32505856,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z243 : E 33554431 829 12 [1082401,32505856,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z244 : E 33554431 637 12 [2164802,1082401,32505856,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z245 : E 33554431 381 12 [8659208,2164802,1082401,32505856,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z118 : E 33554400 857 11 [] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z119 : E 33554400 825 11 [1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z120 : E 33554400 633 11 [2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z121 : E 33554400 377 11 [8659208,2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z122 : E 33554400 889 11 [17318416,8659208,2164802,1082401] := zz ee (by decide +kernel)
lemma z123 : E 33554400 889 11 [8659208,2164802,1082401] := rootFree_split 17318416 (by decide) z121 z122
lemma z124 : E 33554400 889 11 [2164802,1082401] := rootFree_split 8659208 (by decide) z120 z123
lemma z125 : E 33554400 889 11 [1082401] := rootFree_split 2164802 (by decide) z119 z124
lemma z126 : E 33554400 889 11 [] := rootFree_split 1082401 (by decide) z118 z125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z127 : E 33554400 853 11 [31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z128 : E 33554400 821 11 [1082401,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z129 : E 33554400 629 11 [2164802,1082401,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z130 : E 33554400 373 11 [8659208,2164802,1082401,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z131 : E 33554400 885 11 [17318416,8659208,2164802,1082401,31744] := zz ee (by decide +kernel)
lemma z132 : E 33554400 885 11 [8659208,2164802,1082401,31744] := rootFree_split 17318416 (by decide) z130 z131
lemma z133 : E 33554400 885 11 [2164802,1082401,31744] := rootFree_split 8659208 (by decide) z129 z132
lemma z134 : E 33554400 885 11 [1082401,31744] := rootFree_split 2164802 (by decide) z128 z133
lemma z135 : E 33554400 885 11 [31744] := rootFree_split 1082401 (by decide) z127 z134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z136 : E 33554400 845 11 [1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z137 : E 33554400 813 11 [1082401,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z138 : E 33554400 621 11 [2164802,1082401,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z139 : E 33554400 365 11 [8659208,2164802,1082401,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z140 : E 33554400 877 11 [17318416,8659208,2164802,1082401,1015808,31744] := zz ee (by decide +kernel)
lemma z141 : E 33554400 877 11 [8659208,2164802,1082401,1015808,31744] := rootFree_split 17318416 (by decide) z139 z140
lemma z142 : E 33554400 877 11 [2164802,1082401,1015808,31744] := rootFree_split 8659208 (by decide) z138 z141
lemma z143 : E 33554400 877 11 [1082401,1015808,31744] := rootFree_split 2164802 (by decide) z137 z142
lemma z144 : E 33554400 877 11 [1015808,31744] := rootFree_split 1082401 (by decide) z136 z143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z145 : E 33554400 861 11 [32505856,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z146 : E 33554400 829 11 [1082401,32505856,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z147 : E 33554400 637 11 [2164802,1082401,32505856,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z148 : E 33554400 381 11 [8659208,2164802,1082401,32505856,1015808,31744] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_820000_3 : SubRefute 820000 3 :=
  proveMask 557312 511 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y28 : X 27034400 1021 6 := xx (uu ub_820000_3 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y25 : X 25953024 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y26 : X 28115776 1021 6 := xx (cc y25 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y11 : X 30278528 893 6 := moveCond 18056 18064 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y43 : X 951200 893 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y88 : X 852800 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y90 : X 360800 1021 4 := moveCond 18056 18186 false y88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y97 : X 11895136 1021 5 := xx (cc y90 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y31 : X 14057888 893 5 := moveCond 18056 18064 false y97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y30 : X 22708896 895 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y41 : X 918400 893 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y42 : X 426400 893 4 := moveCond 18056 18081 false y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y40 : X 9732384 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y39 : X 21627520 893 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y38 : X 22020768 893 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y37 : X 30409632 1021 4 := xx ee (by decide +kernel)
lemma ub_29361024_3 : SubRefute 29361024 3 :=
  moveMask 18592 18578 false ub_820000_3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y36 : X 295200 1021 3 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y44 : X 31359904 893 8 := xx (ss y28 (by decide) (cc y11 (cc y43 (cc y31 (ss y30 (by decide) (cc y42 (cc y41 (ss y40 (by decide) (cc y39 (cc y38 (ss y25 (by decide) (ss y37 (by decide) (uu ub_820000_3 (uu ub_29361024_3 (ss y36 (by decide) ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y53 : X 31389600 893 9 := xx (cc y44 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_29223936_6 : SubRefute 29223936 6 :=
  proveMask 17409024 68719476735 0 0 [] ball_nil (by decide +kernel)
lemma ub_31359904_6 : SubRefute 31359904 6 :=
  moveMask 18064 18066 false ub_29223936_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_980896_6 : SubRefute 980896 6 :=
  proveMask 701824 4294967295 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_30307200_6 : SubRefute 30307200 6 :=
  proveMask 17445248 34359738367 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_845600_5 : SubRefute 845600 5 :=
  proveMask 566528 1048575 0 0 [] ball_nil (by decide +kernel)
lemma ub_27059200_5 : SubRefute 27059200 5 :=
  moveMask 18144 18568 false ub_845600_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_22042272_5 : SubRefute 22042272 5 :=
  proveMask 16782464 1048575 0 0 [] ball_nil (by decide +kernel)
lemma ub_27034400_5 : SubRefute 27034400 5 :=
  moveMask 18144 18696 false ub_22042272_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o27060000k7 : X 27060000 1023 7 := xx (uu ub_27059200_5 (uu ub_27034400_5 (uu ub_845600_5 ee))) (by decide +kernel)
lemma ub_27060000_7 : SubRefute 27060000 7 := subRefute_of_all o27060000k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_31389600_8 : SubRefute 31389600 8 :=
  proveMask 17479040 9223372036854775807 8521760 8525921 [(31359904,7),(980896,7),(30307200,7),(27060000,8)] (bc ub_31359904_6 (bc ub_980896_6 (bc ub_30307200_6 (bc ub_27060000_7 ball_nil)))) (by decide +kernel)
lemma ub_32472000_8 : SubRefute 32472000 8 :=
  moveMask 18064 18057 false ub_31389600_8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_372064_5 : SubRefute 372064 5 :=
  proveMask 107840 262143 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y49 : X 507360 893 7 := xx (uu ub_372064_5 (cc y42 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_947072_4 : SubRefute 947072 4 :=
  proveMask 668032 262143 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y52 : X 980896 893 7 := xx (uu ub_845600_5 (cc y43 (uu ub_947072_4 (cc y42 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y51 : X 1048544 893 8 := xx (cc y49 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y50 : X 16236000 893 8 := xx (cc y49 ee) (by decide +kernel)
lemma ub_23091904_5 : SubRefute 23091904 5 :=
  moveMask 18064 18057 false ub_22042272_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y47 : X 24141536 895 7 := xx (uu ub_22042272_5 (uu ub_23091904_5 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_22730400_6 : SubRefute 22730400 6 :=
  proveMask 17470592 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_23812800_6 : SubRefute 23812800 6 :=
  moveMask 18064 18057 false ub_22730400_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_20565600_5 : SubRefute 20565600 5 :=
  proveMask 17400896 68719476735 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y46 : X 777952 895 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y48 : X 24895200 895 8 := xx (cc y47 (uu ub_22730400_6 (uu ub_23812800_6 (uu ub_20565600_5 (uu ub_22042272_5 (uu ub_23091904_5 (cc y46 (cc y30 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y45 : X 33522656 893 8 := xx (cc y44 ee) (by decide +kernel)
lemma ub_1014720_6 : SubRefute 1014720 6 :=
  moveMask 18064 18057 false ub_980896_6 (by decide +kernel)
lemma ub_28142400_7 : SubRefute 28142400 7 :=
  moveMask 18064 18057 false ub_27060000_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_29224800_8 : SubRefute 29224800 8 :=
  proveMask 17409344 0xffffffffffffffff 2080 2080 [(28142400,8),(27060000,8)] (bc ub_28142400_7 (bc ub_27060000_7 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32538592_7 : SubRefute 32538592 7 :=
  proveMask 16790976 72057594037927935 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y35 : X 777952 893 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y32 : X 14071200 893 6 := xx (cc y31 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y34 : X 7576800 893 6 := moveCond 18120 18072 false y32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y29 : X 29197152 1021 7 := xx (cc y28 (cc y26 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y27 : X 32441280 893 6 := xx (ss y26 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_913248_6 : SubRefute 913248 6 :=
  proveMask 632128 34359738367 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_372075_6 : SubRefute 372075 6 :=
  proveMask 107840 68719476735 0 0 [] ball_nil (by decide +kernel)
lemma ub_11906400_6 : SubRefute 11906400 6 :=
  moveMask 18060 18056 false ub_372075_6 (by decide +kernel)
lemma ub_26240800_5 : SubRefute 26240800 5 :=
  moveMask 18056 18120 false ub_22042272_5 (by decide +kernel)
lemma ub_27290432_5 : SubRefute 27290432 5 :=
  moveMask 18064 18121 false ub_22042272_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_28340064_6 : SubRefute 28340064 6 :=
  proveMask 16786752 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_30306304_5 : SubRefute 30306304 5 :=
  moveMask 18144 18578 false ub_845600_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_30439328_5 : SubRefute 30439328 5 :=
  proveMask 16790912 68719476735 0 0 [] ball_nil (by decide +kernel)
lemma ub_31488960_5 : SubRefute 31488960 5 :=
  moveMask 18064 18057 false ub_30439328_5 (by decide +kernel)
lemma ub_32471040_6 : SubRefute 32471040 6 :=
  moveMask 18056 18058 false ub_29223936_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y24 : X 32736 1021 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z149 : E 33554400 893 11 [17318416,8659208,2164802,1082401,32505856,1015808,31744] := zz (cc y44 (cc y53 (uu ub_32472000_8 (cc y49 (cc y52 (cc y51 (cc y50 (ss y47 (by decide) (ss y48 (by decide) (cc y11 (cc y45 (uu ub_1014720_6 (uu ub_22042272_5 (uu ub_22730400_6 (uu ub_23091904_5 (uu ub_23812800_6 (uu ub_27060000_7 (uu ub_28142400_7 (uu ub_29224800_8 (uu ub_30307200_6 (uu ub_32538592_7 (cc y35 (cc y34 (cc y31 (cc y32 (ss y30 (by decide) (ss y28 (by decide) (ss y26 (by decide) (ss y29 (by decide) (cc y27 (uu ub_913248_6 (uu ub_11906400_6 (uu ub_26240800_5 (uu ub_27290432_5 (uu ub_28340064_6 (uu ub_30306304_5 (uu ub_30439328_5 (uu ub_31488960_5 (uu ub_32471040_6 (ss y24 (by decide) ee)))))))))))))))))))))))))))))))))))))))) (@fdone 33554400 11 893 [17318416,8659208,2164802,1082401,32505856,1015808,31744] qz149 (by decide +kernel) (shTransfer (p := vz149 11) shz149 fa9))
lemma z150 : E 33554400 893 11 [8659208,2164802,1082401,32505856,1015808,31744] := rootFree_split 17318416 (by decide) z148 z149
lemma z151 : E 33554400 893 11 [2164802,1082401,32505856,1015808,31744] := rootFree_split 8659208 (by decide) z147 z150
lemma z152 : E 33554400 893 11 [1082401,32505856,1015808,31744] := rootFree_split 2164802 (by decide) z146 z151
lemma z153 : E 33554400 893 11 [32505856,1015808,31744] := rootFree_split 1082401 (by decide) z145 z152
lemma z154 : E 33554400 893 11 [1015808,31744] := rootFree_split 32505856 (by decide) z144 z153
lemma z155 : E 33554400 893 11 [31744] := rootFree_split 1015808 (by decide) z135 z154
lemma z156 : E 33554400 893 11 [] := rootFree_split 31744 (by decide) z126 z155
lemma y7000 : X 33554400 893 11 := subRefuteFrom_of_rootFree z156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z246 : E 33554431 893 12 [17318416,8659208,2164802,1082401,32505856,1015808,31744,31] := zz (cc y7000 ee) (by decide +kernel)
lemma z247 : E 33554431 893 12 [8659208,2164802,1082401,32505856,1015808,31744,31] := rootFree_split 17318416 (by decide) z245 z246
lemma z248 : E 33554431 893 12 [2164802,1082401,32505856,1015808,31744,31] := rootFree_split 8659208 (by decide) z244 z247
lemma z249 : E 33554431 893 12 [1082401,32505856,1015808,31744,31] := rootFree_split 2164802 (by decide) z243 z248
lemma z250 : E 33554431 893 12 [32505856,1015808,31744,31] := rootFree_split 1082401 (by decide) z242 z249
lemma z251 : E 33554431 893 12 [1015808,31744,31] := rootFree_split 32505856 (by decide) z241 z250
lemma z252 : E 33554431 893 12 [31744,31] := rootFree_split 1015808 (by decide) z232 z251
lemma z253 : E 33554431 893 12 [31] := rootFree_split 31744 (by decide) z223 z252
lemma z254 : E 33554431 893 12 [] := rootFree_split 31 (by decide) z214 z253
lemma coreX893 : X 33554431 893 12 := subRefuteFrom_of_rootFree z254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z314 : E 33554431 862 11 [] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z315 : E 33554431 830 11 [1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z316 : E 33554431 638 11 [2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z317 : E 33554431 382 11 [8659208,2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_27059225_6 : SubRefute 27059225 6 :=
  proveMask 17343488 34359738367 0 0 [] ball_nil (by decide +kernel)
lemma ub_845625_6 : SubRefute 845625 6 :=
  moveMask 18144 18568 false ub_27059225_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y5 : X 27060025 991 8 := xx (uu ub_27060000_7 (uu ub_845625_6 (uu ub_27059225_6 (uu ub_845600_5 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z59 : E 31389629 990 9 [] := zz (ss y5 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_980925_7 : SubRefute 980925 7 :=
  proveMask 701824 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)
lemma ub_30278556_6 : SubRefute 30278556 6 :=
  moveMask 18064 18066 false ub_27059225_6 (by decide +kernel)
lemma ub_30306332_6 : SubRefute 30306332 6 :=
  moveMask 18056 18066 false ub_27059225_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_30307228_7 : SubRefute 30307228 7 :=
  proveMask 17445248 72057594037927935 2080 2080 [(30307200,7),(30306332,7)] (bc ub_30307200_6 (bc ub_30306332_6 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y8 : X 22042293 894 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y7 : X 22730421 895 7 := xx (uu ub_22730400_6 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y6 : X 31359933 895 7 := xx (uu ub_30278556_6 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z60 : E 31389629 894 9 [1082401] := zz (uu ub_980925_7 (uu ub_30278556_6 (uu ub_30306332_6 (uu ub_30307228_7 (uu ub_31389600_8 (cc y8 (ss y7 (by decide) (ss y6 (by decide) ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y3 : X 27059200 511 6 := moveCond 18593 18648 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y4 : X 27059225 511 7 := xx (cc y3 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y9 : X 845625 766 7 := moveCond 18144 18568 false y4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : E 31389629 766 9 [4329604,1082401] := zz (cc y9 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z62 : E 31389629 510 9 [8659208,4329604,1082401] := zz (ss y4 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_27060025_7 : SubRefute 27060025 7 :=
  proveMask 17343744 18014398509481983 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7399_4 : SubRefute 7399 4 :=
  proveMask 5312 1048575 0 0 [] ball_nil (by decide +kernel)
lemma ub_426413_4 : SubRefute 426413 4 :=
  moveMask 18120 18072 false ub_7399_4 (by decide +kernel)
lemma ub_844825_4 : SubRefute 844825 4 :=
  moveMask 18072 18659 false ub_7399_4 (by decide +kernel)
lemma ub_918428_4 : SubRefute 918428 4 :=
  moveMask 18136 18083 false ub_7399_4 (by decide +kernel)
lemma ub_946204_4 : SubRefute 946204 4 :=
  moveMask 18072 18083 false ub_7399_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_947100_5 : SubRefute 947100 5 :=
  proveMask 668032 68719476735 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_22042293_5 : SubRefute 22042293 5 :=
  proveMask 16782464 4294967295 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_22730421_6 : SubRefute 22730421 6 :=
  proveMask 17470592 72057594037927935 0 0 [] ball_nil (by decide +kernel)
lemma ub_26240825_5 : SubRefute 26240825 5 :=
  moveMask 18056 18120 false ub_22042293_5 (by decide +kernel)
lemma ub_27034425_5 : SubRefute 27034425 5 :=
  moveMask 18144 18696 false ub_22042293_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z63 : E 31389629 1022 9 [17318416,8659208,4329604,1082401] := zz (uu ub_845625_6 (uu ub_980925_7 (uu ub_27059225_6 (uu ub_27060000_7 (uu ub_27060025_7 (uu ub_30278556_6 (uu ub_30306332_6 (uu ub_30307228_7 (uu ub_31389600_8 (uu ub_426413_4 (uu ub_844825_4 (uu ub_845600_5 (uu ub_918428_4 (uu ub_946204_4 (uu ub_947100_5 (uu ub_980896_6 (uu ub_22042272_5 (uu ub_22042293_5 (uu ub_22730400_6 (uu ub_22730421_6 (uu ub_26240800_5 (uu ub_26240825_5 (uu ub_27034400_5 (uu ub_27034425_5 (uu ub_27059200_5 ee))))))))))))))))))))))))) (@fdone 31389629 9 1022 [17318416,8659208,4329604,1082401] qz63 (by decide +kernel) (shTransfer (p := vz63 9) shz63 fa5))
lemma z64 : E 31389629 1022 9 [8659208,4329604,1082401] := rootFree_split 17318416 (by decide) z62 z63
lemma z65 : E 31389629 1022 9 [4329604,1082401] := rootFree_split 8659208 (by decide) z61 z64
lemma z66 : E 31389629 1022 9 [1082401] := rootFree_split 4329604 (by decide) z60 z65
lemma z67 : E 31389629 1022 9 [] := rootFree_split 1082401 (by decide) z59 z66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y10 : X 27034400 989 6 := moveCond 18056 18056 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z68 : E 31389629 989 9 [31] := zz (cc y10 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z69 : E 31389629 893 9 [1082401,31] := zz (cc y11 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y12 : X 845600 765 6 := moveCond 18073 18704 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z70 : E 31389629 765 9 [4329604,1082401,31] := zz (cc y12 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y13 : X 22042272 509 6 := moveCond 18145 18633 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z71 : E 31389629 509 9 [8659208,4329604,1082401,31] := zz (cc y13 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z72 : E 31389629 1021 9 [17318416,8659208,4329604,1082401,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
lemma z73 : E 31389629 1021 9 [8659208,4329604,1082401,31] := rootFree_split 17318416 (by decide) z71 z72
lemma z74 : E 31389629 1021 9 [4329604,1082401,31] := rootFree_split 8659208 (by decide) z70 z73
lemma z75 : E 31389629 1021 9 [1082401,31] := rootFree_split 4329604 (by decide) z69 z74
lemma z76 : E 31389629 1021 9 [31] := rootFree_split 1082401 (by decide) z68 z75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y14 : X 27059200 987 6 := moveCond 18064 18057 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z77 : E 31389629 987 9 [992,31] := zz (cc y14 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y15 : X 30306304 891 6 := moveCond 18064 18064 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z78 : E 31389629 891 9 [1082401,992,31] := zz (cc y15 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y16 : X 845600 763 6 := moveCond 18073 18704 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z79 : E 31389629 763 9 [4329604,1082401,992,31] := zz (cc y16 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y17 : X 22042272 507 6 := moveCond 18145 18633 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z80 : E 31389629 507 9 [8659208,4329604,1082401,992,31] := zz (cc y17 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z81 : E 31389629 1019 9 [17318416,8659208,4329604,1082401,992,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
lemma z82 : E 31389629 1019 9 [8659208,4329604,1082401,992,31] := rootFree_split 17318416 (by decide) z80 z81
lemma z83 : E 31389629 1019 9 [4329604,1082401,992,31] := rootFree_split 8659208 (by decide) z79 z82
lemma z84 : E 31389629 1019 9 [1082401,992,31] := rootFree_split 4329604 (by decide) z78 z83
lemma z85 : E 31389629 1019 9 [992,31] := rootFree_split 1082401 (by decide) z77 z84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y18 : X 845600 983 6 := moveCond 18712 18569 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z86 : E 31389629 983 9 [31744,992,31] := zz (cc y18 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z87 : E 31389629 887 9 [1082401,31744,992,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y20 : X 27034400 759 6 := moveCond 18585 18596 true y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z88 : E 31389629 759 9 [4329604,1082401,31744,992,31] := zz (cc y20 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z89 : E 31389629 503 9 [8659208,4329604,1082401,31744,992,31] := zz (ss y3 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z90 : E 31389629 1015 9 [17318416,8659208,4329604,1082401,31744,992,31] := zz ee (by decide +kernel)
lemma z91 : E 31389629 1015 9 [8659208,4329604,1082401,31744,992,31] := rootFree_split 17318416 (by decide) z89 z90
lemma z92 : E 31389629 1015 9 [4329604,1082401,31744,992,31] := rootFree_split 8659208 (by decide) z88 z91
lemma z93 : E 31389629 1015 9 [1082401,31744,992,31] := rootFree_split 4329604 (by decide) z87 z92
lemma z94 : E 31389629 1015 9 [31744,992,31] := rootFree_split 1082401 (by decide) z86 z93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y21 : X 26240800 975 6 := moveCond 18144 18568 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z95 : E 31389629 975 9 [1015808,31744,992,31] := zz (cc y21 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y22 : X 22042272 879 6 := moveCond 18144 18632 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z96 : E 31389629 879 9 [1082401,1015808,31744,992,31] := zz (cc y22 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y23 : X 26240800 751 6 := moveCond 18144 18568 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z97 : E 31389629 751 9 [4329604,1082401,1015808,31744,992,31] := zz (cc y23 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z98 : E 31389629 495 9 [8659208,4329604,1082401,1015808,31744,992,31] := zz (ss y3 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z99 : E 31389629 1007 9 [17318416,8659208,4329604,1082401,1015808,31744,992,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
lemma z100 : E 31389629 1007 9 [8659208,4329604,1082401,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z98 z99
lemma z101 : E 31389629 1007 9 [4329604,1082401,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z97 z100
lemma z102 : E 31389629 1007 9 [1082401,1015808,31744,992,31] := rootFree_split 4329604 (by decide) z96 z101
lemma z103 : E 31389629 1007 9 [1015808,31744,992,31] := rootFree_split 1082401 (by decide) z95 z102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z104 : E 31389629 991 9 [32505856,1015808,31744,992,31] := zz (cc y5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z105 : E 31389629 895 9 [1082401,32505856,1015808,31744,992,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z106 : E 31389629 767 9 [4329604,1082401,32505856,1015808,31744,992,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z107 : E 31389629 511 9 [8659208,4329604,1082401,32505856,1015808,31744,992,31] := zz (cc y3 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z108 : E 31389629 1023 9 [17318416,8659208,4329604,1082401,32505856,1015808,31744,992,31] := zz (uu ub_31389600_8 ee) (by decide +kernel)
lemma z109 : E 31389629 1023 9 [8659208,4329604,1082401,32505856,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z107 z108
lemma z110 : E 31389629 1023 9 [4329604,1082401,32505856,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z106 z109
lemma z111 : E 31389629 1023 9 [1082401,32505856,1015808,31744,992,31] := rootFree_split 4329604 (by decide) z105 z110
lemma z112 : E 31389629 1023 9 [32505856,1015808,31744,992,31] := rootFree_split 1082401 (by decide) z104 z111
lemma z113 : E 31389629 1023 9 [1015808,31744,992,31] := rootFree_split 32505856 (by decide) z103 z112
lemma z114 : E 31389629 1023 9 [31744,992,31] := rootFree_split 1015808 (by decide) z94 z113
lemma z115 : E 31389629 1023 9 [992,31] := rootFree_split 31744 (by decide) z85 z114
lemma z116 : E 31389629 1023 9 [31] := rootFree_split 992 (by decide) z76 z115
lemma z117 : E 31389629 1023 9 [] := rootFree_split 31 (by decide) z67 z116
lemma ub_31389629_9 : SubRefute 31389629 9 := subRefute_of_all (subRefuteFrom_of_rootFree z117)
lemma ub_32472030_9 : SubRefute 32472030 9 :=
  moveMask 18064 18057 false ub_31389629_9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_913275_7 : SubRefute 913275 7 :=
  proveMask 632128 9223372036854775807 0 0 [] ball_nil (by decide +kernel)
lemma ub_1014750_7 : SubRefute 1014750 7 :=
  moveMask 18064 18057 false ub_980925_7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1048544_7 : SubRefute 1048544 7 :=
  proveMask 767424 1125899906842623 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y103 : X 507375 894 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y105 : X 24311 894 6 := xx (uu ub_7399_4 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y109 : X 777975 894 7 := xx (cc y105 ee) (by decide +kernel)
lemma ub_879450_6 : SubRefute 879450 6 :=
  moveMask 18656 18569 false ub_27059225_6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y108 : X 32767 894 6 := xx (cc y105 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y110 : X 1048575 894 9 := xx (uu ub_913275_7 (uu ub_980925_7 (uu ub_1014750_7 (uu ub_1048544_7 (cc y103 (cc y109 (uu ub_372075_6 (uu ub_845625_6 (uu ub_879450_6 (uu ub_913248_6 (uu ub_980896_6 (uu ub_1014720_6 (cc y105 (cc y108 (uu ub_372064_5 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y104 : X 23091926 894 6 := moveCond 18064 18057 false y8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y106 : X 24141559 894 8 := xx (ss y47 (by decide) (cc y105 (cc y8 (cc y104 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y107 : X 24895223 894 9 := xx (cc y106 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y1 : X 372075 958 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y0 : X 372075 990 7 := moveCond 18064 18057 false y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : E 29224827 990 9 [] := zz (cc y0 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1 : E 29224827 958 9 [1082401] := zz (cc y1 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y2 : X 372075 766 7 := moveCond 18120 18072 false y1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2 : E 29224827 766 9 [2164802,1082401] := zz (cc y2 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3 : E 29224827 510 9 [8659208,2164802,1082401] := zz (ss y4 (by decide) ee) (by decide +kernel)
lemma ub_28115802_6 : SubRefute 28115802 6 :=
  moveMask 18064 18057 false ub_27059225_6 (by decide +kernel)
lemma ub_28142426_7 : SubRefute 28142426 7 :=
  moveMask 18064 18057 false ub_27060025_7 (by decide +kernel)
lemma ub_11627_4 : SubRefute 11627 4 :=
  moveMask 18056 18120 false ub_7399_4 (by decide +kernel)
lemma ub_360811_4 : SubRefute 360811 4 :=
  moveMask 18120 18136 false ub_7399_4 (by decide +kernel)
lemma ub_371723_4 : SubRefute 371723 4 :=
  moveMask 18128 18137 false ub_7399_4 (by decide +kernel)
lemma ub_852826_4 : SubRefute 852826 4 :=
  moveMask 18136 18211 false ub_7399_4 (by decide +kernel)
lemma ub_879424_5 : SubRefute 879424 5 :=
  moveMask 18064 18057 false ub_845600_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11906411_6 : SubRefute 11906411 6 :=
  proveMask 107840 18014398509481983 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : E 29224827 1022 9 [17318416,8659208,2164802,1082401] := zz (uu ub_372075_6 (uu ub_845625_6 (uu ub_879450_6 (uu ub_913275_7 (uu ub_27059225_6 (uu ub_27060000_7 (uu ub_27060025_7 (uu ub_28115802_6 (uu ub_28142400_7 (uu ub_28142426_7 (uu ub_29224800_8 (uu ub_11627_4 (uu ub_360811_4 (uu ub_371723_4 (uu ub_372064_5 (uu ub_844825_4 (uu ub_845600_5 (uu ub_852826_4 (uu ub_879424_5 (uu ub_913248_6 (uu ub_11906400_6 (uu ub_11906411_6 (uu ub_26240800_5 (uu ub_26240825_5 (uu ub_27034400_5 ee))))))))))))))))))))))))) (@fdone 29224827 9 1022 [17318416,8659208,2164802,1082401] qz4 (by decide +kernel) (shTransfer (p := vz4 9) shz4 fa1))
lemma z5 : E 29224827 1022 9 [8659208,2164802,1082401] := rootFree_split 17318416 (by decide) z3 z4
lemma z6 : E 29224827 1022 9 [2164802,1082401] := rootFree_split 8659208 (by decide) z2 z5
lemma z7 : E 29224827 1022 9 [1082401] := rootFree_split 2164802 (by decide) z1 z6
lemma z8 : E 29224827 1022 9 [] := rootFree_split 1082401 (by decide) z0 z7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9 : E 29224827 989 9 [31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10 : E 29224827 957 9 [1082401,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z11 : E 29224827 765 9 [2164802,1082401,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12 : E 29224827 509 9 [8659208,2164802,1082401,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z13 : E 29224827 1021 9 [17318416,8659208,2164802,1082401,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z14 : E 29224827 1021 9 [8659208,2164802,1082401,31] := rootFree_split 17318416 (by decide) z12 z13
lemma z15 : E 29224827 1021 9 [2164802,1082401,31] := rootFree_split 8659208 (by decide) z11 z14
lemma z16 : E 29224827 1021 9 [1082401,31] := rootFree_split 2164802 (by decide) z10 z15
lemma z17 : E 29224827 1021 9 [31] := rootFree_split 1082401 (by decide) z9 z16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z18 : E 29224827 987 9 [992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19 : E 29224827 955 9 [1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : E 29224827 763 9 [2164802,1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z21 : E 29224827 507 9 [8659208,2164802,1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22 : E 29224827 1019 9 [17318416,8659208,2164802,1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z23 : E 29224827 1019 9 [8659208,2164802,1082401,992,31] := rootFree_split 17318416 (by decide) z21 z22
lemma z24 : E 29224827 1019 9 [2164802,1082401,992,31] := rootFree_split 8659208 (by decide) z20 z23
lemma z25 : E 29224827 1019 9 [1082401,992,31] := rootFree_split 2164802 (by decide) z19 z24
lemma z26 : E 29224827 1019 9 [992,31] := rootFree_split 1082401 (by decide) z18 z25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z27 : E 29224827 983 9 [31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28 : E 29224827 951 9 [1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z29 : E 29224827 759 9 [2164802,1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30 : E 29224827 503 9 [8659208,2164802,1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z31 : E 29224827 1015 9 [17318416,8659208,2164802,1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z32 : E 29224827 1015 9 [8659208,2164802,1082401,31744,992,31] := rootFree_split 17318416 (by decide) z30 z31
lemma z33 : E 29224827 1015 9 [2164802,1082401,31744,992,31] := rootFree_split 8659208 (by decide) z29 z32
lemma z34 : E 29224827 1015 9 [1082401,31744,992,31] := rootFree_split 2164802 (by decide) z28 z33
lemma z35 : E 29224827 1015 9 [31744,992,31] := rootFree_split 1082401 (by decide) z27 z34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36 : E 29224827 975 9 [1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z37 : E 29224827 943 9 [1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z38 : E 29224827 751 9 [2164802,1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z39 : E 29224827 495 9 [8659208,2164802,1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40 : E 29224827 1007 9 [17318416,8659208,2164802,1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z41 : E 29224827 1007 9 [8659208,2164802,1082401,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z39 z40
lemma z42 : E 29224827 1007 9 [2164802,1082401,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z38 z41
lemma z43 : E 29224827 1007 9 [1082401,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z37 z42
lemma z44 : E 29224827 1007 9 [1015808,31744,992,31] := rootFree_split 1082401 (by decide) z36 z43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z45 : E 29224827 991 9 [32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z46 : E 29224827 959 9 [1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z47 : E 29224827 767 9 [2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48 : E 29224827 511 9 [8659208,2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z49 : E 29224827 1023 9 [17318416,8659208,2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z50 : E 29224827 1023 9 [8659208,2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z48 z49
lemma z51 : E 29224827 1023 9 [2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z47 z50
lemma z52 : E 29224827 1023 9 [1082401,32505856,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z46 z51
lemma z53 : E 29224827 1023 9 [32505856,1015808,31744,992,31] := rootFree_split 1082401 (by decide) z45 z52
lemma z54 : E 29224827 1023 9 [1015808,31744,992,31] := rootFree_split 32505856 (by decide) z44 z53
lemma z55 : E 29224827 1023 9 [31744,992,31] := rootFree_split 1015808 (by decide) z35 z54
lemma z56 : E 29224827 1023 9 [992,31] := rootFree_split 31744 (by decide) z26 z55
lemma z57 : E 29224827 1023 9 [31] := rootFree_split 992 (by decide) z17 z56
lemma z58 : E 29224827 1023 9 [] := rootFree_split 31 (by decide) z8 z57
lemma ub_29224827_9 : SubRefute 29224827 9 := subRefute_of_all (subRefuteFrom_of_rootFree z58)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33554400_9 : SubRefute 33554400 9 :=
  proveMask 17544640 (2^99 - 1) 2080 2080 [(32472000,9),(31389600,9)] (bc ub_32472000_8 (bc ub_31389600_8 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z318 : E 33554431 894 11 [17318416,8659208,2164802,1082401] := zz (uu ub_31389629_9 (uu ub_32472030_9 (cc y110 (cc y106 (cc y107 (uu ub_980925_7 (uu ub_1014750_7 (uu ub_29224827_9 (uu ub_30278556_6 (uu ub_30306332_6 (uu ub_30307228_7 (uu ub_31389600_8 (uu ub_32472000_8 (uu ub_33554400_9 (cc y103 ee))))))))))))))) (@fdone 33554431 11 894 [17318416,8659208,2164802,1082401] qz318 (by decide +kernel) (shTransfer (p := vz318 11) shz318 fa156))
lemma z319 : E 33554431 894 11 [8659208,2164802,1082401] := rootFree_split 17318416 (by decide) z317 z318
lemma z320 : E 33554431 894 11 [2164802,1082401] := rootFree_split 8659208 (by decide) z316 z319
lemma z321 : E 33554431 894 11 [1082401] := rootFree_split 2164802 (by decide) z315 z320
lemma z322 : E 33554431 894 11 [] := rootFree_split 1082401 (by decide) z314 z321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z323 : E 33554431 861 11 [31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z324 : E 33554431 829 11 [1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z325 : E 33554431 637 11 [2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z326 : E 33554431 381 11 [8659208,2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z327 : E 33554431 893 11 [17318416,8659208,2164802,1082401,31] := zz (cc y7000 ee) (by decide +kernel)
lemma z328 : E 33554431 893 11 [8659208,2164802,1082401,31] := rootFree_split 17318416 (by decide) z326 z327
lemma z329 : E 33554431 893 11 [2164802,1082401,31] := rootFree_split 8659208 (by decide) z325 z328
lemma z330 : E 33554431 893 11 [1082401,31] := rootFree_split 2164802 (by decide) z324 z329
lemma z331 : E 33554431 893 11 [31] := rootFree_split 1082401 (by decide) z323 z330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z332 : E 33554431 859 11 [992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z333 : E 33554431 827 11 [1082401,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z334 : E 33554431 635 11 [2164802,1082401,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z335 : E 33554431 379 11 [8659208,2164802,1082401,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y66 : X 32471040 891 8 := moveCond 18064 18057 false y44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z336 : E 33554431 891 11 [17318416,8659208,2164802,1082401,992,31] := zz (cc y66 ee) (by decide +kernel)
lemma z337 : E 33554431 891 11 [8659208,2164802,1082401,992,31] := rootFree_split 17318416 (by decide) z335 z336
lemma z338 : E 33554431 891 11 [2164802,1082401,992,31] := rootFree_split 8659208 (by decide) z334 z337
lemma z339 : E 33554431 891 11 [1082401,992,31] := rootFree_split 2164802 (by decide) z333 z338
lemma z340 : E 33554431 891 11 [992,31] := rootFree_split 1082401 (by decide) z332 z339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z341 : E 33554431 855 11 [31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z342 : E 33554431 823 11 [1082401,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z343 : E 33554431 631 11 [2164802,1082401,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z344 : E 33554431 375 11 [8659208,2164802,1082401,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y78 : X 980896 887 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y76 : X 21648000 887 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y75 : X 22708896 887 5 := moveCond 18056 18056 false y30 (by decide +kernel)
lemma ub_22729728_4 : SubRefute 22729728 4 :=
  moveMask 18569 18120 true ub_947072_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y77 : X 22730400 887 7 := xx (uu ub_22042272_5 (cc y76 (cc y75 (uu ub_22729728_4 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y68 : X 30306304 887 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y69 : X 30278528 887 6 := moveCond 18064 18056 false y68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y74 : X 30307200 887 7 := xx (cc y69 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y73 : X 31359904 887 7 := xx (cc y69 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y72 : X 845600 1015 6 := moveCond 18712 18569 false y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y71 : X 14071200 887 6 := moveCond 18072 18059 false y32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y67 : X 31388672 1015 6 := xx (uu ub_27059200_5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y79 : X 31389600 887 9 := xx (uu ub_27060000_7 (cc y78 (cc y77 (cc y74 (cc y73 (ss y72 (by decide) (cc y71 (cc y69 (cc y68 (ss y67 (by decide) (uu ub_22042272_5 (uu ub_26240800_5 (uu ub_27034400_5 (uu ub_27059200_5 (uu ub_30439328_5 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z345 : E 33554431 887 11 [17318416,8659208,2164802,1082401,31744,992,31] := zz (cc y79 ee) (by decide +kernel)
lemma z346 : E 33554431 887 11 [8659208,2164802,1082401,31744,992,31] := rootFree_split 17318416 (by decide) z344 z345
lemma z347 : E 33554431 887 11 [2164802,1082401,31744,992,31] := rootFree_split 8659208 (by decide) z343 z346
lemma z348 : E 33554431 887 11 [1082401,31744,992,31] := rootFree_split 2164802 (by decide) z342 z347
lemma z349 : E 33554431 887 11 [31744,992,31] := rootFree_split 1082401 (by decide) z341 z348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z350 : E 33554431 847 11 [1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z351 : E 33554431 815 11 [1082401,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z352 : E 33554431 623 11 [2164802,1082401,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z353 : E 33554431 367 11 [8659208,2164802,1082401,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y80 : X 23091904 879 6 := moveCond 18656 18633 false y28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y81 : X 24141536 879 8 := xx (cc y22 (cc y80 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z354 : E 33554431 879 11 [17318416,8659208,2164802,1082401,1015808,31744,992,31] := zz (cc y81 ee) (by decide +kernel)
lemma z355 : E 33554431 879 11 [8659208,2164802,1082401,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z353 z354
lemma z356 : E 33554431 879 11 [2164802,1082401,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z352 z355
lemma z357 : E 33554431 879 11 [1082401,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z351 z356
lemma z358 : E 33554431 879 11 [1015808,31744,992,31] := rootFree_split 1082401 (by decide) z350 z357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z359 : E 33554431 863 11 [32505856,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z360 : E 33554431 831 11 [1082401,32505856,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z361 : E 33554431 639 11 [2164802,1082401,32505856,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z362 : E 33554431 383 11 [8659208,2164802,1082401,32505856,1015808,31744,992,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z157 : E 33554400 861 10 [] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z158 : E 33554400 829 10 [1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z159 : E 33554400 637 10 [2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z160 : E 33554400 381 10 [8659208,2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z161 : E 33554400 893 10 [17318416,8659208,2164802,1082401] := zz (cc y44 ee) (by decide +kernel)
lemma z162 : E 33554400 893 10 [8659208,2164802,1082401] := rootFree_split 17318416 (by decide) z160 z161
lemma z163 : E 33554400 893 10 [2164802,1082401] := rootFree_split 8659208 (by decide) z159 z162
lemma z164 : E 33554400 893 10 [1082401] := rootFree_split 2164802 (by decide) z158 z163
lemma z165 : E 33554400 893 10 [] := rootFree_split 1082401 (by decide) z157 z164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z166 : E 33554400 859 10 [992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z167 : E 33554400 827 10 [1082401,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z168 : E 33554400 635 10 [2164802,1082401,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z169 : E 33554400 379 10 [8659208,2164802,1082401,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z170 : E 33554400 891 10 [17318416,8659208,2164802,1082401,992] := zz (cc y66 ee) (by decide +kernel)
lemma z171 : E 33554400 891 10 [8659208,2164802,1082401,992] := rootFree_split 17318416 (by decide) z169 z170
lemma z172 : E 33554400 891 10 [2164802,1082401,992] := rootFree_split 8659208 (by decide) z168 z171
lemma z173 : E 33554400 891 10 [1082401,992] := rootFree_split 2164802 (by decide) z167 z172
lemma z174 : E 33554400 891 10 [992] := rootFree_split 1082401 (by decide) z166 z173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z175 : E 33554400 855 10 [31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z176 : E 33554400 823 10 [1082401,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z177 : E 33554400 631 10 [2164802,1082401,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z178 : E 33554400 375 10 [8659208,2164802,1082401,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z179 : E 33554400 887 10 [17318416,8659208,2164802,1082401,31744,992] := zz (cc y79 ee) (by decide +kernel)
lemma z180 : E 33554400 887 10 [8659208,2164802,1082401,31744,992] := rootFree_split 17318416 (by decide) z178 z179
lemma z181 : E 33554400 887 10 [2164802,1082401,31744,992] := rootFree_split 8659208 (by decide) z177 z180
lemma z182 : E 33554400 887 10 [1082401,31744,992] := rootFree_split 2164802 (by decide) z176 z181
lemma z183 : E 33554400 887 10 [31744,992] := rootFree_split 1082401 (by decide) z175 z182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z184 : E 33554400 847 10 [1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z185 : E 33554400 815 10 [1082401,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z186 : E 33554400 623 10 [2164802,1082401,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z187 : E 33554400 367 10 [8659208,2164802,1082401,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z188 : E 33554400 879 10 [17318416,8659208,2164802,1082401,1015808,31744,992] := zz (cc y81 ee) (by decide +kernel)
lemma z189 : E 33554400 879 10 [8659208,2164802,1082401,1015808,31744,992] := rootFree_split 17318416 (by decide) z187 z188
lemma z190 : E 33554400 879 10 [2164802,1082401,1015808,31744,992] := rootFree_split 8659208 (by decide) z186 z189
lemma z191 : E 33554400 879 10 [1082401,1015808,31744,992] := rootFree_split 2164802 (by decide) z185 z190
lemma z192 : E 33554400 879 10 [1015808,31744,992] := rootFree_split 1082401 (by decide) z184 z191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z193 : E 33554400 863 10 [32505856,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z194 : E 33554400 831 10 [1082401,32505856,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z195 : E 33554400 639 10 [2164802,1082401,32505856,1015808,31744,992] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z196 : E 33554400 383 10 [8659208,2164802,1082401,32505856,1015808,31744,992] := zz ee (by decide +kernel)
lemma ub_30278528_5 : SubRefute 30278528 5 :=
  moveMask 18656 18578 false ub_845600_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y82 : X 23812096 895 5 := moveCond 18064 18057 false y30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_507360_5 : SubRefute 507360 5 :=
  proveMask 243136 134217727 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z197 : E 33554400 895 10 [17318416,8659208,2164802,1082401,32505856,1015808,31744,992] := zz (uu ub_31389600_8 (uu ub_32472000_8 (cc y47 (cc y48 (uu ub_980896_6 (uu ub_1014720_6 (uu ub_1048544_7 (uu ub_22042272_5 (uu ub_22730400_6 (uu ub_23091904_5 (uu ub_23812800_6 (uu ub_27060000_7 (uu ub_28142400_7 (uu ub_29224800_8 (uu ub_30278528_5 (uu ub_30306304_5 (uu ub_30307200_6 (uu ub_31359904_6 (uu ub_32471040_6 (uu ub_32538592_7 (cc y30 (cc y82 (uu ub_372064_5 (uu ub_507360_5 (uu ub_845600_5 ee))))))))))))))))))))))))) (@fdone 33554400 10 895 [17318416,8659208,2164802,1082401,32505856,1015808,31744,992] qz197 (by decide +kernel) (shTransfer (p := vz197 10) shz197 fa141))
lemma z198 : E 33554400 895 10 [8659208,2164802,1082401,32505856,1015808,31744,992] := rootFree_split 17318416 (by decide) z196 z197
lemma z199 : E 33554400 895 10 [2164802,1082401,32505856,1015808,31744,992] := rootFree_split 8659208 (by decide) z195 z198
lemma z200 : E 33554400 895 10 [1082401,32505856,1015808,31744,992] := rootFree_split 2164802 (by decide) z194 z199
lemma z201 : E 33554400 895 10 [32505856,1015808,31744,992] := rootFree_split 1082401 (by decide) z193 z200
lemma z202 : E 33554400 895 10 [1015808,31744,992] := rootFree_split 32505856 (by decide) z192 z201
lemma z203 : E 33554400 895 10 [31744,992] := rootFree_split 1015808 (by decide) z183 z202
lemma z204 : E 33554400 895 10 [992] := rootFree_split 31744 (by decide) z174 z203
lemma z205 : E 33554400 895 10 [] := rootFree_split 992 (by decide) z165 z204
lemma y7001 : X 33554400 895 10 := subRefuteFrom_of_rootFree z205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z363 : E 33554431 895 11 [17318416,8659208,2164802,1082401,32505856,1015808,31744,992,31] := zz (cc y7001 ee) (by decide +kernel)
lemma z364 : E 33554431 895 11 [8659208,2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z362 z363
lemma z365 : E 33554431 895 11 [2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z361 z364
lemma z366 : E 33554431 895 11 [1082401,32505856,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z360 z365
lemma z367 : E 33554431 895 11 [32505856,1015808,31744,992,31] := rootFree_split 1082401 (by decide) z359 z366
lemma z368 : E 33554431 895 11 [1015808,31744,992,31] := rootFree_split 32505856 (by decide) z358 z367
lemma z369 : E 33554431 895 11 [31744,992,31] := rootFree_split 1015808 (by decide) z349 z368
lemma z370 : E 33554431 895 11 [992,31] := rootFree_split 31744 (by decide) z340 z369
lemma z371 : E 33554431 895 11 [31] := rootFree_split 992 (by decide) z331 z370
lemma z372 : E 33554431 895 11 [] := rootFree_split 31 (by decide) z322 z371
lemma coreX895 : X 33554431 895 11 := subRefuteFrom_of_rootFree z372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255 : E 33554431 988 11 [] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z256 : E 33554431 956 11 [1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z257 : E 33554431 892 11 [2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z258 : E 33554431 764 11 [4329604,2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z259 : E 33554431 508 11 [8659208,4329604,2164802,1082401] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z260 : E 33554431 1020 11 [17318416,8659208,4329604,2164802,1082401] := zz ee (by decide +kernel)
lemma z261 : E 33554431 1020 11 [8659208,4329604,2164802,1082401] := rootFree_split 17318416 (by decide) z259 z260
lemma z262 : E 33554431 1020 11 [4329604,2164802,1082401] := rootFree_split 8659208 (by decide) z258 z261
lemma z263 : E 33554431 1020 11 [2164802,1082401] := rootFree_split 4329604 (by decide) z257 z262
lemma z264 : E 33554431 1020 11 [1082401] := rootFree_split 2164802 (by decide) z256 z263
lemma z265 : E 33554431 1020 11 [] := rootFree_split 1082401 (by decide) z255 z264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z266 : E 33554431 985 11 [31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z267 : E 33554431 953 11 [1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z268 : E 33554431 889 11 [2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z269 : E 33554431 761 11 [4329604,2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z270 : E 33554431 505 11 [8659208,4329604,2164802,1082401,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z271 : E 33554431 1017 11 [17318416,8659208,4329604,2164802,1082401,31] := zz ee (by decide +kernel)
lemma z272 : E 33554431 1017 11 [8659208,4329604,2164802,1082401,31] := rootFree_split 17318416 (by decide) z270 z271
lemma z273 : E 33554431 1017 11 [4329604,2164802,1082401,31] := rootFree_split 8659208 (by decide) z269 z272
lemma z274 : E 33554431 1017 11 [2164802,1082401,31] := rootFree_split 4329604 (by decide) z268 z273
lemma z275 : E 33554431 1017 11 [1082401,31] := rootFree_split 2164802 (by decide) z267 z274
lemma z276 : E 33554431 1017 11 [31] := rootFree_split 1082401 (by decide) z266 z275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z277 : E 33554431 981 11 [31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z278 : E 33554431 949 11 [1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z279 : E 33554431 885 11 [2164802,1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z280 : E 33554431 757 11 [4329604,2164802,1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z281 : E 33554431 501 11 [8659208,4329604,2164802,1082401,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z282 : E 33554431 1013 11 [17318416,8659208,4329604,2164802,1082401,31744,31] := zz ee (by decide +kernel)
lemma z283 : E 33554431 1013 11 [8659208,4329604,2164802,1082401,31744,31] := rootFree_split 17318416 (by decide) z281 z282
lemma z284 : E 33554431 1013 11 [4329604,2164802,1082401,31744,31] := rootFree_split 8659208 (by decide) z280 z283
lemma z285 : E 33554431 1013 11 [2164802,1082401,31744,31] := rootFree_split 4329604 (by decide) z279 z284
lemma z286 : E 33554431 1013 11 [1082401,31744,31] := rootFree_split 2164802 (by decide) z278 z285
lemma z287 : E 33554431 1013 11 [31744,31] := rootFree_split 1082401 (by decide) z277 z286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z288 : E 33554431 973 11 [1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z289 : E 33554431 941 11 [1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z290 : E 33554431 877 11 [2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z291 : E 33554431 749 11 [4329604,2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z292 : E 33554431 493 11 [8659208,4329604,2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z293 : E 33554431 1005 11 [17318416,8659208,4329604,2164802,1082401,1015808,31744,31] := zz ee (by decide +kernel)
lemma z294 : E 33554431 1005 11 [8659208,4329604,2164802,1082401,1015808,31744,31] := rootFree_split 17318416 (by decide) z292 z293
lemma z295 : E 33554431 1005 11 [4329604,2164802,1082401,1015808,31744,31] := rootFree_split 8659208 (by decide) z291 z294
lemma z296 : E 33554431 1005 11 [2164802,1082401,1015808,31744,31] := rootFree_split 4329604 (by decide) z290 z295
lemma z297 : E 33554431 1005 11 [1082401,1015808,31744,31] := rootFree_split 2164802 (by decide) z289 z296
lemma z298 : E 33554431 1005 11 [1015808,31744,31] := rootFree_split 1082401 (by decide) z288 z297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y101 : X 20565600 1021 6 := xx ee (by decide +kernel)
lemma ub_28141568_5 : SubRefute 28141568 5 :=
  moveMask 18656 18697 false ub_22042272_5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y96 : X 19483200 1021 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y100 : X 3247200 1021 5 := moveCond 18184 18634 false y96 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y99 : X 9741600 1021 5 := moveCond 18696 18585 false y96 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y98 : X 11545952 1021 5 := moveCond 18120 18072 false y97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y95 : X 19943008 1021 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_885600_4 : SubRefute 885600 4 :=
  proveMask 622912 32767 0 0 [] ball_nil (by decide +kernel)
lemma ub_912384_4 : SubRefute 912384 4 :=
  moveMask 18064 18057 false ub_885600_4 (by decide +kernel)
lemma ub_11906048_4 : SubRefute 11906048 4 :=
  moveMask 18644 18137 false ub_7399_4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_25977600_4 : SubRefute 25977600 4 :=
  proveMask 17309952 65535 0 0 [] ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y94 : X 11616 1021 4 := moveCond 18120 18202 false y88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y93 : X 28512 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y84 : X 19464768 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y92 : X 101472 1021 4 := moveCond 18184 18634 false y84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y91 : X 304416 1021 4 := moveCond 18696 18585 false y84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y83 : X 20546144 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y89 : X 642656 1021 4 := moveCond 18184 18060 false y83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y87 : X 3148896 1021 4 := moveCond 18120 18128 false y40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y86 : X 10824000 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y85 : X 18893376 1021 4 := moveCond 18632 18596 false y40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y102 : X 29224800 1021 9 := xx (uu ub_27060000_7 (uu ub_28142400_7 (cc y29 (uu ub_913248_6 (uu ub_11906400_6 (uu ub_28340064_6 (uu ub_29223936_6 (cc y101 (cc y28 (cc y26 (uu ub_372064_5 (uu ub_845600_5 (uu ub_879424_5 (uu ub_26240800_5 (uu ub_27059200_5 (uu ub_27290432_5 (uu ub_28141568_5 (cc y100 (cc y99 (cc y98 (cc y97 (cc y96 (cc y95 (uu ub_885600_4 (uu ub_912384_4 (uu ub_11906048_4 (uu ub_25977600_4 (cc y94 (cc y93 (cc y92 (cc y91 (cc y90 (cc y89 (cc y88 (cc y87 (cc y40 (cc y86 (cc y85 (cc y84 (cc y83 ee)))))))))))))))))))))))))))))))))))))))) (@fdone 29224800 9 1021 [] qy102 (by decide +kernel) (shTransfer (p := vy102 9) shy102 fa155))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z299 : E 33554431 989 11 [32505856,1015808,31744,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z300 : E 33554431 957 11 [1082401,32505856,1015808,31744,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z301 : E 33554431 893 11 [2164802,1082401,32505856,1015808,31744,31] := zz (cc y7000 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z302 : E 33554431 765 11 [4329604,2164802,1082401,32505856,1015808,31744,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z303 : E 33554431 509 11 [8659208,4329604,2164802,1082401,32505856,1015808,31744,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z304 : E 33554431 1021 11 [17318416,8659208,4329604,2164802,1082401,32505856,1015808,31744,31] := zz (cc y102 ee) (by decide +kernel)
lemma z305 : E 33554431 1021 11 [8659208,4329604,2164802,1082401,32505856,1015808,31744,31] := rootFree_split 17318416 (by decide) z303 z304
lemma z306 : E 33554431 1021 11 [4329604,2164802,1082401,32505856,1015808,31744,31] := rootFree_split 8659208 (by decide) z302 z305
lemma z307 : E 33554431 1021 11 [2164802,1082401,32505856,1015808,31744,31] := rootFree_split 4329604 (by decide) z301 z306
lemma z308 : E 33554431 1021 11 [1082401,32505856,1015808,31744,31] := rootFree_split 2164802 (by decide) z300 z307
lemma z309 : E 33554431 1021 11 [32505856,1015808,31744,31] := rootFree_split 1082401 (by decide) z299 z308
lemma z310 : E 33554431 1021 11 [1015808,31744,31] := rootFree_split 32505856 (by decide) z298 z309
lemma z311 : E 33554431 1021 11 [31744,31] := rootFree_split 1015808 (by decide) z287 z310
lemma z312 : E 33554431 1021 11 [31] := rootFree_split 31744 (by decide) z276 z311
lemma z313 : E 33554431 1021 11 [] := rootFree_split 31 (by decide) z265 z312
lemma coreX1021 : X 33554431 1021 11 := subRefuteFrom_of_rootFree z313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z373 : E 33554431 990 10 [] := zz (cc y0 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z374 : E 33554431 958 10 [1082401] := zz (cc y1 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z375 : E 33554431 894 10 [2164802,1082401] := zz (cc y110 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z376 : E 33554431 766 10 [4329604,2164802,1082401] := zz (cc y2 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z377 : E 33554431 510 10 [8659208,4329604,2164802,1082401] := zz (ss y4 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z378 : E 33554431 1022 10 [17318416,8659208,4329604,2164802,1082401] := zz (uu ub_29224827_9 ee) (by decide +kernel)
lemma z379 : E 33554431 1022 10 [8659208,4329604,2164802,1082401] := rootFree_split 17318416 (by decide) z377 z378
lemma z380 : E 33554431 1022 10 [4329604,2164802,1082401] := rootFree_split 8659208 (by decide) z376 z379
lemma z381 : E 33554431 1022 10 [2164802,1082401] := rootFree_split 4329604 (by decide) z375 z380
lemma z382 : E 33554431 1022 10 [1082401] := rootFree_split 2164802 (by decide) z374 z381
lemma z383 : E 33554431 1022 10 [] := rootFree_split 1082401 (by decide) z373 z382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z384 : E 33554431 989 10 [31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z385 : E 33554431 957 10 [1082401,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z386 : E 33554431 893 10 [2164802,1082401,31] := zz (cc y44 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z387 : E 33554431 765 10 [4329604,2164802,1082401,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z388 : E 33554431 509 10 [8659208,4329604,2164802,1082401,31] := zz (ss y102 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z389 : E 33554431 1021 10 [17318416,8659208,4329604,2164802,1082401,31] := zz (cc y102 ee) (by decide +kernel)
lemma z390 : E 33554431 1021 10 [8659208,4329604,2164802,1082401,31] := rootFree_split 17318416 (by decide) z388 z389
lemma z391 : E 33554431 1021 10 [4329604,2164802,1082401,31] := rootFree_split 8659208 (by decide) z387 z390
lemma z392 : E 33554431 1021 10 [2164802,1082401,31] := rootFree_split 4329604 (by decide) z386 z391
lemma z393 : E 33554431 1021 10 [1082401,31] := rootFree_split 2164802 (by decide) z385 z392
lemma z394 : E 33554431 1021 10 [31] := rootFree_split 1082401 (by decide) z384 z393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z395 : E 33554431 987 10 [992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z396 : E 33554431 955 10 [1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z397 : E 33554431 891 10 [2164802,1082401,992,31] := zz (cc y66 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z398 : E 33554431 763 10 [4329604,2164802,1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z399 : E 33554431 507 10 [8659208,4329604,2164802,1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z400 : E 33554431 1019 10 [17318416,8659208,4329604,2164802,1082401,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z401 : E 33554431 1019 10 [8659208,4329604,2164802,1082401,992,31] := rootFree_split 17318416 (by decide) z399 z400
lemma z402 : E 33554431 1019 10 [4329604,2164802,1082401,992,31] := rootFree_split 8659208 (by decide) z398 z401
lemma z403 : E 33554431 1019 10 [2164802,1082401,992,31] := rootFree_split 4329604 (by decide) z397 z402
lemma z404 : E 33554431 1019 10 [1082401,992,31] := rootFree_split 2164802 (by decide) z396 z403
lemma z405 : E 33554431 1019 10 [992,31] := rootFree_split 1082401 (by decide) z395 z404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z406 : E 33554431 983 10 [31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z407 : E 33554431 951 10 [1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z408 : E 33554431 887 10 [2164802,1082401,31744,992,31] := zz (cc y79 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z409 : E 33554431 759 10 [4329604,2164802,1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z410 : E 33554431 503 10 [8659208,4329604,2164802,1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z411 : E 33554431 1015 10 [17318416,8659208,4329604,2164802,1082401,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z412 : E 33554431 1015 10 [8659208,4329604,2164802,1082401,31744,992,31] := rootFree_split 17318416 (by decide) z410 z411
lemma z413 : E 33554431 1015 10 [4329604,2164802,1082401,31744,992,31] := rootFree_split 8659208 (by decide) z409 z412
lemma z414 : E 33554431 1015 10 [2164802,1082401,31744,992,31] := rootFree_split 4329604 (by decide) z408 z413
lemma z415 : E 33554431 1015 10 [1082401,31744,992,31] := rootFree_split 2164802 (by decide) z407 z414
lemma z416 : E 33554431 1015 10 [31744,992,31] := rootFree_split 1082401 (by decide) z406 z415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z417 : E 33554431 975 10 [1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z418 : E 33554431 943 10 [1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z419 : E 33554431 879 10 [2164802,1082401,1015808,31744,992,31] := zz (cc y81 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z420 : E 33554431 751 10 [4329604,2164802,1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z421 : E 33554431 495 10 [8659208,4329604,2164802,1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z422 : E 33554431 1007 10 [17318416,8659208,4329604,2164802,1082401,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z423 : E 33554431 1007 10 [8659208,4329604,2164802,1082401,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z421 z422
lemma z424 : E 33554431 1007 10 [4329604,2164802,1082401,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z420 z423
lemma z425 : E 33554431 1007 10 [2164802,1082401,1015808,31744,992,31] := rootFree_split 4329604 (by decide) z419 z424
lemma z426 : E 33554431 1007 10 [1082401,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z418 z425
lemma z427 : E 33554431 1007 10 [1015808,31744,992,31] := rootFree_split 1082401 (by decide) z417 z426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z428 : E 33554431 991 10 [32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z429 : E 33554431 959 10 [1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z430 : E 33554431 895 10 [2164802,1082401,32505856,1015808,31744,992,31] := zz (cc y7001 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z431 : E 33554431 767 10 [4329604,2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z432 : E 33554431 511 10 [8659208,4329604,2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z433 : E 33554431 1023 10 [17318416,8659208,4329604,2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_29224800_8 ee) (by decide +kernel)
lemma z434 : E 33554431 1023 10 [8659208,4329604,2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 17318416 (by decide) z432 z433
lemma z435 : E 33554431 1023 10 [4329604,2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z431 z434
lemma z436 : E 33554431 1023 10 [2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 4329604 (by decide) z430 z435
lemma z437 : E 33554431 1023 10 [1082401,32505856,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z429 z436
lemma z438 : E 33554431 1023 10 [32505856,1015808,31744,992,31] := rootFree_split 1082401 (by decide) z428 z437
lemma z439 : E 33554431 1023 10 [1015808,31744,992,31] := rootFree_split 32505856 (by decide) z427 z438
lemma z440 : E 33554431 1023 10 [31744,992,31] := rootFree_split 1015808 (by decide) z416 z439
lemma z441 : E 33554431 1023 10 [992,31] := rootFree_split 31744 (by decide) z405 z440
lemma z442 : E 33554431 1023 10 [31] := rootFree_split 992 (by decide) z394 z441
lemma z443 : E 33554431 1023 10 [] := rootFree_split 31 (by decide) z383 z442
lemma coreX1023 : X 33554431 1023 10 := subRefuteFrom_of_rootFree z443


open PEqualNP.CircuitLowerBounds

def cellsN6 : ℕ := 36
def full6 : ℕ := 68719476735
def target6 : ℕ := 18114603904

lemma full6_eq : full6 = 2 ^ cellsN6 - 1 := by decide +kernel

lemma full6_testBit (r : ℕ) : full6.testBit r = decide (r < cellsN6) := by
  rw [full6_eq, Nat.testBit_two_pow_sub_one]

def cells6 : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def row6 (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def samples6 : List (List Bool) := cells6.map row6
def input6 : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

theorem beh_lt6 {W : List (List Bool)} (hN : W.length = cellsN6) (i r : ℕ) (hr : cellsN6 ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma and_full6 {x : ℕ} (hx : ∀ r, cellsN6 ≤ r → x.testBit r = false) : x &&& full6 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, full6_testBit]
  by_cases h : r < cellsN6 <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma or_full6 {x : ℕ} (hx : ∀ r, cellsN6 ≤ r → x.testBit r = false) : x ||| full6 = full6 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, full6_testBit]
  by_cases h : r < cellsN6 <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

theorem beh_new6 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = cellsN6) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < cellsN6 → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (cellsN6 ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_step6 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = cellsN6) (av : Finset ℕ) (hinv : ∀ i, inAvailM full6 av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM full6 av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM full6 a b) ∨
        (∃ a ∈ av, z ∈ uopM full6 a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_lt6 hN
  have hmk : ∀ r, cellsN6 ≤ r → full6.testBit r = false := fun r hr => by rw [full6_testBit]; simp; omega
  have hmk' : ∀ r, r < cellsN6 → full6.testBit r = true := fun r hr => by rw [full6_testBit]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨full6, Or.inl (Or.inr (Or.inl rfl)), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨full6, Or.inl (Or.inr (Or.inl rfl)), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨full6 ^^^ beh W i, ?_, beh_new6 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : full6 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : full6 ^^^ beh W i = full6
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new6 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = full6
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, and_full6 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, and_full6 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new6 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = full6
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, or_full6 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, or_full6 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨full6 ^^^ beh W i, ?_, beh_new6 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : full6 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : full6 ^^^ beh W i = full6
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

theorem to_build6 (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : target6 ≠ 0) (ht1 : target6 ≠ full6) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = cellsN6 →
      (∀ i, inAvailM full6 av (beh W i)) → ∀ o, beh (stepAll gs W) o = target6 →
      build (bopM full6) (uopM full6) target6 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_step6 hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = cellsN6 := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM full6 av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM full6 (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM full6 (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma samples6_len : samples6.length = cellsN6 := by decide +kernel
lemma samples6_width : ∀ w ∈ samples6, w.length = 12 := by decide +kernel

abbrev primary6 : Finset ℕ := input6.toFinset

theorem six_in_initial (i : ℕ) : inAvailM full6 primary6 (beh samples6 i) := by
  by_cases hi : i < 12
  · have allInputs : (List.range 12).all (fun n => input6.contains (beh samples6 n)) = true := by decide +kernel
    exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp allInputs i (List.mem_range.mpr hi)))))
  · exact Or.inl (beh_beyond samples6_width (Nat.le_of_not_lt hi))

theorem six_goal : enc (cells6.map (fun p => (18114603904 : ℕ).testBit (6 * p.1.val + p.2.val))) = target6 := by decide +kernel

theorem six_build_of_rep {C : Circuit} {k : ℕ} (hF : ∀ g ∈ C.gates, okGateN g)
    (hs : C.size ≤ k)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (18114603904 : ℕ).testBit (6 * u.val + v.val)) C) :
    build (bopM 68719476735) (uopM 68719476735) 18114603904 k primary6 := by
  have hfin : beh (stepAll C.gates samples6) C.output = target6 := by
    rw [← six_goal, beh, stepAll_eq, List.map_map]
    congr 1; unfold samples6; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  exact build_mono (to_build6 C.gates hF (by decide) (by decide) 12 samples6 primary6
    samples6_width samples6_len six_in_initial C.output hfin) hs


def sixStock (bank : Finset ℕ) (H : ℕ) : Finset ℕ :=
  (bank.image (fun v => v &&& H)).filter (fun v => v ≠ 0 ∧ v ≠ H)

theorem sliceTrace {M6 target6 H M5 target5 K J : ℕ} {S bank stock5 : Finset ℕ}
    (drop need : Finset ℕ) (xs : List (ℕ × ℕ)) {zs : List ℕ}
    (sbank : S ⊆ bank) (nodrop : ∀ w ∈ drop, w ∉ S) (needed : need ⊆ S)
    (cert : H &&& M6 = H ∧ target6 &&& H ≠ 0 ∧ target6 &&& H ≠ H ∧
      permGateWord xs H = M5 ∧ permGateWord xs (target6 &&& H) = target5 ∧
      ((sixStock (bank \ drop) H).image (permGateWord xs)) ⊆ stock5 ∧
      (∀ w ∈ need, isFlatOn H w = true) ∧ K ≤ J + need.card)
    (lower : ¬ build (bopM M5) (uopM M5) target5 J stock5)
    (hl : zs.length ≤ K) (tr : liveTrace (bopM M6) (uopM M6) target6 zs S) : False := by
  obtain ⟨sub,hn0,hn1,mm,tt,inputs,flat,slack⟩ := cert
  have inv : ∀ w ∈ S, inAvailM H (sixStock (bank \ drop) H) (w &&& H) := by
    intro w hw
    by_cases h0 : w &&& H = 0
    · exact Or.inl h0
    by_cases h1 : w &&& H = H
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨?_,h0,h1⟩))
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨sbank hw,fun hh => nodrop w hh hw⟩)
  obtain ⟨u,hu,hbuilt⟩ := liveTrace_proj_submat sub hn0 hn1 zs S _ tr inv
  have included : need ⊆ S.filter (fun w => isFlatOn H w = true) := by
    intro w hw; exact Finset.mem_filter.mpr ⟨needed hw,flat w hw⟩
  have countBound := Finset.card_le_card included
  have hb := permGateWord_build xs H (target6 &&& H) u _ hbuilt
  rw [mm,tt] at hb
  exact lower (build_mono (build_subset hb inputs) (by omega))


abbrev coreRef (a k : ℕ) : Prop := ¬ build (bopM 33554431) (uopM 33554431) 17544640 k (avMA 33554431 (inpA a))
abbrev bits12 : List (ℕ × ℕ) := [(34,24),(33,23),(35,22),(31,21),(30,20),(28,19),(27,18),(29,17),(25,16),(24,15),(22,14),(21,13),(23,12),(19,11),(18,10),(16,9),(15,8),(17,7),(13,6),(12,5),(5,2)]
abbrev bits15 : List (ℕ × ℕ) := [(34,24),(33,23),(32,22),(31,21),(30,20),(28,19),(27,18),(26,17),(25,16),(24,15),(22,14),(21,13),(20,12),(19,11),(18,10),(16,9),(15,8),(14,7),(13,6),(12,5)]
abbrev bits22 : List (ℕ × ℕ) := [(34,24),(33,23),(35,22),(31,21),(30,20),(28,19),(27,18),(29,17),(25,16),(24,15),(22,14),(21,13),(23,12),(19,11),(18,10),(10,9),(9,8),(11,7),(7,6),(6,5),(5,2)]
abbrev bits25 : List (ℕ × ℕ) := [(34,24),(33,23),(32,22),(31,21),(30,20),(28,19),(27,18),(26,17),(25,16),(24,15),(22,14),(21,13),(20,12),(19,11),(18,10),(10,9),(9,8),(8,7),(7,6),(6,5)]
theorem six_lower (proj1023 : coreRef 1023 10) (proj895 : coreRef 895 11) (proj1021 : coreRef 1021 11) (proj893 : coreRef 893 12) :
    ¬ build (bopM 68719476735) (uopM 68719476735) 18114603904 12 primary6 := by
  intro hb
  obtain ⟨zs, hlen, S, hS, hpor⟩ := exists_min_por hb
  have tr := livePor_to_trace hpor
  by_cases hr1 : 4032 ∈ S
  ·
    by_cases hc1 : 4363141380 ∈ S
    ·
      apply sliceTrace (H := 64356331579) (stock5 := avMA 33554431 (inpA 1023)) (K := 12) (J := 10) ∅ {4032,4363141380} bits12 hS _ _ _ proj1023 hlen tr
      all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
    · by_cases hc2 : 34905131040 ∈ S
      ·
        apply sliceTrace (H := 33814343711) (stock5 := avMA 33554431 (inpA 1023)) (K := 12) (J := 10) ∅ {4032,34905131040} bits15 hS _ _ _ proj1023 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
      ·
        apply sliceTrace (H := 33814343711) (stock5 := avMA 33554431 (inpA 895)) (K := 12) (J := 11) {4363141380,34905131040} {4032} bits15 hS _ _ _ proj895 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
  · by_cases hr2 : 258048 ∈ S
    ·
      by_cases hc1 : 4363141380 ∈ S
      ·
        apply sliceTrace (H := 64356093691) (stock5 := avMA 33554431 (inpA 1023)) (K := 12) (J := 10) ∅ {258048,4363141380} bits22 hS _ _ _ proj1023 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
      · by_cases hc2 : 34905131040 ∈ S
        ·
          apply sliceTrace (H := 33814218719) (stock5 := avMA 33554431 (inpA 1023)) (K := 12) (J := 10) ∅ {258048,34905131040} bits25 hS _ _ _ proj1023 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
        ·
          apply sliceTrace (H := 33814218719) (stock5 := avMA 33554431 (inpA 895)) (K := 12) (J := 11) {4363141380,34905131040} {258048} bits25 hS _ _ _ proj895 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
    ·
      by_cases hc1 : 4363141380 ∈ S
      ·
        apply sliceTrace (H := 64356093691) (stock5 := avMA 33554431 (inpA 1021)) (K := 12) (J := 11) {4032,258048} {4363141380} bits22 hS _ _ _ proj1021 hlen tr
        all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
      · by_cases hc2 : 34905131040 ∈ S
        ·
          apply sliceTrace (H := 33814218719) (stock5 := avMA 33554431 (inpA 1021)) (K := 12) (J := 11) {4032,258048} {34905131040} bits25 hS _ _ _ proj1021 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]
        ·
          apply sliceTrace (H := 33814218719) (stock5 := avMA 33554431 (inpA 893)) (K := 12) (J := 12) {4032,258048,4363141380,34905131040} ∅ bits25 hS _ _ _ proj893 hlen tr
          all_goals first | decide +kernel | simp_all [Finset.insert_subset_iff]


theorem unrestrictedLower {C : PEqualNP.CircuitLowerBounds.Circuit}
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18114603904 (6 * i.val + j.val)) C) :
    13 ≤ C.size := by
  by_contra h
  exact six_lower coreX1023 coreX895 coreX1021 coreX893
    (six_build_of_rep (fun g hg => ⟨(hF g hg).1,(hF g hg).2⟩) (by omega) hrep)


open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.or, [5, 13]⟩,
        ⟨GateOp.or, [15, 9]⟩,
        ⟨GateOp.or, [16, 6]⟩,
        ⟨GateOp.and, [17, 3]⟩,
        ⟨GateOp.or, [7, 16]⟩,
        ⟨GateOp.and, [19, 14]⟩,
        ⟨GateOp.or, [20, 18]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [22, 4]⟩,
        ⟨GateOp.or, [21, 23]⟩ ]
    output := 24 }

theorem upper : ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18114603904 (6 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, by decide, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]

end PEqualNP.Outside.V_meta_125026__k13_aux

open PEqualNP.Outside.V_meta_125026__k13_aux in
theorem PEqualNP.Outside.V_meta_125026__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18114603904 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18114603904 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  exact ⟨upper, fun _ hF _ _ hrep => unrestrictedLower hF hrep⟩
