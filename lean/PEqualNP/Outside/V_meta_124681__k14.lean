import PEqualNP.Defs.NotBracket
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124681__k14_aux.Packed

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

lemma reachAv_union_subset {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α}
    {k : ℕ} {base start reached : Finset α}
    (hbase : base ⊆ start) (hreach : reachAv bop uop k start reached) :
    reachAv bop uop k start (base ∪ reached) := by
  induction k generalizing start with
  | zero => exact Finset.union_subset hbase hreach
  | succ k ih =>
    rcases hreach with h | ⟨a,ha,b,hb,hab,z,hz,h⟩ | ⟨a,ha,z,hz,h⟩
    · exact Or.inl (ih hbase h)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih (hbase.trans (Finset.subset_insert _ _)) h⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih (hbase.trans (Finset.subset_insert _ _)) h⟩)

lemma reachAv_union_initial {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α}
    {k : ℕ} {start reached : Finset α} (h : reachAv bop uop k start reached) :
    reachAv bop uop k start (start ∪ reached) :=
  reachAv_union_subset (Finset.Subset.refl _) h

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

def laneVal (x l : ℕ) : ℕ := (x >>> (5 * l)) &&& 31

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 32 ^ l) % 32 := by
  unfold laneVal
  have h63 : (31 : ℕ) = 2 ^ 5 - 1 := by decide
  have h64 : (32 : ℕ) ^ l = 2 ^ (5 * l) := by
    have : (32 : ℕ) = 2 ^ 5 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 32 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 32) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 32 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 32 ^ L ≤ 32 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (5 * l + r) <;> cases y.testBit (5 * l + r) <;> cases (31 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (5 * l + r) <;> cases y.testBit (5 * l + r) <;> cases (31 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 32 ^ L → y < 32 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 32) →
    x + y < 32 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 32 < 32 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 32 < 32 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 32 + y % 32 < 32 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 32) l + laneVal (y / 32) l < 32 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 32) (y / 32) hx' hy' htail
    have hdiv : (x + y) / 32 = x / 32 + y / 32 := by omega
    have hmod : (x + y) % 32 = x % 32 + y % 32 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 32 ^ (L + 1) = 32 * 32 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 32 ^ L → y < 32 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 32 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 32 < 32 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 32 < 32 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 32 ≤ x % 32 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 32) l ≤ laneVal (x / 32) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 32) (y / 32) hx' hy' htail
    have hge_div : y / 32 ≤ x / 32 := by
      by_contra hlt
      have hgt : x / 32 < y / 32 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 32 ^ k → b < 32 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 32 < 32 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 32 < 32 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 32 ≤ a % 32 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 32) (b / 32) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 32) (y / 32) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 32 = x / 32 - y / 32 := by omega
    have hmod : (x - y) % 32 = x % 32 - y % 32 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 16 + 32 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (16 + K - lb) + 32 * packedBInit K rest

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 32 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 16 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 32 < 32 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 32 &&& b % 32 = b % 32 ∧ (a / 32) &&& (b / 32) = b / 32) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (32 : ℕ) = 2 ^ 5 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 5
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (32 : ℕ) = 2 ^ 5 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 5
        · have h64 : (32 : ℕ) = 2 ^ 5 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (32 : ℕ) = 2 ^ 5 := by decide
          have hr' : r = (r - 5) + 5 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 5)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (16 + 32 * packedGuard L) % 32 = 16 := by omega
    have hd : (16 + 32 * packedGuard L) / 32 = packedGuard L := by omega
    rw [hm, hd, ih (x / 32) hx']
    have hbit32 : ∀ v < 32, (v &&& 16 = 16 ↔ 16 ≤ v) := by decide
    rw [hbit32 (x % 32) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 14) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 10 + K) :
    packedBInit K lanes < 32 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 16 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 16 + K - p.2 < 32 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((16 + K - p.2) + 32 * packedBInit K rest) / 32 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 32 ^ L) : x &&& y < 32 ^ L :=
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

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 32 ^ L) (hy : y < 32 ^ L) : x ||| y < 32 ^ L := by
  have h64 : (32 : ℕ) ^ L = 2 ^ (5 * L) := by
    have : (32 : ℕ) = 2 ^ 5 := by decide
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

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

abbrev GateBonus := ℕ → ℕ → W → Option W → ℕ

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

def bOne (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun balance =>
       st (Nat.sub balance (bonus balance tt a (some b))) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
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
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne bonus cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne bonus cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner bonus cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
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
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (bonus : GateBonus) (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter bonus cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter bonus cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (bonus : GateBonus) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF bonus cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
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

def kidsBOne (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let balance := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  let pz0 := Nat.sub balance (bonus balance tt a (some b))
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

def kidsBInner (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner bonus cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner bonus cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter bonus cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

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

def kidsL (bonus : GateBonus) (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter bonus cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter bonus cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne bonus cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) (bonus (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) (Nat.land a.tt b.tt) a (some b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) (bonus (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) (Nat.lor a.tt b.tt) a (some b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner bonus cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner bonus cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner bonus cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne bonus cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne bonus cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (bonus : GateBonus) (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter bonus cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter bonus cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter bonus cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner bonus cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner bonus cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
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

theorem stepF_eq (bonus : GateBonus) (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF bonus cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL bonus cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (bonus : GateBonus) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL bonus cell m60 guard (k + 2))).all
      (fun s => !noptF bonus cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF bonus cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF bonus cell target m60 guard (k + 2) (noptF bonus cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL bonus cell m60 guard (k + 2) s).any (fun c => noptF bonus cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL bonus cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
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
  x < 32 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

def justifyBonus (initial : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (bonus : GateBonus) : Prop :=
  ∀ balance z a b, bitLane (bonus balance z a b) lanes.length (fun l =>
    let area := (lanes.getD l (0, 0)).1
    laneVal a.c l = 0 ∧
    (∀ w ∈ b.toList, laneVal w.c l = 0) ∧
    ∀ av : Finset ℕ, initial area ⊆ av → inAvailM area av (a.tt &&& area) →
      (∀ w ∈ b.toList, inAvailM area av (w.tt &&& area)) →
      inAvailM area av (z &&& area))

def noBonus : GateBonus := fun _ _ _ _ => 0

lemma noBonus_good (initial : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) :
    justifyBonus initial lanes noBonus := by
  intro balance z a b
  refine ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ?_⟩
  simp [noBonus, laneVal_eq]

lemma bonus_binary {initial : ℕ → Finset ℕ} {lanes : List (ℕ × ℕ)} {bonus : GateBonus}
    (hgood : justifyBonus initial lanes bonus) (balance z : ℕ) (a b : W) :
    bitLane (bonus balance z a (some b)) lanes.length (fun l =>
      let area := (lanes.getD l (0, 0)).1
      laneVal a.c l = 0 ∧ laneVal b.c l = 0 ∧
      ∀ av : Finset ℕ, initial area ⊆ av → inAvailM area av (a.tt &&& area) →
        inAvailM area av (b.tt &&& area) → inAvailM area av (z &&& area)) := by
  simpa using hgood balance z a (some b)

def laneAlias (area z : ℕ) (a : W) (b : Option W) : Bool :=
  let out := Nat.land z area
  Nat.beq out 0 || Nat.beq out area || Nat.beq out (Nat.land a.tt area) ||
    (b.elim false fun w => Nat.beq out (Nat.land w.tt area))

lemma laneAlias_good {area z : ℕ} {a : W} {b : Option W} {av : Finset ℕ}
    (h : laneAlias area z a b = true)
    (ha : inAvailM area av (a.tt &&& area))
    (hb : ∀ w ∈ b.toList, inAvailM area av (w.tt &&& area)) :
    inAvailM area av (z &&& area) := by
  cases b with
  | none =>
    simp only [laneAlias, Option.elim, Bool.or_false, Bool.or_eq_true, Nat.beq_eq, land_eq] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rwa [h]
  | some b =>
    simp only [laneAlias, Option.elim, Bool.or_eq_true, Nat.beq_eq, land_eq] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rwa [h]
    · rw [h]; exact hb b (by simp)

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
  pz < 32 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 30 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 16 + u + k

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

lemma mem_kidsBInner_app {bonus : GateBonus} {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner bonus cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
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

lemma mem_kidsBOuter_app {bonus : GateBonus} {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne bonus cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter bonus cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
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
    (hge32 : ∀ l < lanes.length, 16 ≤ laneVal pz l)
    (extra : ℕ)
    (hbonus : bitLane extra lanes.length (fun l =>
      let area := (lanes.getD l (0, 0)).1
      laneVal a.c l = 0 ∧ laneVal b.c l = 0 ∧
      ∀ av : Finset ℕ, avM_fn area ⊆ av → inAvailM area av (a.tt &&& area) →
        inAvailM area av (b.tt &&& area) → inAvailM area av (nw.tt &&& area)))
    (keepA keepB : Bool) :
    let pz0 := ((pz + (a.c &&& b.c)) - nw.c) - extra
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
    (pz0 < 32 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 30 ∧
      laneVal pz0 l + laneVal nw.c l + laneVal extra l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 32 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 32 ^ lanes.length := by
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
  have hsub1 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) extra hsub1.1 hbonus.1
    (fun l hl => by
      rw [hsub1.2 l hl, hadd.2 l hl]
      have := hge32 l hl
      have := hzc_le1 l hl
      have := (hbonus.2 l hl).1
      omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal (((pz + (a.c &&& b.c)) - nw.c) - extra) l ≤ 30 ∧
      14 ≤ laneVal (((pz + (a.c &&& b.c)) - nw.c) - extra) l ∧
      laneVal (((pz + (a.c &&& b.c)) - nw.c) - extra) l + laneVal nw.c l + laneVal extra l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hsub1.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hg := (hbonus.2 l hl).1
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (((pz + (a.c &&& b.c)) - nw.c) - extra) l + lb_l + sumLaneC (nw :: r) l = 16 + u' + k := by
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
    by_cases hactive : laneVal extra l = 1
    · have ⟨ha0, hb0, hknown⟩ := (hbonus.2 l hl).2 hactive
      let base := avM_fn (lanes.getD l (0, 0)).1
      let augmented := base ∪ av
      have upgrade (w : W) (hw : w ∈ ws) :
          inAvailM (lanes.getD l (0, 0)).1 augmented (w.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hav_ws w hw with hz | hz | hm
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr (Finset.mem_union_right _ hm))
      have hz_in := hknown augmented (Finset.subset_union_left) (upgrade a ha_in) (upgrade b hb_in)
      refine ⟨u, augmented, reachAv_union_initial hr_av, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact upgrade a ha_in
        · rw [hwb]; exact upgrade b hb_in
        · exact upgrade w (hr_in w hrw)
      · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, ha0, hb0]; rfl
        omega
    · have hextra0 : laneVal extra l = 0 := by have := (hbonus.2 l hl).1; omega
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
  · have hsb := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - extra) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - extra) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - extra) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length ((((pz + (a.c &&& b.c)) - nw.c) - extra) - a.c) b.c hsa.1 hbc_bl.1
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
    (hge32 : ∀ l < lanes.length, 16 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 32 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 30 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 16 + u' + k := by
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

lemma step_kidsL {bonus : GateBonus} {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hgood : justifyBonus avM_fn lanes bonus)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL bonus M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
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
    have hge32 : ∀ l < lanes.length, 16 ≤ laneVal pz l :=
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
          ∃ c ∈ kidsBOuter bonus M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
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
        let balance := (pz + (a.c &&& b.c)) - nw.c
        let extra := bonus balance z a (some b)
        let pz0 := balance - extra
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 extra (bonus_binary hgood balance z a b) keepA keepB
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
            have h31 : ∀ j < lanes.length, 14 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j + laneVal extra j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              have hb : laneVal extra j ≤ 1 := (bonus_binary hgood balance z a b).2 j hj |>.1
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
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne bonus M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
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
          have hpz0_if : Nat.sub (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) (bonus (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) a (some b)) = pz0 := by
            rw [hz_if]; cases isOr <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter bonus M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter bonus M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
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

theorem noptF_complete {bonus : GateBonus} {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hgood : justifyBonus avM_fn lanes bonus)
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
      noptF bonus M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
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
        change stepF bonus M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF bonus M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq bonus M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF bonus M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hgood hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 32 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 32 * packFlatB tt rest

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
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 32 * packFlatA tt rest) % 32 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 32 * packFlatA tt rest) / 32 =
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
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 32 * packFlatB tt rest) % 32 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 32 * packFlatB tt rest) / 32 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 31) :
    sumC ws < 32 ^ lanes.length ∧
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
def TARGET_FULL : ℕ := 1477437869

variable (rawBank : List ℕ)

def avM (M : ℕ) : Finset ℕ := (rawBank.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def packWhere (test : ℕ → (ℕ × ℕ) → Bool) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | j, p :: ps => if test j p then 1 else 32 * packWhere test (j + 1) ps

lemma packWhere_sound (test : ℕ → (ℕ × ℕ) → Bool) (j : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packWhere test j lanes) lanes.length (fun l => test (j + l) (lanes.getD l (0, 0)) = true) := by
  induction lanes generalizing j with
  | nil => exact ⟨by simp [packWhere], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    cases ht : test j p
    · simp only [packWhere, ht, Bool.false_eq_true, ↓reduceIte]
      have hr := ih (j + 1)
      refine ⟨?_, fun l hl => ?_⟩
      · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := hr.1; omega
      · cases l with
        | zero =>
          rw [laneVal_zero, Nat.mul_mod_right]
          simp
        | succ l =>
          rw [laneVal_succ]
          have hd : (32 * packWhere test (j + 1) rest) / 32 = packWhere test (j + 1) rest := by omega
          rw [hd]
          have ha : j + 1 + l = j + l.succ := by omega
          simpa only [List.getD_cons_succ, ha] using hr.2 l (Nat.lt_of_succ_lt_succ hl)
    · simp only [packWhere, ht, ↓reduceIte]
      refine ⟨?_, fun l _ => ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]
        have hp : 0 < 32 ^ rest.length := by positivity
        omega
      · cases l with
        | zero => simpa only [Nat.add_zero, List.getD_cons_zero] using
            (show laneVal 1 0 ≤ 1 ∧ (laneVal 1 0 = 1 → test j p = true) from ⟨by decide, fun _ => ht⟩)
        | succ l =>
          rw [laneVal_eq_zero_of_lt (L := 1) (x := 1) (by decide) (by omega)]
          simp

def tightPossible (balance allowed : ℕ) : ℕ :=
  allowed &&& (balance >>> 4) &&&
    (allowed ^^^ (balance ||| (balance >>> 1) ||| (balance >>> 2) ||| (balance >>> 3)))

def eligibilityMask : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 32 * eligibilityMask k

def tightTest (rawTest : ℕ → ℕ → Bool) (eligible z : ℕ) (a : W) (b : Option W)
    (j : ℕ) (scope : ℕ × ℕ) : Bool :=
  Nat.testBit eligible (5 * j) && Nat.beq (laneVal a.c j) 0 &&
    (b.elim true fun w => Nat.beq (laneVal w.c j) 0) &&
    orB (laneAlias scope.1 z a b) (rawTest scope.1 z)

def tightAlias (rawTest : ℕ → ℕ → Bool) (lanes : List (ℕ × ℕ)) (active : ℕ) : GateBonus :=
  fun balance z a b =>
    stT (tightPossible balance (eligibilityMask active)) fun eligible =>
      if Nat.beq eligible 0 then 0 else packWhere (tightTest rawTest eligible z a b) 0 lanes

lemma tightAlias_sound (rawTest : ℕ → ℕ → Bool) (lanes : List (ℕ × ℕ)) (active : ℕ)
    (hraw : ∀ area z, rawTest area z = true →
      inAvailM area (avM rawBank area) (z &&& area)) :
    justifyBonus (avM rawBank) lanes (tightAlias rawTest lanes active) := by
  intro balance z a b
  unfold tightAlias
  rw [stT_eq]
  split
  · exact (noBonus_good (avM rawBank) lanes) balance z a b
  · rename_i hnot
    have h := packWhere_sound (tightTest rawTest (tightPossible balance (eligibilityMask active)) z a b) 0 lanes
    refine ⟨h.1, fun j hj => ⟨(h.2 j hj).1, fun h1 => ?_⟩⟩
    have hp := (h.2 j hj).2 h1
    simp only [Nat.zero_add, tightTest, Bool.and_eq_true, Nat.beq_eq, orB_eq, Bool.or_eq_true] at hp
    obtain ⟨⟨⟨_, ha0⟩, hb0⟩, hcase⟩ := hp
    refine ⟨ha0, ?_, fun av hsub ha hb => ?_⟩
    · cases b <;> simpa using hb0
    · rcases hcase with halias | hrr
      · exact laneAlias_good halias ha hb
      · rcases hraw _ _ hrr with h0 | hM | hmem
        · exact Or.inl h0
        · exact Or.inr (Or.inl hM)
        · exact Or.inr (Or.inr (hsub hmem))

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM rawBank M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def scopePairDrops : ℕ → List (ℕ × ℕ)
  | 869216307 => [(16, 24)]
  | _ => []

def scopePairs (M target : ℕ) : List (ℕ × ℕ) :=
  (mkPairs M target (List.range NM)).filter (fun pair => !(scopePairDrops M).contains pair)

lemma scopePairs_valid (M target : ℕ) : ∀ pq ∈ scopePairs M target,
    M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
    M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq h
  exact valid_mkPairs M target (List.range NM) _ (List.mem_filter.mp h).1

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := scopePairs M target
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) && !pairs.isEmpty &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (min (10 + K) 15)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  rawBank.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (rawBank.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {bonus : GateBonus} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hgood : justifyBonus (avM rawBank) lanes bonus)
    (hchk : checkNode rawBank M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute rawBank p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF bonus M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute rawBank M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hnonempty⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := scopePairs M target
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := scopePairs_valid M target
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM rawBank p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 10 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2.trans (Nat.min_le_left _ _)⟩
  have hL_digit : ∀ p ∈ lanes, p.2 ≤ 15 := fun p hp =>
    (hL_chk p hp).2.trans (Nat.min_le_right _ _)
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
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
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_digit _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM rawBank) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_digit _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM rawBank (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        cases heq : pairs with
        | nil =>
          have hh : (scopePairs M target).isEmpty = false := hnonempty
          change (scopePairs M target) = [] at heq
          simp [heq] at hh
        | cons p ps => simp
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
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete hgood ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF bonus M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

lemma allFromSlice {α : Type} (test : α → Bool) (xs : List α) (i n : ℕ)
    (head : ((xs.drop i).take n).all test = true)
    (tail : (xs.drop (i+n)).all test = true) : (xs.drop i).all test = true := by
  have joined : ((xs.drop i).take n ++ xs.drop (i+n)).all test = true := by
    simp only [List.all_append,head,tail,Bool.and_true]
  rw [← List.drop_drop, List.take_append_drop] at joined
  exact joined

def aliasRawWords : List ℕ := [63,4032,16515072,1056964608,1090785345,2181570690,8726282760,17452565520]

inductive AliasTree where
  | atom : ℕ → AliasTree
  | split : ℕ → AliasTree → AliasTree → AliasTree

def AliasTree.values : AliasTree → List ℕ
  | .atom v => [v]
  | .split _ l r => l.values ++ r.values

def AliasTree.check : AliasTree → ℕ → Bool
  | .atom v, q => Nat.beq q v
  | .split pivot l r, q => bif Nat.ble q pivot then l.check q else r.check q

lemma AliasTree.check_sound (t : AliasTree) {q : ℕ} (h : t.check q = true) : q ∈ t.values := by
  induction t with
  | atom v =>
    change Nat.beq q v = true at h
    exact List.mem_singleton.mpr (Nat.beq_eq.mp h)
  | split pivot l r ihl ihr =>
    change (bif Nat.ble q pivot then l.check q else r.check q) = true at h
    change q ∈ l.values ++ r.values
    cases hc : Nat.ble q pivot
    · simp [hc] at h
      exact List.mem_append_right _ (ihr h)
    · simp [hc] at h
      exact List.mem_append_left _ (ihl h)

def projectedAliasValues (m : ℕ) : List ℕ := 0 :: m :: aliasRawWords.map (· &&& m)

def AliasTree.known (t : AliasTree) (m : ℕ) : Bool :=
  t.values.all (fun q => (projectedAliasValues m).contains q)

def AliasTree.rawAlias (t : AliasTree) (m tt : ℕ) : Bool := t.check (Nat.land tt m)

lemma AliasTree.rawAlias_sound {t : AliasTree} {m tt : ℕ}
    (hknown : t.known m = true) (hcheck : t.rawAlias m tt = true) :
    tt &&& m = 0 ∨ tt &&& m = m ∨ ∃ r ∈ aliasRawWords, tt &&& m = r &&& m := by
  have hm := t.check_sound hcheck
  have ht := List.all_eq_true.mp hknown _ hm
  have hmem : tt &&& m ∈ projectedAliasValues m := by simpa [List.contains_iff_mem, land_eq] using ht
  simp only [projectedAliasValues,List.mem_cons,List.mem_map] at hmem
  rcases hmem with h0 | h1 | ⟨r,hr,he⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨r,hr,he.symm⟩)

def aliasE0Tree0 : AliasTree := (.split 17039425 (.split 960 (.split 15 (.split 0 (.atom 0) (.atom 15)) (.atom 960)) (.split 3932160 (.atom 3932160) (.atom 17039425))) (.split 136315400 (.split 34078850 (.atom 34078850) (.atom 136315400)) (.split 251658240 (.atom 251658240) (.atom 255591375))))
lemma aliasE0Tree0_known : aliasE0Tree0.known 255591375 = true := by decide +kernel

def aliasE0Tree1 : AliasTree := (.split 17039425 (.split 1472 (.split 23 (.split 0 (.atom 0) (.atom 23)) (.atom 1472)) (.split 6029312 (.atom 6029312) (.atom 17039425))) (.split 272630800 (.split 34078850 (.atom 34078850) (.atom 272630800)) (.split 385875968 (.atom 385875968) (.atom 391906775))))
lemma aliasE0Tree1_known : aliasE0Tree1.known 391906775 = true := by decide +kernel

def aliasE0Tree2 : AliasTree := (.split 17039425 (.split 1856 (.split 29 (.split 0 (.atom 0) (.atom 29)) (.atom 1856)) (.split 7602176 (.atom 7602176) (.atom 17039425))) (.split 272630800 (.split 136315400 (.atom 136315400) (.atom 272630800)) (.split 486539264 (.atom 486539264) (.atom 494143325))))
lemma aliasE0Tree2_known : aliasE0Tree2.known 494143325 = true := by decide +kernel

def aliasE0Tree3 : AliasTree := (.split 34078850 (.split 1920 (.split 30 (.split 0 (.atom 0) (.atom 30)) (.atom 1920)) (.split 7864320 (.atom 7864320) (.atom 34078850))) (.split 272630800 (.split 136315400 (.atom 136315400) (.atom 272630800)) (.split 503316480 (.atom 503316480) (.atom 511182750))))
lemma aliasE0Tree3_known : aliasE0Tree3.known 511182750 = true := by decide +kernel

def aliasE0Tree4 : AliasTree := (.split 33554562 (.split 1984 (.split 31 (.split 0 (.atom 0) (.atom 31)) (.atom 1984)) (.split 16777281 (.atom 16777281) (.atom 33554562))) (.split 268436496 (.split 134218248 (.atom 134218248) (.atom 268436496)) (.split 520093696 (.atom 520093696) (.atom 520095711))))
lemma aliasE0Tree4_known : aliasE0Tree4.known 520095711 = true := by decide +kernel

def aliasBalanced (m tt : ℕ) : Bool :=
  if m = 255591375 then aliasE0Tree0.rawAlias m tt else
  if m = 391906775 then aliasE0Tree1.rawAlias m tt else
  if m = 494143325 then aliasE0Tree2.rawAlias m tt else
  if m = 511182750 then aliasE0Tree3.rawAlias m tt else
  if m = 520095711 then aliasE0Tree4.rawAlias m tt else
  false

lemma aliasBalanced_sound {m tt : ℕ} (h : aliasBalanced m tt = true) :
    tt &&& m = 0 ∨ tt &&& m = m ∨ ∃ r ∈ aliasRawWords, tt &&& m = r &&& m := by
  unfold aliasBalanced at h
  split_ifs at h
  · subst m; exact AliasTree.rawAlias_sound aliasE0Tree0_known h
  · subst m; exact AliasTree.rawAlias_sound aliasE0Tree1_known h
  · subst m; exact AliasTree.rawAlias_sound aliasE0Tree2_known h
  · subst m; exact AliasTree.rawAlias_sound aliasE0Tree3_known h
  · subst m; exact AliasTree.rawAlias_sound aliasE0Tree4_known h

def rawV0 : List ℕ := [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520]

lemma axisRawAvail {area z : ℕ} (h : aliasBalanced area z = true) :
    inAvailM area (avM rawV0 area) (z &&& area) := by
  rcases aliasBalanced_sound h with hz | hM | ⟨raw, hraw, heq⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hM)
  · by_cases hz : z &&& area = 0
    · exact Or.inl hz
    · by_cases hm : z &&& area = area
      · exact Or.inr (Or.inl hm)
      · right; right
        unfold avM
        exact Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨raw, hraw, heq.symm⟩), hz, hm⟩

def lanesV0 : List (ℕ × ℕ) := [(255591375, 10), (391906775, 10), (494143325, 10), (511182750, 10), (520095711, 10), (238551950, 8), (385877463, 8), (477103900, 8)]
def bonusV0 : GateBonus := tightAlias aliasBalanced lanesV0 5

lemma bonusV0_good : justifyBonus (avM rawV0) lanesV0 bonusV0 := by
  exact tightAlias_sound rawV0 aliasBalanced lanesV0 5 fun _ _ h => axisRawAvail h

def wordsV0 : List W := [⟨0x1f,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0x0,0x0,0x0⟩,⟨0x7c0,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0x0,0x0,0x0⟩,⟨0x7c0000,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0x40100000,0x0,0x40100000⟩,⟨0x1f000000,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0x0,0x0,0x0⟩,⟨0x1040041,0x3ff800000000007ff,0x1042084108210420841082104,0x37d800000000006fb,0x1042084137d904208410826fb,0x802008000,0x0,0x802008000⟩,⟨0x2080082,0x1ffc00000ffe00000000,0x20140280500a0140280500a01,0x17f800000bfc00000000,0x2014037f900a01bfc80500a01,0x800000400,0x0,0x800000400⟩,⟨0x8200208,0xffe00000000001ffc00000,0x480901202404809012024048,0xf6e00000000001edc00000,0x48f6e12024048091edc24048,0x40000020,0x0,0x40000020⟩,⟨0x10400410,0x7ff0000000000000000000000,0x921242484909212424849092,0x76d0000000000000000000000,0x76d1242484909212424849092,0x2000001,0x0,0x2000001⟩]
def rootsV0 : List St := (wordsV0.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 567489872400 673892058673 11)).map
    (fun ws => ⟨0, 673892058673 - sumC ws, ws⟩)
def rejectedV0 (s : St) : Bool :=
    !noptF bonusV0 0x1f7c07df 0x180c018d 0x7700652 0x7ffffffffffffffffffffffff 567489872400 11 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV0 : checkNode rawV0 0x1f7c07df 0x180c018d 0x7700652 0x7ffffffffffffffffffffffff 567489872400 673892058673 11 lanesV0 wordsV0 = true := by decide +kernel

def symbolicV0 : List St := rootsV0.flatMap (kidsL bonusV0 0x1f7c07df 0x7ffffffffffffffffffffffff 567489872400 10)

def wordTapeV0 : List W := [⟨0x7df,0x7fffffffffffff,0x1f03e07c0f81f03e07c0f81f,0x7e0fc1f83f07e0,0x1f03e07c0ffe0fc1f83f07e0,0x0,0x0,0x0⟩, ⟨0x1f,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0x0,0x0,0x0⟩, ⟨0x7c0000,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0x40100000,0x0,0x40100000⟩, ⟨0x1040041,0x3ff800000000007ff,0x1042084108210420841082104,0x37d800000000006fb,0x1042084137d904208410826fb,0x802008000,0x0,0x802008000⟩, ⟨0x2080082,0x1ffc00000ffe00000000,0x20140280500a0140280500a01,0x17f800000bfc00000000,0x2014037f900a01bfc80500a01,0x800000400,0x0,0x800000400⟩, ⟨0x8200208,0xffe00000000001ffc00000,0x480901202404809012024048,0xf6e00000000001edc00000,0x48f6e12024048091edc24048,0x40000020,0x0,0x40000020⟩, ⟨0x10400410,0x7ff0000000000000000000000,0x921242484909212424849092,0x76d0000000000000000000000,0x76d1242484909212424849092,0x2000001,0x0,0x2000001⟩, ⟨0x7c0,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0x0,0x0,0x0⟩, ⟨0x7c001f,0x1fffff800001ffffffff,0xe31c638c718e31c638c718e3,0x1c738e000001c738e71c,0xe31c7c738e0e31c7c738e71c,0x0,0x0,0x0⟩, ⟨0x104005f,0x3ff800001ffffffff,0x10720e41c8390720e41c83907,0x37c000001be37c6f8,0x10720e41f7c10720fbe37c6f8,0x0,0x0,0x0⟩, ⟨0x820021f,0xffe00000000001ffffffff,0x4b09612c2584b09612c2584b,0xf6800000000001ed3da7b4,0x4bf6812c2584b097ed3da7b4,0x0,0x0,0x0⟩, ⟨0x7c07c0,0x1ffffffffffe00000000,0xfc1f83f07e0fc1f83f07e0fc,0x1c0f81f03e0600000000,0xfc1f9c0f81f03e063f07e0fc,0x0,0x0,0x0⟩, ⟨0x20807c2,0x1ffc007ffffe00000000,0x21d43a8750ea1d43a8750ea1d,0x1788005e2bc400000000,0x21d43b7890ede2bc48750ea1d,0x0,0x0,0x0⟩, ⟨0x1f7c07c0,0x7fffffffffffffffe00000000,0x7fcff9ff3fe7fcff9ff3fe7fc,0x300600c0180300600000000,0x300600c01803007ff3fe7fc,0x0,0x0,0x0⟩, ⟨0x1f7c001f,0x7ffffffffff800001ffffffff,0x7e3fc7f8ff1fe3fc7f8ff1fe3,0x1c0380700e0000000700e01c,0x1c0380700e7e3fc60700e01c,0x0,0x0,0x0⟩, ⟨0x1f000000,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0x0,0x0,0x0⟩, ⟨0x1f00001f,0x7ffffe00000000001ffffffff,0x703e07c0f81f03e07c0f81f03,0xfc1f8000000000003f07e0fc,0xfc1f9c0f81f03e063f07e0fc,0x0,0x0,0x0⟩, ⟨0x1f0007c0,0x7ffffe000007ffffe00000000,0x71ce39c738e71ce39c738e71c,0xe31c6000000e31c600000000,0xe31c7c738e0e31c7c738e71c,0x0,0x0,0x0⟩, ⟨0x1f040041,0x7ffffe003ff800000000007ff,0x704e09c1382704e09c1382704,0xfb1f60007d800000000000fb,0xfb1f7c107df04e09c13820fb,0x0,0x0,0x0⟩, ⟨0x1f080082,0x7fffffffc00000ffe00000000,0x701e03c0780f01e03c0780f01,0xfe1fc3f8000001fc00000000,0xfe1fc3fb80f011fdc0780f01,0x0,0x0,0x0⟩, ⟨0x7c07df,0x1fffffffffffffffffff,0xff1fe3fc7f8ff1fe3fc7f8ff,0x1c0380700e01c0380700,0xff1ffc0380700e01c0380700,0x0,0x0,0x0⟩, ⟨0x1f7c0000,0x7ffffffffff80000000000000,0x7e0fc1f83f07e0fc1f83f07e0,0x1f03e07c0f80000000000000,0x1f03e07c0ffe0fc1f83f07e0,0x0,0x0,0x0⟩, ⟨0x87c0208,0xffffffff800001ffc00000,0xe81d03a0740e81d03a0740e8,0xe2fc5f8b800001c5c00000,0xe8e2fc5f8b8e81d1c5c740e8,0x40000000,0x0,0x40000000⟩, ⟨0x107c0410,0x7ff001fffff80000000000000,0xf21e43c8790f21e43c8790f2,0x70d001c378680000000000000,0x70d1e5c37868f21e43c8790f2,0x0,0x0,0x0⟩]
def stockTapeV0 : List (ℕ × ℕ × List ℕ) := [(2015,602956907024,[0, 1, 2, 3, 4, 5, 6]), (2015,602956907024,[0, 7, 2, 3, 4, 5, 6]), (2015,602956907024,[0, 1, 7, 2, 3, 4, 5, 6]), (8126495,602956907024,[8, 1, 7, 3, 4, 5, 6]), (17039455,602956907024,[9, 1, 7, 2, 4, 5, 6]), (136315423,602956907024,[10, 7, 2, 3, 4, 6]), (136315423,602956907024,[10, 1, 7, 2, 3, 4, 6]), (8128448,602956907024,[11, 7, 1, 3, 4, 5, 6]), (34080706,602956907024,[12, 7, 1, 2, 3, 5, 6]), (528222144,602956907024,[13, 7, 2, 3, 4, 5, 6]), (528222144,602956907024,[13, 1, 7, 2, 3, 4, 5, 6]), (528220191,602956907024,[14, 1, 2, 3, 4, 5, 6]), (528220191,602956907024,[14, 7, 1, 2, 3, 4, 5, 6]), (2015,604031697424,[0, 1, 15, 3, 4, 5, 6]), (2015,604031697424,[0, 7, 15, 3, 4, 5, 6]), (2015,604031697424,[0, 1, 7, 15, 3, 4, 5, 6]), (520093727,604031697424,[16, 1, 7, 3, 4, 5, 6]), (520093727,604031697424,[16, 15, 7, 3, 4, 5, 6]), (520093727,604031697424,[16, 1, 15, 7, 3, 4, 5, 6]), (17039455,604031697424,[9, 7, 15, 4, 5, 6]), (17039455,604031697424,[9, 1, 7, 15, 4, 5, 6]), (136315423,604031697424,[10, 1, 7, 15, 3, 4, 6]), (520095680,604031697424,[17, 7, 1, 3, 4, 5, 6]), (520095680,604031697424,[17, 15, 1, 3, 4, 5, 6]), (520095680,604031697424,[17, 7, 15, 1, 3, 4, 5, 6]), (34080706,604031697424,[12, 1, 15, 3, 5, 6]), (34080706,604031697424,[12, 7, 1, 15, 3, 5, 6]), (520355905,604031697424,[18, 15, 1, 7, 4, 5, 6]), (520618114,604031697424,[19, 15, 1, 7, 3, 5, 6]), (528222144,604031697424,[13, 7, 15, 3, 4, 5, 6]), (528222144,604031697424,[13, 1, 7, 15, 3, 4, 5, 6]), (528220191,604031697424,[14, 1, 15, 3, 4, 5, 6]), (528220191,604031697424,[14, 7, 1, 15, 3, 4, 5, 6]), (8128479,604031697424,[20, 1, 7, 3, 4, 5, 6]), (8128479,604031697424,[20, 15, 1, 7, 3, 4, 5, 6]), (8126495,602956907024,[8, 1, 15, 3, 4, 5, 6]), (520093727,602956907024,[16, 1, 2, 3, 4, 5, 6]), (520093727,602956907024,[16, 15, 2, 3, 4, 5, 6]), (520093727,602956907024,[16, 1, 15, 2, 3, 4, 5, 6]), (17039455,602956907024,[9, 1, 2, 15, 4, 5, 6]), (136315423,602956907024,[10, 1, 2, 15, 3, 4, 6]), (528220160,602956907024,[21, 15, 1, 3, 4, 5, 6]), (142344712,602956907024,[22, 1, 15, 3, 4, 6]), (276562960,602956907024,[23, 1, 15, 3, 4, 5]), (520355905,602956907024,[18, 1, 2, 4, 5, 6]), (520355905,602956907024,[18, 15, 1, 2, 4, 5, 6]), (520618114,602956907024,[19, 15, 1, 2, 3, 5, 6]), (528222144,602956907024,[13, 2, 15, 3, 4, 5, 6]), (528222144,602956907024,[13, 1, 2, 15, 3, 4, 5, 6]), (8128479,602956907024,[20, 1, 2, 3, 4, 5, 6]), (8128479,602956907024,[20, 15, 1, 2, 3, 4, 5, 6]), (8128448,602956907024,[11, 7, 15, 3, 4, 5, 6]), (520095680,602956907024,[17, 7, 2, 3, 4, 5, 6]), (520095680,602956907024,[17, 15, 2, 3, 4, 5, 6]), (520095680,602956907024,[17, 7, 15, 2, 3, 4, 5, 6]), (34080706,602956907024,[12, 7, 2, 15, 3, 5, 6]), (528220160,602956907024,[21, 15, 7, 3, 4, 5, 6]), (276562960,602956907024,[23, 7, 15, 3, 4, 5]), (520355905,602956907024,[18, 15, 7, 2, 4, 5, 6]), (520618114,602956907024,[19, 7, 2, 3, 5, 6]), (520618114,602956907024,[19, 15, 7, 2, 3, 5, 6]), (528220191,602956907024,[14, 2, 15, 3, 4, 5, 6]), (528220191,602956907024,[14, 7, 2, 15, 3, 4, 5, 6]), (8128479,602956907024,[20, 7, 2, 3, 4, 5, 6]), (8128479,602956907024,[20, 15, 7, 2, 3, 4, 5, 6]), (2015,602956907024,[0, 1, 2, 15, 3, 4, 5, 6]), (2015,602956907024,[0, 7, 2, 15, 3, 4, 5, 6]), (2015,602956907024,[0, 1, 7, 2, 15, 3, 4, 5, 6]), (8126495,602956907024,[8, 1, 7, 15, 3, 4, 5, 6]), (520093727,602956907024,[16, 1, 7, 2, 3, 4, 5, 6]), (520093727,602956907024,[16, 15, 7, 2, 3, 4, 5, 6]), (520093727,602956907024,[16, 1, 15, 7, 2, 3, 4, 5, 6]), (17039455,602956907024,[9, 7, 2, 15, 4, 5, 6]), (17039455,602956907024,[9, 1, 7, 2, 15, 4, 5, 6]), (136315423,602956907024,[10, 7, 2, 15, 3, 4, 6]), (136315423,602956907024,[10, 1, 7, 2, 15, 3, 4, 6]), (8128448,602956907024,[11, 7, 1, 15, 3, 4, 5, 6]), (520095680,602956907024,[17, 7, 1, 2, 3, 4, 5, 6]), (520095680,602956907024,[17, 15, 1, 2, 3, 4, 5, 6]), (520095680,602956907024,[17, 7, 15, 1, 2, 3, 4, 5, 6]), (34080706,602956907024,[12, 1, 2, 15, 3, 5, 6]), (34080706,602956907024,[12, 7, 1, 2, 15, 3, 5, 6]), (528220160,602956907024,[21, 15, 1, 7, 3, 4, 5, 6]), (142344712,602956907024,[22, 1, 7, 15, 3, 4, 6]), (276562960,602956907024,[23, 1, 7, 15, 3, 4, 5]), (520355905,602956907024,[18, 1, 7, 2, 4, 5, 6]), (520355905,602956907024,[18, 15, 1, 7, 2, 4, 5, 6]), (520618114,602956907024,[19, 1, 7, 2, 3, 5, 6]), (520618114,602956907024,[19, 15, 1, 7, 2, 3, 5, 6]), (528222144,602956907024,[13, 7, 2, 15, 3, 4, 5, 6]), (528222144,602956907024,[13, 1, 7, 2, 15, 3, 4, 5, 6]), (528220191,602956907024,[14, 1, 2, 15, 3, 4, 5, 6]), (528220191,602956907024,[14, 7, 1, 2, 15, 3, 4, 5, 6]), (8128479,602956907024,[20, 1, 7, 2, 3, 4, 5, 6]), (8128479,602956907024,[20, 15, 1, 7, 2, 3, 4, 5, 6])]
def firstV0 : List St :=
  stockTapeV0.map (fun r => ⟨r.1,r.2.1,r.2.2.map (fun i => wordTapeV0.getD i ⟨0,0,0,0,0,0,0,0⟩)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma firstV0_exact : symbolicV0 = firstV0 := by rfl

def continuationV0 (s : St) : Bool :=
  !noptF bonusV0 0x1f7c07df 0x180c018d 0x7700652 0x7ffffffffffffffffffffffff 567489872400 10 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_0 : ((firstV0.drop 0).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_2 : ((firstV0.drop 2).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_4 : ((firstV0.drop 4).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_6 : ((firstV0.drop 6).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_8 : ((firstV0.drop 8).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_10 : ((firstV0.drop 10).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_12 : ((firstV0.drop 12).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_14 : ((firstV0.drop 14).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_16 : ((firstV0.drop 16).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_18 : ((firstV0.drop 18).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_20 : ((firstV0.drop 20).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_22 : ((firstV0.drop 22).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_24 : ((firstV0.drop 24).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_26 : ((firstV0.drop 26).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_28 : ((firstV0.drop 28).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_30 : ((firstV0.drop 30).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_32 : ((firstV0.drop 32).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_34 : ((firstV0.drop 34).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_36 : ((firstV0.drop 36).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_38 : ((firstV0.drop 38).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_40 : ((firstV0.drop 40).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_42 : ((firstV0.drop 42).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_44 : ((firstV0.drop 44).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_46 : ((firstV0.drop 46).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_48 : ((firstV0.drop 48).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_50 : ((firstV0.drop 50).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_52 : ((firstV0.drop 52).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_54 : ((firstV0.drop 54).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_56 : ((firstV0.drop 56).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_58 : ((firstV0.drop 58).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_60 : ((firstV0.drop 60).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_62 : ((firstV0.drop 62).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_64 : ((firstV0.drop 64).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_66 : ((firstV0.drop 66).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_68 : ((firstV0.drop 68).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_70 : ((firstV0.drop 70).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_72 : ((firstV0.drop 72).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_74 : ((firstV0.drop 74).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_76 : ((firstV0.drop 76).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_78 : ((firstV0.drop 78).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_80 : ((firstV0.drop 80).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_82 : ((firstV0.drop 82).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_84 : ((firstV0.drop 84).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_86 : ((firstV0.drop 86).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_88 : ((firstV0.drop 88).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_90 : ((firstV0.drop 90).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_92 : ((firstV0.drop 92).take 2).all continuationV0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV0_94 : (firstV0.drop 94).all continuationV0 = true := by decide +kernel

lemma impossibleV0 : rootsV0.all rejectedV0 = true := by
  apply expand_refute bonusV0 0x1f7c07df 0x180c018d 0x7700652 0x7ffffffffffffffffffffffff 567489872400 8
  · decide +kernel
  · change symbolicV0.all continuationV0 = true
    rw [firstV0_exact]
    have h94 := checkedV0_94
    have h92 := allFromSlice continuationV0 firstV0 92 2 checkedV0_92 h94
    have h90 := allFromSlice continuationV0 firstV0 90 2 checkedV0_90 h92
    have h88 := allFromSlice continuationV0 firstV0 88 2 checkedV0_88 h90
    have h86 := allFromSlice continuationV0 firstV0 86 2 checkedV0_86 h88
    have h84 := allFromSlice continuationV0 firstV0 84 2 checkedV0_84 h86
    have h82 := allFromSlice continuationV0 firstV0 82 2 checkedV0_82 h84
    have h80 := allFromSlice continuationV0 firstV0 80 2 checkedV0_80 h82
    have h78 := allFromSlice continuationV0 firstV0 78 2 checkedV0_78 h80
    have h76 := allFromSlice continuationV0 firstV0 76 2 checkedV0_76 h78
    have h74 := allFromSlice continuationV0 firstV0 74 2 checkedV0_74 h76
    have h72 := allFromSlice continuationV0 firstV0 72 2 checkedV0_72 h74
    have h70 := allFromSlice continuationV0 firstV0 70 2 checkedV0_70 h72
    have h68 := allFromSlice continuationV0 firstV0 68 2 checkedV0_68 h70
    have h66 := allFromSlice continuationV0 firstV0 66 2 checkedV0_66 h68
    have h64 := allFromSlice continuationV0 firstV0 64 2 checkedV0_64 h66
    have h62 := allFromSlice continuationV0 firstV0 62 2 checkedV0_62 h64
    have h60 := allFromSlice continuationV0 firstV0 60 2 checkedV0_60 h62
    have h58 := allFromSlice continuationV0 firstV0 58 2 checkedV0_58 h60
    have h56 := allFromSlice continuationV0 firstV0 56 2 checkedV0_56 h58
    have h54 := allFromSlice continuationV0 firstV0 54 2 checkedV0_54 h56
    have h52 := allFromSlice continuationV0 firstV0 52 2 checkedV0_52 h54
    have h50 := allFromSlice continuationV0 firstV0 50 2 checkedV0_50 h52
    have h48 := allFromSlice continuationV0 firstV0 48 2 checkedV0_48 h50
    have h46 := allFromSlice continuationV0 firstV0 46 2 checkedV0_46 h48
    have h44 := allFromSlice continuationV0 firstV0 44 2 checkedV0_44 h46
    have h42 := allFromSlice continuationV0 firstV0 42 2 checkedV0_42 h44
    have h40 := allFromSlice continuationV0 firstV0 40 2 checkedV0_40 h42
    have h38 := allFromSlice continuationV0 firstV0 38 2 checkedV0_38 h40
    have h36 := allFromSlice continuationV0 firstV0 36 2 checkedV0_36 h38
    have h34 := allFromSlice continuationV0 firstV0 34 2 checkedV0_34 h36
    have h32 := allFromSlice continuationV0 firstV0 32 2 checkedV0_32 h34
    have h30 := allFromSlice continuationV0 firstV0 30 2 checkedV0_30 h32
    have h28 := allFromSlice continuationV0 firstV0 28 2 checkedV0_28 h30
    have h26 := allFromSlice continuationV0 firstV0 26 2 checkedV0_26 h28
    have h24 := allFromSlice continuationV0 firstV0 24 2 checkedV0_24 h26
    have h22 := allFromSlice continuationV0 firstV0 22 2 checkedV0_22 h24
    have h20 := allFromSlice continuationV0 firstV0 20 2 checkedV0_20 h22
    have h18 := allFromSlice continuationV0 firstV0 18 2 checkedV0_18 h20
    have h16 := allFromSlice continuationV0 firstV0 16 2 checkedV0_16 h18
    have h14 := allFromSlice continuationV0 firstV0 14 2 checkedV0_14 h16
    have h12 := allFromSlice continuationV0 firstV0 12 2 checkedV0_12 h14
    have h10 := allFromSlice continuationV0 firstV0 10 2 checkedV0_10 h12
    have h8 := allFromSlice continuationV0 firstV0 8 2 checkedV0_8 h10
    have h6 := allFromSlice continuationV0 firstV0 6 2 checkedV0_6 h8
    have h4 := allFromSlice continuationV0 firstV0 4 2 checkedV0_4 h6
    have h2 := allFromSlice continuationV0 firstV0 2 2 checkedV0_2 h4
    have h0 := allFromSlice continuationV0 firstV0 0 2 checkedV0_0 h2
    simpa only [List.drop_zero] using h0
lemma floorV0 (fact0 : SubRefute rawV0 255591375 9) (fact1 : SubRefute rawV0 391906775 9) (fact2 : SubRefute rawV0 494143325 9) (fact3 : SubRefute rawV0 511182750 9) (fact4 : SubRefute rawV0 520095711 9) (fact5 : SubRefute rawV0 238551950 7) (fact6 : SubRefute rawV0 385877463 7) (fact7 : SubRefute rawV0 477103900 7) : SubRefute rawV0 0x1f7c07df 11 := by
  apply prove_submat rawV0 bonusV0_good wordsValidV0
  · intro p hp
    simp only [lanesV0,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fact0
    · exact fact1
    · exact fact2
    · exact fact3
    · exact fact4
    · exact fact5
    · exact fact6
    · exact fact7
  · simpa [rootsV0,rejectedV0] using impossibleV0

def lanesV0d5 : List (ℕ × ℕ) := []
def wordsV0d5 : List W := [⟨0xe,0xfff,0x41041041,0xfbe,0x41041fbe,0x0,0x0,0x0⟩,⟨0x380,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x0,0x0,0x0⟩,⟨0x380000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x0,0x0,0x0⟩,⟨0xe000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x0,0x0,0x0⟩,⟨0x2080082,0x3f03f000,0x451451451,0x2e02e000,0x46e46e451,0x0,0x0,0x0⟩,⟨0x8200208,0xfc0000fc0,0x28a28a28a,0xd40000d40,0xd4a28ad4a,0x0,0x0,0x0⟩]
def rootsV0d5 : List St := (wordsV0d5.sublists.filter (okRoot 0xfffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV0d5 (s : St) : Bool :=
    !noptF noBonus 0xe38038e 0x808018c 0x6300202 0xfffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV0d5 : checkNode rawV0 0xe38038e 0x808018c 0x6300202 0xfffffffff 0 0 7 lanesV0d5 wordsV0d5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV0d5 : rootsV0d5.all rejectedV0d5 = true := by decide +kernel
lemma floorV0d5 : SubRefute rawV0 0xe38038e 7 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesV0d5) wordsValidV0d5
  · simp [lanesV0d5]
  · simpa [rootsV0d5,rejectedV0d5] using impossibleV0d5

def lanesV0d6 : List (ℕ × ℕ) := []
def wordsV0d6 : List W := [⟨0x17,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0x0,0x0,0x0⟩,⟨0x5c0,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0x0,0x0,0x0⟩,⟨0x17000000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0x0,0x0,0x0⟩,⟨0x1000041,0x7f,0x142850a14,0x6b,0x142850a6b,0x0,0x0,0x0⟩,⟨0x2000082,0x1fc000,0x2142850a1,0x178000,0x2143790a1,0x0,0x0,0x0⟩,⟨0x10000410,0x7f0000000,0xa142850a,0x750000000,0x75142850a,0x0,0x0,0x0⟩]
def rootsV0d6 : List St := (wordsV0d6.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV0d6 (s : St) : Bool :=
    !noptF noBonus 0x170005d7 0x10000185 0x7000452 0x7ffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV0d6 : checkNode rawV0 0x170005d7 0x10000185 0x7000452 0x7ffffffff 0 0 7 lanesV0d6 wordsV0d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV0d6 : rootsV0d6.all rejectedV0d6 = true := by decide +kernel
lemma floorV0d6 : SubRefute rawV0 0x170005d7 7 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesV0d6) wordsValidV0d6
  · simp [lanesV0d6]
  · simpa [rootsV0d6,rejectedV0d6] using impossibleV0d6

def lanesV0d7 : List (ℕ × ℕ) := []
def wordsV0d7 : List W := [⟨0x1c,0x3fff,0x10204081,0x3f7e,0x10207f7e,0x0,0x0,0x0⟩,⟨0x700,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0x0,0x0,0x0⟩,⟨0x700000,0x0,0x3870e1c38,0x0,0x3870e1c38,0x0,0x0,0x0⟩,⟨0x1c000000,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0x0,0x0,0x0⟩,⟨0x8200208,0xfe03f80,0x122448912,0xda03680,0x12da4b692,0x0,0x0,0x0⟩,⟨0x10400410,0x7f0000000,0x254a952a5,0x5a0000000,0x5a4a952a5,0x0,0x0,0x0⟩]
def rootsV0d7 : List St := (wordsV0d7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV0d7 (s : St) : Bool :=
    !noptF noBonus 0x1c70071c 0x1800010c 0x4700610 0x7ffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV0d7 : checkNode rawV0 0x1c70071c 0x1800010c 0x4700610 0x7ffffffff 0 0 7 lanesV0d7 wordsV0d7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV0d7 : rootsV0d7.all rejectedV0d7 = true := by decide +kernel
lemma floorV0d7 : SubRefute rawV0 0x1c70071c 7 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesV0d7) wordsValidV0d7
  · simp [lanesV0d7]
  · simpa [rootsV0d7,rejectedV0d7] using impossibleV0d7

def lanesE0New2284 : List (ℕ × ℕ) := []
def wordsE0New2284 : List W := [⟨0x1c,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x700,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨0x1c000000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x8000208,0xf0f0,0x22222,0xd0d0,0x2d2d2,0x0,0x0,0x0⟩,⟨0x10000410,0xf0000,0x55555,0xa0000,0xa5555,0x0,0x0,0x0⟩]
def rootsE0New2284 : List St := (wordsE0New2284.sublists.filter (okRoot 0xfffff 0 0 6)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedE0New2284 (s : St) : Bool :=
    !noptF noBonus 0x1c00071c 0x1800010c 0x4000610 0xfffff 0 6 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidE0New2284 : checkNode rawV0 0x1c00071c 0x1800010c 0x4000610 0xfffff 0 0 6 lanesE0New2284 wordsE0New2284 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleE0New2284 : rootsE0New2284.all rejectedE0New2284 = true := by decide +kernel
lemma floorE0New2284 : SubRefute rawV0 0x1c00071c 6 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesE0New2284) wordsValidE0New2284
  · simp [lanesE0New2284]
  · simpa [rootsE0New2284,rejectedE0New2284] using impossibleE0New2284

def lanesE0New3236 : List (ℕ × ℕ) := []
def wordsE0New3236 : List W := [⟨0xd,0x3ffff,0x0,0x3ffff,0x3ffff,0x0,0x0,0x0⟩,⟨0x340,0xfc0000,0xc30c30c3,0xf00000,0xc3f030c3,0x0,0x0,0x0⟩,⟨0x340000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x0,0x0,0x0⟩,⟨0xd000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x0,0x0,0x0⟩,⟨0x1040041,0x3f00003f,0x451451451,0x2e00002e,0x46e45146e,0x0,0x0,0x0⟩,⟨0x8200208,0xfc003f000,0x28a28a28a,0xd40035000,0xd4a2b528a,0x0,0x0,0x0⟩]
def rootsE0New3236 : List St := (wordsE0New3236.sublists.filter (okRoot 0xfffffffff 0 0 6)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedE0New3236 (s : St) : Bool :=
    !noptF noBonus 0xd34034d 0x804010d 0x5300240 0xfffffffff 0 6 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidE0New3236 : checkNode rawV0 0xd34034d 0x804010d 0x5300240 0xfffffffff 0 0 6 lanesE0New3236 wordsE0New3236 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleE0New3236 : rootsE0New3236.all rejectedE0New3236 = true := by decide +kernel
lemma floorE0New3236 : SubRefute rawV0 0xd34034d 6 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesE0New3236) wordsValidE0New3236
  · simp [lanesE0New3236]
  · simpa [rootsE0New3236,rejectedE0New3236] using impossibleE0New3236

def lanesE0New3620 : List (ℕ × ℕ) := []
def wordsE0New3620 : List W := [⟨0x7,0xfff,0x41041041,0xfbe,0x41041fbe,0x0,0x0,0x0⟩,⟨0x1c0,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x0,0x0,0x0⟩,⟨0x1c0000,0xfff000000,0x104104104,0xefb000000,0xefb104104,0x0,0x0,0x0⟩,⟨0x7000000,0x0,0xe38e38e38,0x0,0xe38e38e38,0x0,0x0,0x0⟩,⟨0x1040041,0x3f00003f,0x28a28a28a,0x35000035,0x2b528a2b5,0x0,0x0,0x0⟩,⟨0x2080082,0xfc003f000,0x451451451,0xb8002e000,0xb9146e451,0x0,0x0,0x0⟩]
def rootsE0New3620 : List St := (wordsE0New3620.sublists.filter (okRoot 0xfffffffff 0 0 6)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedE0New3620 (s : St) : Bool :=
    !noptF noBonus 0x71c01c7 0xc0185 0x7100042 0xfffffffff 0 6 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidE0New3620 : checkNode rawV0 0x71c01c7 0xc0185 0x7100042 0xfffffffff 0 0 6 lanesE0New3620 wordsE0New3620 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleE0New3620 : rootsE0New3620.all rejectedE0New3620 = true := by decide +kernel
lemma floorE0New3620 : SubRefute rawV0 0x71c01c7 6 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesE0New3620) wordsValidE0New3620
  · simp [lanesE0New3620]
  · simpa [rootsE0New3620,rejectedE0New3620] using impossibleE0New3620

def lanesV0d1 : List (ℕ × ℕ) := [(385877463, 8), (119275975, 7)]
def wordsV0d1 : List W := [⟨0x17,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x0,0x0,0x0⟩,⟨0x5c0,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0x0,0x0,0x0⟩,⟨0x5c0000,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x1,0x0,0x1⟩,⟨0x17000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0x0,0x0,0x0⟩,⟨0x1040041,0x1ff0000001ff,0x1108844221108844,0x1bb0000001bb,0x11089bb2211089bb,0x0,0x0,0x0⟩,⟨0x2080082,0x3fe00007fc0000,0x205028140a050281,0x2fc00005f80000,0x206fc8140df90281,0x0,0x0,0x0⟩,⟨0x10400410,0x7fc0000000000000,0xa8542a150a8542a,0x7540000000000000,0x754542a150a8542a,0x20,0x0,0x20⟩]
def rootsV0d1 : List St := (wordsV0d1.sublists.filter (okRoot 0x7fffffffffffffff 528 593 9)).map
    (fun ws => ⟨0, 593 - sumC ws, ws⟩)
def rejectedV0d1 (s : St) : Bool :=
    !noptF noBonus 0x175c05d7 0x100c0185 0x7500452 0x7fffffffffffffff 528 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV0d1 : checkNode rawV0 0x175c05d7 0x100c0185 0x7500452 0x7fffffffffffffff 528 593 9 lanesV0d1 wordsV0d1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV0d1Part0 : ((rootsV0d1.drop 0).take 1).all rejectedV0d1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV0d1Part1 : ((rootsV0d1.drop 1).take 1).all rejectedV0d1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV0d1Part2 : ((rootsV0d1.drop 2).take 1).all rejectedV0d1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV0d1Part3 : ((rootsV0d1.drop 3).take 1).all rejectedV0d1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV0d1Part4 : (rootsV0d1.drop 4).all rejectedV0d1 = true := by decide +kernel

lemma impossibleV0d1 : rootsV0d1.all rejectedV0d1 = true := by
  have h3 := allFromSlice rejectedV0d1 rootsV0d1 3 1 rootV0d1Part3 rootV0d1Part4
  have h2 := allFromSlice rejectedV0d1 rootsV0d1 2 1 rootV0d1Part2 h3
  have h1 := allFromSlice rejectedV0d1 rootsV0d1 1 1 rootV0d1Part1 h2
  have h0 := allFromSlice rejectedV0d1 rootsV0d1 0 1 rootV0d1Part0 h1
  simpa only [List.drop_zero] using h0
lemma floorV0d1 : SubRefute rawV0 0x175c05d7 9 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesV0d1) wordsValidV0d1
  · intro p hp
    simp only [lanesV0d1,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl
    · exact floorV0d6
    · exact floorE0New3620
  · simpa [rootsV0d1,rejectedV0d1] using impossibleV0d1

def rawV10 : List ℕ := rawV0

def lanesV10 : List (ℕ × ℕ) := [(221512525, 7), (469763868, 7)]
def wordsV10 : List W := [⟨0x1d,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0x0,0x0,0x0⟩,⟨0x740,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0x0,0x0,0x0⟩,⟨0x740000,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,0x20,0x0,0x20⟩,⟨0x1d000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x0,0x0,0x0⟩,⟨0x1040041,0x1ff0000001ff,0x2090482412090482,0x17d00000017d,0x209057d41209057d,0x20,0x0,0x20⟩,⟨0x8200208,0x3fe00007fc0000,0x904824120904824,0x3b6000076c0000,0x93b6241276c4824,0x0,0x0,0x0⟩,⟨0x10400410,0x7fc0000000000000,0x1249249249249249,0x6d80000000000000,0x6d89249249249249,0x1,0x0,0x1⟩]
def rootsV10 : List St := (wordsV10.sublists.filter (okRoot 0x7fffffffffffffff 528 594 9)).map
    (fun ws => ⟨0, 594 - sumC ws, ws⟩)
def rejectedV10 (s : St) : Bool :=
    !noptF noBonus 0x1d74075d 0x1804010d 0x5700650 0x7fffffffffffffff 528 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV10 : checkNode rawV10 0x1d74075d 0x1804010d 0x5700650 0x7fffffffffffffff 528 594 9 lanesV10 wordsV10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV10Part0 : ((rootsV10.drop 0).take 1).all rejectedV10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV10Part1 : ((rootsV10.drop 1).take 1).all rejectedV10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV10Part2 : ((rootsV10.drop 2).take 1).all rejectedV10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV10Part3 : ((rootsV10.drop 3).take 1).all rejectedV10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV10Part4 : (rootsV10.drop 4).all rejectedV10 = true := by decide +kernel

lemma impossibleV10 : rootsV10.all rejectedV10 = true := by
  have h3 := allFromSlice rejectedV10 rootsV10 3 1 rootV10Part3 rootV10Part4
  have h2 := allFromSlice rejectedV10 rootsV10 2 1 rootV10Part2 h3
  have h1 := allFromSlice rejectedV10 rootsV10 1 1 rootV10Part1 h2
  have h0 := allFromSlice rejectedV10 rootsV10 0 1 rootV10Part0 h1
  simpa only [List.drop_zero] using h0
lemma floorV10 : SubRefute rawV10 0x1d74075d 9 := by
  apply prove_submat rawV10 (noBonus_good (avM rawV10) lanesV10) wordsValidV10
  · intro p hp
    simp only [lanesV10,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl
    · exact floorE0New3236
    · exact floorE0New2284
  · simpa [rootsV10,rejectedV10] using impossibleV10

def rawV11 : List ℕ := rawV0

def lanesV11 : List (ℕ × ℕ) := [(238551950, 8), (469763868, 7)]
def wordsV11 : List W := [⟨0x1e,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x0,0x0,0x0⟩,⟨0x780,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0x0,0x0,0x0⟩,⟨0x780000,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,0x20,0x0,0x20⟩,⟨0x1e000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x0,0x0,0x0⟩,⟨0x2080082,0x1ff007fc0000,0x205028140a050281,0x17e005f80000,0x205037e40df90281,0x20,0x0,0x20⟩,⟨0x8200208,0x3fe0000003fe00,0x904824120904824,0x3b60000003b600,0x93b62412093b624,0x0,0x0,0x0⟩,⟨0x10400410,0x7fc0000000000000,0x128944a25128944a,0x6d40000000000000,0x6d4944a25128944a,0x1,0x0,0x1⟩]
def rootsV11 : List St := (wordsV11.sublists.filter (okRoot 0x7fffffffffffffff 528 593 9)).map
    (fun ws => ⟨0, 593 - sumC ws, ws⟩)
def rejectedV11 (s : St) : Bool :=
    !noptF noBonus 0x1e78079e 0x1808018c 0x6700612 0x7fffffffffffffff 528 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV11 : checkNode rawV11 0x1e78079e 0x1808018c 0x6700612 0x7fffffffffffffff 528 593 9 lanesV11 wordsV11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV11Part0 : ((rootsV11.drop 0).take 1).all rejectedV11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV11Part1 : ((rootsV11.drop 1).take 1).all rejectedV11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV11Part2 : ((rootsV11.drop 2).take 1).all rejectedV11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV11Part3 : ((rootsV11.drop 3).take 1).all rejectedV11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV11Part4 : (rootsV11.drop 4).all rejectedV11 = true := by decide +kernel

lemma impossibleV11 : rootsV11.all rejectedV11 = true := by
  have h3 := allFromSlice rejectedV11 rootsV11 3 1 rootV11Part3 rootV11Part4
  have h2 := allFromSlice rejectedV11 rootsV11 2 1 rootV11Part2 h3
  have h1 := allFromSlice rejectedV11 rootsV11 1 1 rootV11Part1 h2
  have h0 := allFromSlice rejectedV11 rootsV11 0 1 rootV11Part0 h1
  simpa only [List.drop_zero] using h0
lemma floorV11 : SubRefute rawV11 0x1e78079e 9 := by
  apply prove_submat rawV11 (noBonus_good (avM rawV11) lanesV11) wordsValidV11
  · intro p hp
    simp only [lanesV11,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl
    · exact floorV0d5
    · exact floorE0New2284
  · simpa [rootsV11,rejectedV11] using impossibleV11

def lanesV12Strong : List (ℕ × ℕ) := [(385877463, 8), (469763868, 7)]
def wordsV12Strong : List W := [⟨0x1f,0xffffff,0x3030303030303,0xfcfcfc,0x3030303fcfcfc,0x0,0x0,0x0⟩,⟨0x7c0,0xffff000000,0x1c1c1c1c1c1c1c,0xe3e3000000,0x1c1ce3e31c1c1c,0x0,0x0,0x0⟩,⟨0x1f000000,0xffff0000000000,0xe0e0e0e0e0e0e0,0x1f1f0000000000,0x1f1fe0e0e0e0e0,0x0,0x0,0x0⟩,⟨0x1000041,0xff,0x24242424242424,0xdb,0x242424242424db,0x20,0x0,0x20⟩,⟨0x2000082,0xff000000,0x41414141414141,0xbe000000,0x414141be414141,0x20,0x0,0x20⟩,⟨0x8000208,0xff0000ff0000,0x8080808080808,0xf70000f70000,0x8f70808f70808,0x1,0x0,0x1⟩,⟨0x10000410,0xff000000000000,0x12121212121212,0xed000000000000,0xed121212121212,0x0,0x0,0x0⟩]
def rootsV12Strong : List St := (wordsV12Strong.sublists.filter (okRoot 0xffffffffffffff 528 593 9)).map
    (fun ws => ⟨0, 593 - sumC ws, ws⟩)
def rejectedV12Strong (s : St) : Bool :=
    !noptF noBonus 0x1f0007df 0x1800018d 0x7000652 0xffffffffffffff 528 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV12Strong : checkNode rawV0 0x1f0007df 0x1800018d 0x7000652 0xffffffffffffff 528 593 9 lanesV12Strong wordsV12Strong = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV12StrongPart0 : ((rootsV12Strong.drop 0).take 1).all rejectedV12Strong = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV12StrongPart1 : ((rootsV12Strong.drop 1).take 1).all rejectedV12Strong = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV12StrongPart2 : ((rootsV12Strong.drop 2).take 1).all rejectedV12Strong = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootV12StrongPart3 : (rootsV12Strong.drop 3).all rejectedV12Strong = true := by decide +kernel

lemma impossibleV12Strong : rootsV12Strong.all rejectedV12Strong = true := by
  have h2 := allFromSlice rejectedV12Strong rootsV12Strong 2 1 rootV12StrongPart2 rootV12StrongPart3
  have h1 := allFromSlice rejectedV12Strong rootsV12Strong 1 1 rootV12StrongPart1 h2
  have h0 := allFromSlice rejectedV12Strong rootsV12Strong 0 1 rootV12StrongPart0 h1
  simpa only [List.drop_zero] using h0
lemma floorV12Strong : SubRefute rawV0 0x1f0007df 9 := by
  apply prove_submat rawV0 (noBonus_good (avM rawV0) lanesV12Strong) wordsValidV12Strong
  · intro p hp
    simp only [lanesV12Strong,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl
    · exact floorV0d6
    · exact floorE0New2284
  · simpa [rootsV12Strong,rejectedV12Strong] using impossibleV12Strong

def rawV1 : List ℕ := [63, 258048, 16515072, 1056964608, 1090785345, 2181570690, 17452565520, 34905131040]

def lanesV1d0 : List (ℕ × ℕ) := []
def wordsV1d0 : List W := [⟨0x31,0xfff,0x41041041,0xfbe,0x41041fbe,0x0,0x0,0x0⟩,⟨0x31000,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x0,0x0,0x0⟩,⟨0xc40000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x0,0x0,0x0⟩,⟨0x31000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x0,0x0,0x0⟩,⟨0x1041001,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0x0,0x0,0x0⟩,⟨0x10410010,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0x0,0x0,0x0⟩,⟨0x20820020,0xfc0fc0,0xa28a28a28,0x5c05c0,0xa285e85e8,0x0,0x0,0x0⟩]
def rootsV1d0 : List St := (wordsV1d0.sublists.filter (okRoot 0xfffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d0 (s : St) : Bool :=
    !noptF noBonus 0x31c71031 0x10070021 0x21c01010 0xfffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d0 : checkNode rawV1 0x31c71031 0x10070021 0x21c01010 0xfffffffff 0 0 7 lanesV1d0 wordsV1d0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d0 : rootsV1d0.all rejectedV1d0 = true := by decide +kernel
lemma floorV1d0 : SubRefute rawV1 0x31c71031 7 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d0) wordsValidV1d0
  · simp [lanesV1d0]
  · simpa [rootsV1d0,rejectedV1d0] using impossibleV1d0

def lanesV1d1 : List (ℕ × ℕ) := []
def wordsV1d1 : List W := [⟨0x13,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x0,0x0,0x0⟩,⟨0x13000,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0x0,0x0,0x0⟩,⟨0x4c0000,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0x0,0x0,0x0⟩,⟨0x13000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x0,0x0,0x0⟩,⟨0x1041001,0xfc003f,0x514514514,0xac002b,0x514ad452b,0x0,0x0,0x0⟩,⟨0x2082002,0x3f000fc0,0x861861861,0x1e000780,0x85e8617a1,0x0,0x0,0x0⟩,⟨0x10410010,0xfc003f000,0x28a28a28a,0xd40035000,0xd4a2b528a,0x0,0x0,0x0⟩]
def rootsV1d1 : List St := (wordsV1d1.sublists.filter (okRoot 0xfffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d1 (s : St) : Bool :=
    !noptF noBonus 0x134d3013 0x100d2001 0x3401012 0xfffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d1 : checkNode rawV1 0x134d3013 0x100d2001 0x3401012 0xfffffffff 0 0 7 lanesV1d1 wordsV1d1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d1 : rootsV1d1.all rejectedV1d1 = true := by decide +kernel
lemma floorV1d1 : SubRefute rawV1 0x134d3013 7 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d1) wordsValidV1d1
  · simp [lanesV1d1]
  · simpa [rootsV1d1,rejectedV1d1] using impossibleV1d1

def lanesV1d2 : List (ℕ × ℕ) := []
def wordsV1d2 : List W := [⟨0x23,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x23000,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x8c0000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x41001,0x7007,0x12492,0x5005,0x15495,0x0,0x0,0x0⟩,⟨0x82002,0x381c0,0x9249,0x30180,0x31389,0x0,0x0,0x0⟩,⟨0x820020,0xe38,0x24924,0x618,0x2471c,0x0,0x0,0x0⟩]
def rootsV1d2 : List St := (wordsV1d2.sublists.filter (okRoot 0x3ffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d2 (s : St) : Bool :=
    !noptF noBonus 0x8e3023 0xe2021 0x801002 0x3ffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d2 : checkNode rawV1 0x8e3023 0xe2021 0x801002 0x3ffff 0 0 5 lanesV1d2 wordsV1d2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d2 : rootsV1d2.all rejectedV1d2 = true := by decide +kernel
lemma floorV1d2 : SubRefute rawV1 0x8e3023 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d2) wordsValidV1d2
  · simp [lanesV1d2]
  · simpa [rootsV1d2,rejectedV1d2] using impossibleV1d2

def lanesV1d3 : List (ℕ × ℕ) := []
def wordsV1d3 : List W := [⟨0x13000,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x4c0000,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨0x13000000,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨0x1041000,0xf00,0x55555,0xa00,0x55a55,0x0,0x0,0x0⟩,⟨0x2082000,0xf00f,0x88888,0x7007,0x87887,0x0,0x0,0x0⟩,⟨0x10410000,0xf00f0,0x22222,0xd00d0,0xd22d2,0x0,0x0,0x0⟩]
def rootsV1d3 : List St := (wordsV1d3.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d3 (s : St) : Bool :=
    !noptF noBonus 0x134d3000 0x100d2000 0x3401000 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d3 : checkNode rawV1 0x134d3000 0x100d2000 0x3401000 0xfffff 0 0 5 lanesV1d3 wordsV1d3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d3 : rootsV1d3.all rejectedV1d3 = true := by decide +kernel
lemma floorV1d3 : SubRefute rawV1 0x134d3000 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d3) wordsValidV1d3
  · simp [lanesV1d3]
  · simpa [rootsV1d3,rejectedV1d3] using impossibleV1d3

def lanesV1d4 : List (ℕ × ℕ) := []
def wordsV1d4 : List W := [⟨0x31,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x31000,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨0x31000000,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨0x1001001,0xf,0x66666,0x9,0x66669,0x0,0x0,0x0⟩,⟨0x10010010,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩,⟨0x20020020,0xf0f0,0x88888,0x7070,0x87878,0x0,0x0,0x0⟩]
def rootsV1d4 : List St := (wordsV1d4.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d4 (s : St) : Bool :=
    !noptF noBonus 0x31031031 0x10030021 0x21001010 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d4 : checkNode rawV1 0x31031031 0x10030021 0x21001010 0xfffff 0 0 5 lanesV1d4 wordsV1d4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d4 : rootsV1d4.all rejectedV1d4 = true := by decide +kernel
lemma floorV1d4 : SubRefute rawV1 0x31031031 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d4) wordsValidV1d4
  · simp [lanesV1d4]
  · simpa [rootsV1d4,rejectedV1d4] using impossibleV1d4

def lanesV1d5 : List (ℕ × ℕ) := []
def wordsV1d5 : List W := [⟨0x31,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x31000,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨0xc40000,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨0x41001,0xf000f,0x22222,0xd000d,0xd222d,0x0,0x0,0x0⟩,⟨0x410010,0xf00,0x55555,0xa00,0x55a55,0x0,0x0,0x0⟩,⟨0x820020,0xf0f0,0x88888,0x7070,0x87878,0x0,0x0,0x0⟩]
def rootsV1d5 : List St := (wordsV1d5.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d5 (s : St) : Bool :=
    !noptF noBonus 0xc71031 0x70021 0xc01010 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d5 : checkNode rawV1 0xc71031 0x70021 0xc01010 0xfffff 0 0 5 lanesV1d5 wordsV1d5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d5 : rootsV1d5.all rejectedV1d5 = true := by decide +kernel
lemma floorV1d5 : SubRefute rawV1 0xc71031 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d5) wordsValidV1d5
  · simp [lanesV1d5]
  · simpa [rootsV1d5,rejectedV1d5] using impossibleV1d5

def lanesV1d6 : List (ℕ × ℕ) := []
def wordsV1d6 : List W := [⟨0x13,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨0x13000,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨0x4c0000,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨0x41001,0xf00f,0x44444,0xb00b,0x4b44b,0x0,0x0,0x0⟩,⟨0x82002,0xf00f0,0x11111,0xe00e0,0xe11e1,0x0,0x0,0x0⟩,⟨0x410010,0xf00,0xaaaaa,0x500,0xaa5aa,0x0,0x0,0x0⟩]
def rootsV1d6 : List St := (wordsV1d6.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d6 (s : St) : Bool :=
    !noptF noBonus 0x4d3013 0xd2001 0x401012 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d6 : checkNode rawV1 0x4d3013 0xd2001 0x401012 0xfffff 0 0 5 lanesV1d6 wordsV1d6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d6 : rootsV1d6.all rejectedV1d6 = true := by decide +kernel
lemma floorV1d6 : SubRefute rawV1 0x4d3013 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d6) wordsValidV1d6
  · simp [lanesV1d6]
  · simpa [rootsV1d6,rejectedV1d6] using impossibleV1d6

def lanesV1d7 : List (ℕ × ℕ) := []
def wordsV1d7 : List W := [⟨0x31000,0x3ff,0x8421,0x3de,0x87de,0x0,0x0,0x0⟩,⟨0xc40000,0x7c00,0x318c6,0x6400,0x364c6,0x0,0x0,0x0⟩,⟨0x31000000,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨0x1041000,0x7c00,0x4a529,0x5800,0x4d929,0x0,0x0,0x0⟩,⟨0x10410000,0xf801f,0x10842,0xe801d,0xe885d,0x0,0x0,0x0⟩,⟨0x20820000,0x3e0,0xa5294,0x160,0xa5174,0x0,0x0,0x0⟩]
def rootsV1d7 : List St := (wordsV1d7.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d7 (s : St) : Bool :=
    !noptF noBonus 0x31c71000 0x10070000 0x21c01000 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d7 : checkNode rawV1 0x31c71000 0x10070000 0x21c01000 0xfffff 0 0 5 lanesV1d7 wordsV1d7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d7 : rootsV1d7.all rejectedV1d7 = true := by decide +kernel
lemma floorV1d7 : SubRefute rawV1 0x31c71000 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d7) wordsValidV1d7
  · simp [lanesV1d7]
  · simpa [rootsV1d7,rejectedV1d7] using impossibleV1d7

def lanesV1d8 : List (ℕ × ℕ) := []
def wordsV1d8 : List W := [⟨0x31,0x3ff,0x8421,0x3de,0x87de,0x0,0x0,0x0⟩,⟨0xc40000,0x7c00,0x318c6,0x6400,0x364c6,0x0,0x0,0x0⟩,⟨0x31000000,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨0x1040001,0x7c1f,0x42108,0x5c17,0x45d17,0x0,0x0,0x0⟩,⟨0x10400010,0xf8000,0x18c63,0xe0000,0xe0c63,0x0,0x0,0x0⟩,⟨0x20800020,0x3e0,0xa5294,0x160,0xa5174,0x0,0x0,0x0⟩]
def rootsV1d8 : List St := (wordsV1d8.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d8 (s : St) : Bool :=
    !noptF noBonus 0x31c40031 0x10040021 0x21c00010 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d8 : checkNode rawV1 0x31c40031 0x10040021 0x21c00010 0xfffff 0 0 5 lanesV1d8 wordsV1d8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d8 : rootsV1d8.all rejectedV1d8 = true := by decide +kernel
lemma floorV1d8 : SubRefute rawV1 0x31c40031 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d8) wordsValidV1d8
  · simp [lanesV1d8]
  · simpa [rootsV1d8,rejectedV1d8] using impossibleV1d8

def lanesV1d9 : List (ℕ × ℕ) := []
def wordsV1d9 : List W := [⟨0x13,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨0x4c0000,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨0x13000000,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨0x1040001,0x3ff,0x42108,0x2f7,0x422f7,0x0,0x0,0x0⟩,⟨0x2080002,0x7c00,0x8c631,0x3800,0x8ba31,0x0,0x0,0x0⟩,⟨0x10400010,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
def rootsV1d9 : List St := (wordsV1d9.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d9 (s : St) : Bool :=
    !noptF noBonus 0x134c0013 0x100c0001 0x3400012 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d9 : checkNode rawV1 0x134c0013 0x100c0001 0x3400012 0xfffff 0 0 5 lanesV1d9 wordsV1d9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d9 : rootsV1d9.all rejectedV1d9 = true := by decide +kernel
lemma floorV1d9 : SubRefute rawV1 0x134c0013 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d9) wordsValidV1d9
  · simp [lanesV1d9]
  · simpa [rootsV1d9,rejectedV1d9] using impossibleV1d9

def lanesV1d10 : List (ℕ × ℕ) := []
def wordsV1d10 : List W := [⟨0x13,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨0x13000,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨0x13000000,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨0x1001001,0x1f,0x6318c,0x13,0x63193,0x0,0x0,0x0⟩,⟨0x2002002,0x3e0,0x8c631,0x1c0,0x8c5d1,0x0,0x0,0x0⟩,⟨0x10010010,0xffc00,0x10842,0xef400,0xef442,0x0,0x0,0x0⟩]
def rootsV1d10 : List St := (wordsV1d10.sublists.filter (okRoot 0xfffff 0 0 5)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d10 (s : St) : Bool :=
    !noptF noBonus 0x13013013 0x10012001 0x3001012 0xfffff 0 5 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d10 : checkNode rawV1 0x13013013 0x10012001 0x3001012 0xfffff 0 0 5 lanesV1d10 wordsV1d10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d10 : rootsV1d10.all rejectedV1d10 = true := by decide +kernel
lemma floorV1d10 : SubRefute rawV1 0x13013013 5 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d10) wordsValidV1d10
  · simp [lanesV1d10]
  · simpa [rootsV1d10,rejectedV1d10] using impossibleV1d10

def lanesV1d11 : List (ℕ × ℕ) := []
def wordsV1d11 : List W := [⟨0x33000,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0x0,0x0,0x0⟩,⟨0xcc0000,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0x0,0x0,0x0⟩,⟨0x33000000,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0x0,0x0,0x0⟩,⟨0x1041000,0xfc0000,0x249249249,0xd80000,0x249d89249,0x0,0x0,0x0⟩,⟨0x2082000,0x3f00003f,0x410410410,0x2f00002f,0x42f41042f,0x0,0x0,0x0⟩,⟨0x10410000,0xfc0000fc0,0x82082082,0xf40000f40,0xf42082f42,0x0,0x0,0x0⟩,⟨0x20820000,0x3f000,0x924924924,0x1b000,0x92491b924,0x0,0x0,0x0⟩]
def rootsV1d11 : List St := (wordsV1d11.sublists.filter (okRoot 0xfffffffff 0 0 6)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV1d11 (s : St) : Bool :=
    !noptF noBonus 0x33cf3000 0x100f2000 0x23c01000 0xfffffffff 0 6 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1d11 : checkNode rawV1 0x33cf3000 0x100f2000 0x23c01000 0xfffffffff 0 0 6 lanesV1d11 wordsV1d11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV1d11 : rootsV1d11.all rejectedV1d11 = true := by decide +kernel
lemma floorV1d11 : SubRefute rawV1 0x33cf3000 6 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1d11) wordsValidV1d11
  · simp [lanesV1d11]
  · simpa [rootsV1d11,rejectedV1d11] using impossibleV1d11

def lanesV1 : List (ℕ × ℕ) := [(835129393, 8), (323825683, 8), (9318435, 6), (323825664, 6), (822284337, 6), (13045809, 6), (5058579, 6), (835129344, 6), (834928689, 6), (323747859, 6), (318844947, 6), (869216256, 7)]
def wordsV1 : List W := [⟨0x33,0xffff,0x181818183030303,0xfcfc,0x18181818303fcfc,0x80000800008000,0x0,0x80000800008000⟩,⟨0x33000,0x7fffff0000,0x202020204040404,0x7dfbfb0000,0x202027dfbfb0404,0x210000000000,0x0,0x210000000000⟩,⟨0xcc0000,0x7fff8000000000,0xc0c0c0c18181818,0x73f38000000000,0xc73f38c18181818,0x4000000100000,0x0,0x4000000100000⟩,⟨0x33000000,0x7f80000000000000,0x7070707060e0e0e0,0xf80000000000000,0xff0707060e0e0e0,0x42000400,0x0,0x42000400⟩,⟨0x1041001,0x7f80000000ff,0x1212121204242424,0x6d80000000db,0x12126d92042424db,0x0,0x0,0x0⟩,⟨0x2082002,0x7f800000ff0000,0x20a0a0a0a1414141,0x5f000000be0000,0x20df20a0a1be4141,0x10802100001,0x0,0x10802100001⟩,⟨0x10410010,0x7f8000007f000000,0x50505050a0a0a0a,0x7a80000075000000,0x7a850505750a0a0a,0x400,0x0,0x400⟩,⟨0x20820020,0x7f8000ff00,0x4848484850909090,0x3780006f00,0x48484837d0906f90,0x4200040008020,0x0,0x4200040008020⟩]
def rootsV1 : List St := (wordsV1.sublists.filter (okRoot 0x7fffffffffffffff 595056260442243600 670600512256200241 9)).map
    (fun ws => ⟨0, 670600512256200241 - sumC ws, ws⟩)
def rejectedV1 (s : St) : Bool :=
    !noptF noBonus 0x33cf3033 0x100f2021 0x23c01012 0x7fffffffffffffff 595056260442243600 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV1 : checkNode rawV1 0x33cf3033 0x100f2021 0x23c01012 0x7fffffffffffffff 595056260442243600 670600512256200241 9 lanesV1 wordsV1 = true := by decide +kernel

def symbolicV1 : List St := rootsV1.flatMap (kidsL noBonus 0x33cf3033 0x7fffffffffffffff 595056260442243600 8)
def wordTapeV1 : List W := [
⟨0x33033,0x7fffffffff,0x383838387070707,0x7c78f8f8f8,0x38383fc78f8f8f8,0x0,0x0,0x0⟩,
⟨0x33,0xffff,0x181818183030303,0xfcfc,0x18181818303fcfc,0x80000800008000,0x0,0x80000800008000⟩,
⟨0xcc0000,0x7fff8000000000,0xc0c0c0c18181818,0x73f38000000000,0xc73f38c18181818,0x4000000100000,0x0,0x4000000100000⟩,
⟨0x1041001,0x7f80000000ff,0x1212121204242424,0x6d80000000db,0x12126d92042424db,0x0,0x0,0x0⟩,
⟨0x2082002,0x7f800000ff0000,0x20a0a0a0a1414141,0x5f000000be0000,0x20df20a0a1be4141,0x10802100001,0x0,0x10802100001⟩,
⟨0x10410010,0x7f8000007f000000,0x50505050a0a0a0a,0x7a80000075000000,0x7a850505750a0a0a,0x400,0x0,0x400⟩,
⟨0x33000,0x7fffff0000,0x202020204040404,0x7dfbfb0000,0x202027dfbfb0404,0x210000000000,0x0,0x210000000000⟩,
⟨0xcc0033,0x7fff800000ffff,0xd8d8d8d9b1b1b1b,0x7272000000e4e4,0xdf2720d9b1be4e4,0x0,0x0,0x0⟩,
⟨0x1041033,0x7f800000ffff,0x1393939387272727,0x6c000000d8d8,0x1393ec138727d8d8,0x0,0x0,0x0⟩,
⟨0x10410033,0x7f8000007f00ffff,0x58585858b0b0b0b,0x7a0000007400f4f4,0x7a058585f40bf4f4,0x0,0x0,0x0⟩,
⟨0xcf3000,0x7fffffffff0000,0xe0e0e0e1c1c1c1c,0x71f1f1e3e30000,0xe71f1f1e3e31c1c,0x0,0x0,0x0⟩,
⟨0x1073001,0x7fffffff00ff,0x1212121204242424,0x6dedfbdb00db,0x12126dedfbdb24db,0x0,0x0,0x0⟩,
⟨0x20b3002,0x7f807fffff0000,0x22a2a2a2a5454545,0x5d005d5aba0000,0x22dd22dd5aba4545,0x10000000000,0x0,0x10000000000⟩,
⟨0x10433010,0x7f80007fffff0000,0x70707070e0e0e0e,0x78800078f1f10000,0x78870778f1f10e0e,0x0,0x0,0x0⟩,
⟨0x1cc1001,0x7fff80000000ff,0x1e1e1e1e1c3c3c3c,0x61e180000000c3,0x1e61e19e1c3c3cc3,0x0,0x0,0x0⟩,
⟨0x10cd0010,0x7fffff807f000000,0xd0d0d0d1a1a1a1a,0x72f2f28065000000,0x72f2f28d651a1a1a,0x0,0x0,0x0⟩,
⟨0x30c3003,0x7fff8000ff00ff,0x32b2b2b2a5656565,0x4d4d00009a009a,0x32cd4d32a59a659a,0x0,0x0,0x0⟩,
⟨0x11451011,0x7f807f807f0000ff,0x171717170e2e2e2e,0x68806880710000d1,0x68976897712e2ed1,0x0,0x0,0x0⟩,
⟨0x12492012,0x7fff80007fff0000,0x25a5a5a5ab4b4b4b,0x5a5a000054b40000,0x5a5a25a5d4b44b4b,0x0,0x0,0x0⟩,
⟨0x33cf3000,0x7fffffffffff0000,0x7e7e7e7e7cfcfcfc,0x181818183030000,0x18181818303fcfc,0x0,0x80000800008000,0x80000800008000⟩,
⟨0x33cc0033,0x7fffff800000ffff,0x7dfdfdfdfbfbfbfb,0x202020000000404,0x202027dfbfb0404,0x0,0x210000000000,0x210000000000⟩,
⟨0x33033033,0x7f80007fffffffff,0x73f3f3f3e7e7e7e7,0xc00000c18181818,0xc73f38c18181818,0x0,0x4000000100000,0x4000000100000⟩,
⟨0x32cb2032,0x7fff807fffffff00,0x6dedededfbdbdbdb,0x1212001204242400,0x12126d92042424db,0x0,0x0,0x0⟩,
⟨0x238e3023,0x7fffff80ffffff,0x7afafafaf5f5f5f5,0x50505000a0a0a,0x7a850505750a0a0a,0x0,0x400,0x400⟩,
⟨0x33000000,0x7f80000000000000,0x7070707060e0e0e0,0xf80000000000000,0xff0707060e0e0e0,0x42000400,0x0,0x42000400⟩,
⟨0x33000033,0x7f8000000000ffff,0x71f1f1f1e3e3e3e3,0xe00000000001c1c,0xe71f1f1e3e31c1c,0x0,0x0,0x0⟩,
⟨0x33033000,0x7f80007fffff0000,0x7272727264e4e4e4,0xd80000d9b1b0000,0xdf2720d9b1be4e4,0x0,0x0,0x0⟩,
⟨0x33041001,0x7f807f80000000ff,0x7272727264e4e4e4,0xd800d800000001b,0xdf20df264e4e41b,0x0,0x0,0x0⟩,
⟨0x33082002,0x7fff800000ff0000,0x70f0f0f0e1e1e1e1,0xf0f0000001e0000,0xf0f70f0e11ee1e1,0x2000000,0x0,0x2000000⟩,
⟨0xcf3033,0x7fffffffffffff,0xf8f8f8f9f1f1f1f,0x70707060e0e0e0,0xff0707060e0e0e0,0x0,0x42000400,0x42000400⟩,
⟨0x33cc0000,0x7fffff8000000000,0x7c7c7c7c78f8f8f8,0x383838000000000,0x38383fc78f8f8f8,0x0,0x0,0x0⟩,
⟨0x33410010,0x7f8000007f000000,0x757575756aeaeaea,0xa80000015000000,0xaf5757515eaeaea,0x400,0x0,0x400⟩,
⟨0x1,0xff,0x0,0xff,0xff,0x80000800008000,0x0,0x80000800008000⟩,
⟨0x1000,0x0,0x202020204040404,0x0,0x202020204040404,0x210000000000,0x0,0x210000000000⟩,
⟨0x40000,0x7f8000000000,0x0,0x7f8000000000,0x7f8000000000,0x4000000100000,0x0,0x4000000100000⟩,
⟨0x1000000,0x0,0x1010101000202020,0x0,0x1010101000202020,0x42000400,0x0,0x42000400⟩,
⟨0x10000000,0x7f80000000000000,0x0,0x7f80000000000000,0x7f80000000000000,0x42000400,0x0,0x42000400⟩,
⟨0x20820020,0x7f8000ff00,0x4848484850909090,0x3780006f00,0x48484837d0906f90,0x4200040008020,0x0,0x4200040008020⟩,
⟨0x2082033,0x7f800000ffffff,0x21a1a1a1a3434343,0x5e000000bcbcbc,0x21de21a1a3bcbcbc,0x800000000,0x0,0x800000000⟩,
⟨0x20833020,0x7fffffff00,0x4a4a4a4a54949494,0x35ab6b6b00,0x4a4a4a35ab6b6b94,0x200000000000,0x0,0x200000000000⟩,
⟨0x20ce0020,0x7fffff8000ff00,0x4c4c4c4c58989898,0x33b3b380006700,0x4c33b3b3d8986798,0x4000000000000,0x0,0x4000000000000⟩,
⟨0x21861021,0x7fff8000ffff,0x5a5a5a5a54b4b4b4,0x25a580004b4b,0x5a5a25a5d4b44b4b,0x0,0x0,0x0⟩,
⟨0x30c30030,0x7f80007fff00ff00,0x4d4d4d4d5a9a9a9a,0x32800032a5006500,0x32cd4d32a59a659a,0x0,0x0,0x0⟩,
⟨0x33820020,0x7f80007f8000ff00,0x7878787870f0f0f0,0x780000780000f00,0x7f87807f0f00ff0,0x40000000,0x0,0x40000000⟩,
⟨0x20820033,0x7f8000ffff,0x49c9c9c9d3939393,0x3600006c6c,0x49c9c9b653936c6c,0x8000,0x0,0x8000⟩,
⟨0x2cc2002,0x7fff8000ff0000,0x2cacacacb9595959,0x53530000a60000,0x2cd3532cb9a65959,0x100000,0x0,0x100000⟩,
⟨0x10,0x0,0x101010102020202,0x0,0x101010102020202,0x80000800008400,0x0,0x80000800008400⟩,
⟨0x10000,0x7f000000,0x0,0x7f000000,0x7f000000,0x210000000400,0x0,0x210000000400⟩,
⟨0x400000,0x0,0x404040408080808,0x0,0x404040408080808,0x4000000100400,0x0,0x4000000100400⟩
]
def decodeTapeV1 (xs : List (ℕ × ℕ × List ℕ)) : List St :=
  xs.map (fun r => ⟨r.1,r.2.1,r.2.2.map (fun i => wordTapeV1.getD i ⟨0,0,0,0,0,0,0,0⟩)⟩)
def shardV1_0 : List St := decodeTapeV1 [(208947,597379531801152048,[0, 1, 2, 3, 4, 5]), (208947,633372079296170544,[0, 6, 2, 3, 4, 5]), (208947,597343247917435440,[0, 1, 6, 2, 3, 4, 5]), (13369395,597379531801152048,[7, 1, 6, 3, 4, 5]), (13369395,632282463271995952,[7, 2, 6, 3, 4, 5]), (13369395,596253631893260848,[7, 1, 2, 6, 3, 4, 5]), (17043507,597379531801152048,[8, 1, 6, 2, 4, 5]), (17043507,597379531801152048,[8, 1, 3, 6, 2, 4, 5]), (272695347,597379531801151024,[9, 1, 5, 6, 2, 3, 4]), (13578240,633372079296170544,[10, 6, 1, 3, 4, 5])]
def shardV1_10 : List St := decodeTapeV1 [(13578240,632282463271995952,[10, 2, 1, 3, 4, 5]), (13578240,632246179388279344,[10, 6, 2, 1, 3, 4, 5]), (17248257,633408363179887152,[11, 3, 1, 2, 4, 5]), (17248257,633372079296170544,[11, 6, 3, 1, 2, 4, 5]), (34287618,633372079296170544,[12, 6, 1, 2, 3, 5]), (272838672,633408363179887152,[13, 1, 2, 3, 4]), (272838672,633372079296170544,[13, 6, 1, 2, 3, 4]), (272838672,633408363179886128,[13, 5, 1, 2, 3, 4]), (272838672,633372079296169520,[13, 6, 5, 1, 2, 3, 4]), (30150657,632282463271995952,[14, 2, 3, 1, 6, 4, 5])]
def shardV1_20 : List St := decodeTapeV1 [(281870352,632282463271995952,[15, 2, 1, 6, 3, 4]), (281870352,632282463271994928,[15, 2, 5, 1, 6, 3, 4]), (51130371,633408363179887152,[16, 3, 1, 6, 2, 5]), (289738769,633408363179887152,[17, 3, 1, 6, 2, 4]), (289738769,633408363179886128,[17, 5, 1, 6, 2, 4]), (289738769,633408363179886128,[17, 3, 5, 1, 6, 2, 4]), (306782226,633408363179886128,[18, 5, 1, 6, 2, 3]), (869216256,597379531801152048,[19, 6, 2, 3, 4, 5]), (869007411,633372079296170544,[20, 1, 2, 3, 4, 5]), (855846963,632282463271995952,[21, 1, 6, 3, 4, 5])]
def shardV1_30 : List St := decodeTapeV1 [(852172850,633408363179887152,[22, 1, 6, 2, 4, 5]), (852172850,633408363179887152,[22, 3, 1, 6, 2, 4, 5]), (596520995,633408363179886128,[23, 1, 6, 2, 3, 4]), (596520995,633408363179885104,[23, 5, 1, 6, 2, 3, 4]), (208947,598505430601745968,[0, 1, 24, 3, 4, 5]), (208947,634497978096764464,[0, 6, 24, 3, 4, 5]), (208947,598469146718029360,[0, 1, 6, 24, 3, 4, 5]), (855638067,598505430601745968,[25, 1, 6, 3, 4, 5]), (855638067,634534260873183792,[25, 24, 6, 3, 4, 5]), (855638067,598505429494448688,[25, 1, 24, 6, 3, 4, 5])]
def shardV1_40 : List St := decodeTapeV1 [(17043507,634534261980481072,[8, 6, 24, 4, 5]), (17043507,598505430601745968,[8, 1, 6, 24, 4, 5]), (17043507,634534261980481072,[8, 3, 6, 24, 4, 5]), (17043507,598505430601745968,[8, 1, 3, 6, 24, 4, 5]), (272695347,634534261980480048,[9, 5, 6, 24, 3, 4]), (272695347,598505430601744944,[9, 1, 5, 6, 24, 3, 4]), (855846912,634497978096764464,[26, 6, 1, 3, 4, 5]), (855846912,634534260873183792,[26, 24, 1, 3, 4, 5]), (855846912,634497976989467184,[26, 6, 24, 1, 3, 4, 5]), (17248257,634497978096764464,[11, 6, 3, 1, 24, 4, 5])]
def shardV1_50 : List St := decodeTapeV1 [(34287618,634534261980481072,[12, 1, 24, 3, 5]), (34287618,634497978096764464,[12, 6, 1, 24, 3, 5]), (272838672,634497978096764464,[13, 6, 1, 24, 3, 4]), (272838672,634497978096763440,[13, 6, 5, 1, 24, 3, 4]), (855904257,634534260873183792,[27, 24, 1, 6, 4, 5]), (855904257,634534260873183792,[27, 24, 3, 1, 6, 4, 5]), (856170498,634534260873183792,[28, 24, 1, 6, 3, 5]), (51130371,634534261980481072,[16, 3, 1, 6, 24, 5]), (289738769,634534261980481072,[17, 3, 1, 6, 24, 4]), (289738769,634534261980480048,[17, 5, 1, 6, 24, 4])]
def shardV1_60 : List St := decodeTapeV1 [(289738769,634534261980480048,[17, 3, 5, 1, 6, 24, 4]), (306782226,634534261980480048,[18, 5, 1, 6, 24, 3]), (869216256,598505430601745968,[19, 6, 24, 3, 4, 5]), (869007411,634497978096764464,[20, 1, 24, 3, 4, 5]), (13578291,634534260873183792,[29, 1, 6, 3, 4, 5]), (852172850,634534261980481072,[22, 1, 6, 24, 4, 5]), (852172850,634534261980481072,[22, 3, 1, 6, 24, 4, 5]), (596520995,634534261980480048,[23, 1, 6, 24, 3, 4]), (13369395,597415814577571376,[7, 1, 24, 3, 4, 5]), (13369395,632318746048415280,[7, 2, 24, 3, 4, 5])]
def shardV1_70 : List St := decodeTapeV1 [(13369395,596289914669680176,[7, 1, 2, 24, 3, 4, 5]), (855638067,597415814577571376,[25, 1, 2, 3, 4, 5]), (855638067,633444644849009200,[25, 24, 2, 3, 4, 5]), (855638067,597415813470274096,[25, 1, 24, 2, 3, 4, 5]), (17043507,597415814577571376,[8, 1, 2, 24, 4, 5]), (17043507,597415814577571376,[8, 1, 3, 2, 24, 4, 5]), (272695347,597415814577570352,[9, 1, 5, 2, 24, 3, 4]), (869007360,632318746048415280,[30, 2, 1, 3, 4, 5]), (869007360,633444644849009200,[30, 24, 1, 3, 4, 5]), (869007360,632318744941118000,[30, 2, 24, 1, 3, 4, 5])]
def shardV1_80 : List St := decodeTapeV1 [(30150657,632318746048415280,[14, 2, 3, 1, 24, 4, 5]), (281870352,632318746048415280,[15, 2, 1, 24, 3, 4]), (281870352,632318746048414256,[15, 2, 5, 1, 24, 3, 4]), (855904257,633444645956306480,[27, 1, 2, 4, 5]), (855904257,633444644849009200,[27, 24, 1, 2, 4, 5]), (855904257,633444645956306480,[27, 3, 1, 2, 4, 5]), (855904257,633444644849009200,[27, 24, 3, 1, 2, 4, 5]), (856170498,633444644849009200,[28, 24, 1, 2, 3, 5]), (859897872,633444645956305456,[31, 5, 1, 2, 3, 4]), (51130371,633444645956306480,[16, 3, 1, 2, 24, 5])]
def shardV1_90 : List St := decodeTapeV1 [(289738769,633444645956306480,[17, 3, 1, 2, 24, 4]), (289738769,633444645956305456,[17, 5, 1, 2, 24, 4]), (289738769,633444645956305456,[17, 3, 5, 1, 2, 24, 4]), (306782226,633444645956305456,[18, 5, 1, 2, 24, 3]), (869216256,597415814577571376,[19, 2, 24, 3, 4, 5]), (855846963,632318746048415280,[21, 1, 24, 3, 4, 5]), (13578291,633444644849009200,[29, 1, 2, 3, 4, 5]), (852172850,633444645956306480,[22, 1, 2, 24, 4, 5]), (852172850,633444645956306480,[22, 3, 1, 2, 24, 4, 5]), (596520995,633444645956305456,[23, 1, 2, 24, 3, 4])]
def shardV1_100 : List St := decodeTapeV1 [(13578240,669400909567608368,[10, 6, 24, 3, 4, 5]), (13578240,668311293543433776,[10, 2, 24, 3, 4, 5]), (13578240,668275009659717168,[10, 6, 2, 24, 3, 4, 5]), (855846912,669400909567608368,[26, 6, 2, 3, 4, 5]), (855846912,669437192344027696,[26, 24, 2, 3, 4, 5]), (855846912,669400908460311088,[26, 6, 24, 2, 3, 4, 5]), (17248257,669400909567608368,[11, 6, 3, 2, 24, 4, 5]), (34287618,669400909567608368,[12, 6, 2, 24, 3, 5]), (272838672,669400909567608368,[13, 6, 2, 24, 3, 4]), (272838672,669400909567607344,[13, 6, 5, 2, 24, 3, 4])]
def shardV1_110 : List St := decodeTapeV1 [(869007360,668311293543433776,[30, 2, 6, 3, 4, 5]), (869007360,669437192344027696,[30, 24, 6, 3, 4, 5]), (869007360,668311292436136496,[30, 2, 24, 6, 3, 4, 5]), (30150657,669437193451324976,[14, 3, 6, 24, 4, 5]), (30150657,668311293543433776,[14, 2, 3, 6, 24, 4, 5]), (281870352,669437193451324976,[15, 6, 24, 3, 4]), (281870352,668311293543433776,[15, 2, 6, 24, 3, 4]), (281870352,669437193451323952,[15, 5, 6, 24, 3, 4]), (281870352,668311293543432752,[15, 2, 5, 6, 24, 3, 4]), (855904257,669437192344027696,[27, 24, 6, 2, 4, 5])]
def shardV1_120 : List St := decodeTapeV1 [(855904257,669437192344027696,[27, 24, 3, 6, 2, 4, 5]), (856170498,669437193451324976,[28, 6, 2, 3, 5]), (856170498,669437192344027696,[28, 24, 6, 2, 3, 5]), (51130371,669437193451324976,[16, 3, 6, 2, 24, 5]), (289738769,669437193451324976,[17, 3, 6, 2, 24, 4]), (289738769,669437193451323952,[17, 5, 6, 2, 24, 4]), (289738769,669437193451323952,[17, 3, 5, 6, 2, 24, 4]), (306782226,669437193451323952,[18, 5, 6, 2, 24, 3]), (869007411,669400909567608368,[20, 2, 24, 3, 4, 5]), (855846963,668311293543433776,[21, 6, 24, 3, 4, 5])]
def shardV1_130 : List St := decodeTapeV1 [(13578291,669437192344027696,[29, 6, 2, 3, 4, 5]), (852172850,669437193451324976,[22, 6, 2, 24, 4, 5]), (852172850,669437193451324976,[22, 3, 6, 2, 24, 4, 5]), (596520995,669437193451323952,[23, 6, 2, 24, 3, 4]), (208947,597379530693854768,[0, 1, 2, 24, 3, 4, 5]), (208947,633372078188873264,[0, 6, 2, 24, 3, 4, 5]), (13369395,597379530693854768,[7, 1, 6, 24, 3, 4, 5]), (13369395,632282462164698672,[7, 2, 6, 24, 3, 4, 5]), (855638067,597379530693854768,[25, 1, 6, 2, 3, 4, 5]), (855638067,633408360965292592,[25, 24, 6, 2, 3, 4, 5])]
def shardV1_140 : List St := decodeTapeV1 [(1,597379530693854768,[32, 3, 6, 2, 24, 4, 5]), (17043507,633408362072589872,[8, 6, 2, 24, 4, 5]), (17043507,597379530693854768,[8, 1, 6, 2, 24, 4, 5]), (17043507,633408362072589872,[8, 3, 6, 2, 24, 4, 5]), (272695347,633408362072588848,[9, 5, 6, 2, 24, 3, 4]), (13578240,633372078188873264,[10, 6, 1, 24, 3, 4, 5]), (13578240,632282462164698672,[10, 2, 1, 24, 3, 4, 5]), (855846912,633372078188873264,[26, 6, 1, 2, 3, 4, 5]), (855846912,633408360965292592,[26, 24, 1, 2, 3, 4, 5]), (4096,633372078188873264,[33, 3, 1, 2, 24, 4, 5])]
def shardV1_150 : List St := decodeTapeV1 [(17248257,633408362072589872,[11, 3, 1, 2, 24, 4, 5]), (34287618,633408362072589872,[12, 1, 2, 24, 3, 5]), (34287618,633372078188873264,[12, 6, 1, 2, 24, 3, 5]), (272838672,633408362072589872,[13, 1, 2, 24, 3, 4]), (272838672,633372078188873264,[13, 6, 1, 2, 24, 3, 4]), (272838672,633408362072588848,[13, 5, 1, 2, 24, 3, 4]), (869007360,632282462164698672,[30, 2, 1, 6, 3, 4, 5]), (869007360,633408360965292592,[30, 24, 1, 6, 3, 4, 5]), (262144,632282462164698672,[34, 3, 1, 6, 24, 4, 5]), (30150657,633408362072589872,[14, 3, 1, 6, 24, 4, 5])]
def shardV1_160 : List St := decodeTapeV1 [(281870352,633408362072589872,[15, 1, 6, 24, 3, 4]), (281870352,632282462164698672,[15, 2, 1, 6, 24, 3, 4]), (281870352,633408362072588848,[15, 5, 1, 6, 24, 3, 4]), (16777216,633408360965292592,[35, 3, 1, 6, 2, 4, 5]), (855904257,633408362072589872,[27, 1, 6, 2, 4, 5]), (855904257,633408360965292592,[27, 24, 1, 6, 2, 4, 5]), (855904257,633408362072589872,[27, 3, 1, 6, 2, 4, 5]), (856170498,633408362072589872,[28, 1, 6, 2, 3, 5]), (856170498,633408360965292592,[28, 24, 1, 6, 2, 3, 5]), (268435456,633408360965292592,[36, 5, 1, 6, 2, 3, 4])]
def shardV1_170 : List St := decodeTapeV1 [(859897872,633408362072588848,[31, 5, 1, 6, 2, 3, 4]), (51130371,633408362072589872,[16, 3, 1, 6, 2, 24, 5]), (289738769,633408362072589872,[17, 3, 1, 6, 2, 24, 4]), (289738769,633408362072588848,[17, 5, 1, 6, 2, 24, 4]), (306782226,633408362072588848,[18, 5, 1, 6, 2, 24, 3]), (869216256,597379530693854768,[19, 6, 2, 24, 3, 4, 5]), (869007411,633372078188873264,[20, 1, 2, 24, 3, 4, 5]), (855846963,632282462164698672,[21, 1, 6, 24, 3, 4, 5]), (13578291,633408360965292592,[29, 1, 6, 2, 3, 4, 5]), (852172850,633408362072589872,[22, 1, 6, 2, 24, 4, 5])]
def shardV1_180 : List St := decodeTapeV1 [(596520995,633408362072588848,[23, 1, 6, 2, 24, 3, 4]), (208947,596218446448446992,[0, 1, 2, 3, 4, 37]), (208947,632210993943465488,[0, 6, 2, 3, 4, 37]), (208947,596182162564730384,[0, 1, 6, 2, 3, 4, 37]), (13369395,596218446448446992,[7, 1, 6, 3, 4, 37]), (13369395,631121377919290896,[7, 2, 6, 3, 4, 37]), (13369395,595092546540555792,[7, 1, 2, 6, 3, 4, 37]), (17043507,596218446448446992,[8, 1, 3, 6, 2, 4, 37]), (34086963,632247277827182096,[38, 6, 2, 3, 37]), (34086963,596218446448446992,[38, 1, 6, 2, 3, 37])]
def shardV1_190 : List St := decodeTapeV1 [(13578240,632210993943465488,[10, 6, 1, 3, 4, 37]), (13578240,631121377919290896,[10, 2, 1, 3, 4, 37]), (13578240,631085094035574288,[10, 6, 2, 1, 3, 4, 37]), (17248257,632247277827182096,[11, 3, 1, 2, 4, 37]), (17248257,632210993943465488,[11, 6, 3, 1, 2, 4, 37]), (34287618,632210993943465488,[12, 6, 1, 2, 3, 37]), (545468448,632210993943465488,[39, 6, 1, 2, 3, 4]), (30150657,631121377919290896,[14, 2, 3, 1, 6, 4, 37]), (550371360,632247277827182096,[40, 1, 6, 3, 4]), (550371360,631121377919290896,[40, 2, 1, 6, 3, 4])]
def shardV1_200 : List St := decodeTapeV1 [(51130371,632247277827182096,[16, 3, 1, 6, 2, 37]), (562434081,632247277827182096,[41, 3, 1, 6, 2, 4]), (869216256,596218446448446992,[19, 6, 2, 3, 4, 37]), (869007411,632210993943465488,[20, 1, 2, 3, 4, 37]), (855846963,631121377919290896,[21, 1, 6, 3, 4, 37]), (852172850,632247277827182096,[22, 1, 6, 2, 4, 37]), (852172850,632247277827182096,[22, 3, 1, 6, 2, 4, 37]), (208947,597344345249040912,[0, 1, 24, 3, 4, 37]), (208947,633336892744059408,[0, 6, 24, 3, 4, 37]), (208947,597308061365324304,[0, 1, 6, 24, 3, 4, 37])]
def shardV1_210 : List St := decodeTapeV1 [(855638067,597344345249040912,[25, 1, 6, 3, 4, 37]), (855638067,633373175520478736,[25, 24, 6, 3, 4, 37]), (855638067,597344344141743632,[25, 1, 24, 6, 3, 4, 37]), (17043507,633373176627776016,[8, 3, 6, 24, 4, 37]), (17043507,597344345249040912,[8, 1, 3, 6, 24, 4, 37]), (34086963,597344345249040912,[38, 1, 6, 24, 3, 37]), (855846912,633336892744059408,[26, 6, 1, 3, 4, 37]), (855846912,633373175520478736,[26, 24, 1, 3, 4, 37]), (855846912,633336891636762128,[26, 6, 24, 1, 3, 4, 37]), (17248257,633336892744059408,[11, 6, 3, 1, 24, 4, 37])]
def shardV1_220 : List St := decodeTapeV1 [(34287618,633373176627776016,[12, 1, 24, 3, 37]), (34287618,633336892744059408,[12, 6, 1, 24, 3, 37]), (545468448,633336892744059408,[39, 6, 1, 24, 3, 4]), (855904257,633373175520478736,[27, 24, 3, 1, 6, 4, 37]), (51130371,633373176627776016,[16, 3, 1, 6, 24, 37]), (562434081,633373176627776016,[41, 3, 1, 6, 24, 4]), (869216256,597344345249040912,[19, 6, 24, 3, 4, 37]), (869007411,633336892744059408,[20, 1, 24, 3, 4, 37]), (13578291,633373175520478736,[29, 1, 6, 3, 4, 37]), (852172850,633373176627776016,[22, 1, 6, 24, 4, 37])]
def shardV1_230 : List St := decodeTapeV1 [(852172850,633373176627776016,[22, 3, 1, 6, 24, 4, 37]), (13369395,596254729224866320,[7, 1, 24, 3, 4, 37]), (13369395,631157660695710224,[7, 2, 24, 3, 4, 37]), (13369395,595128829316975120,[7, 1, 2, 24, 3, 4, 37]), (855638067,596254729224866320,[25, 1, 2, 3, 4, 37]), (855638067,632283559496304144,[25, 24, 2, 3, 4, 37]), (855638067,596254728117569040,[25, 1, 24, 2, 3, 4, 37]), (17043507,596254729224866320,[8, 1, 3, 2, 24, 4, 37]), (34086963,596254729224866320,[38, 1, 2, 24, 3, 37]), (869007360,631157660695710224,[30, 2, 1, 3, 4, 37])]
def shardV1_240 : List St := decodeTapeV1 [(869007360,632283559496304144,[30, 24, 1, 3, 4, 37]), (869007360,631157659588412944,[30, 2, 24, 1, 3, 4, 37]), (30150657,631157660695710224,[14, 2, 3, 1, 24, 4, 37]), (550371360,631157660695710224,[40, 2, 1, 24, 3, 4]), (855904257,632283560603601424,[27, 3, 1, 2, 4, 37]), (855904257,632283559496304144,[27, 24, 3, 1, 2, 4, 37]), (51130371,632283560603601424,[16, 3, 1, 2, 24, 37]), (562434081,632283560603601424,[41, 3, 1, 2, 24, 4]), (869216256,596254729224866320,[19, 2, 24, 3, 4, 37]), (855846963,631157660695710224,[21, 1, 24, 3, 4, 37])]
def shardV1_250 : List St := decodeTapeV1 [(13578291,632283559496304144,[29, 1, 2, 3, 4, 37]), (852172850,632283560603601424,[22, 1, 2, 24, 4, 37]), (852172850,632283560603601424,[22, 3, 1, 2, 24, 4, 37]), (13578240,668239824214903312,[10, 6, 24, 3, 4, 37]), (13578240,667150208190728720,[10, 2, 24, 3, 4, 37]), (13578240,667113924307012112,[10, 6, 2, 24, 3, 4, 37]), (855846912,668239824214903312,[26, 6, 2, 3, 4, 37]), (855846912,668276106991322640,[26, 24, 2, 3, 4, 37]), (855846912,668239823107606032,[26, 6, 24, 2, 3, 4, 37]), (17248257,668239824214903312,[11, 6, 3, 2, 24, 4, 37])]
def shardV1_260 : List St := decodeTapeV1 [(34287618,668239824214903312,[12, 6, 2, 24, 3, 37]), (545468448,668276108098619920,[39, 2, 24, 3, 4]), (545468448,668239824214903312,[39, 6, 2, 24, 3, 4]), (869007360,667150208190728720,[30, 2, 6, 3, 4, 37]), (869007360,668276106991322640,[30, 24, 6, 3, 4, 37]), (869007360,667150207083431440,[30, 2, 24, 6, 3, 4, 37]), (30150657,668276108098619920,[14, 3, 6, 24, 4, 37]), (30150657,667150208190728720,[14, 2, 3, 6, 24, 4, 37]), (550371360,667150208190728720,[40, 2, 6, 24, 3, 4]), (855904257,668276106991322640,[27, 24, 3, 6, 2, 4, 37])]
def shardV1_270 : List St := decodeTapeV1 [(51130371,668276108098619920,[16, 3, 6, 2, 24, 37]), (562434081,668276108098619920,[41, 3, 6, 2, 24, 4]), (869007411,668239824214903312,[20, 2, 24, 3, 4, 37]), (855846963,667150208190728720,[21, 6, 24, 3, 4, 37]), (13578291,668276106991322640,[29, 6, 2, 3, 4, 37]), (852172850,668276108098619920,[22, 6, 2, 24, 4, 37]), (852172850,668276108098619920,[22, 3, 6, 2, 24, 4, 37]), (208947,596218445341149712,[0, 1, 2, 24, 3, 4, 37]), (208947,632210992836168208,[0, 6, 2, 24, 3, 4, 37]), (13369395,596218445341149712,[7, 1, 6, 24, 3, 4, 37])]
def shardV1_280 : List St := decodeTapeV1 [(13369395,631121376811993616,[7, 2, 6, 24, 3, 4, 37]), (855638067,596218445341149712,[25, 1, 6, 2, 3, 4, 37]), (855638067,632247275612587536,[25, 24, 6, 2, 3, 4, 37]), (1,596218445341149712,[32, 3, 6, 2, 24, 4, 37]), (17043507,632247276719884816,[8, 3, 6, 2, 24, 4, 37]), (34086963,632247276719884816,[38, 6, 2, 24, 3, 37]), (34086963,596218445341149712,[38, 1, 6, 2, 24, 3, 37]), (13578240,632210992836168208,[10, 6, 1, 24, 3, 4, 37]), (13578240,631121376811993616,[10, 2, 1, 24, 3, 4, 37]), (855846912,632210992836168208,[26, 6, 1, 2, 3, 4, 37])]
def shardV1_290 : List St := decodeTapeV1 [(855846912,632247275612587536,[26, 24, 1, 2, 3, 4, 37]), (4096,632210992836168208,[33, 3, 1, 2, 24, 4, 37]), (17248257,632247276719884816,[11, 3, 1, 2, 24, 4, 37]), (34287618,632247276719884816,[12, 1, 2, 24, 3, 37]), (34287618,632210992836168208,[12, 6, 1, 2, 24, 3, 37]), (545468448,632247276719884816,[39, 1, 2, 24, 3, 4]), (545468448,632210992836168208,[39, 6, 1, 2, 24, 3, 4]), (869007360,631121376811993616,[30, 2, 1, 6, 3, 4, 37]), (869007360,632247275612587536,[30, 24, 1, 6, 3, 4, 37]), (262144,631121376811993616,[34, 3, 1, 6, 24, 4, 37])]
def shardV1_300 : List St := decodeTapeV1 [(30150657,632247276719884816,[14, 3, 1, 6, 24, 4, 37]), (550371360,632247276719884816,[40, 1, 6, 24, 3, 4]), (550371360,631121376811993616,[40, 2, 1, 6, 24, 3, 4]), (16777216,632247275612587536,[35, 3, 1, 6, 2, 4, 37]), (855904257,632247276719884816,[27, 3, 1, 6, 2, 4, 37]), (51130371,632247276719884816,[16, 3, 1, 6, 2, 24, 37]), (562434081,632247276719884816,[41, 3, 1, 6, 2, 24, 4]), (869216256,596218445341149712,[19, 6, 2, 24, 3, 4, 37]), (869007411,632210992836168208,[20, 1, 2, 24, 3, 4, 37]), (855846963,631121376811993616,[21, 1, 6, 24, 3, 4, 37])]
def shardV1_310 : List St := decodeTapeV1 [(13578291,632247275612587536,[29, 1, 6, 2, 3, 4, 37]), (852172850,632247276719884816,[22, 1, 6, 2, 24, 4, 37]), (208947,596219580354415121,[0, 1, 2, 3, 5, 37]), (208947,632212127849433617,[0, 6, 2, 3, 5, 37]), (208947,596183296470698513,[0, 1, 6, 2, 3, 5, 37]), (13369395,596219580354415121,[7, 1, 6, 3, 5, 37]), (13369395,631122511825259025,[7, 2, 6, 3, 5, 37]), (13369395,595093680446523921,[7, 1, 2, 6, 3, 5, 37]), (17043507,596219580354415121,[8, 1, 3, 6, 2, 5, 37]), (272695347,596219580354415121,[9, 1, 6, 2, 3, 37])]
def shardV1_320 : List St := decodeTapeV1 [(272695347,596219580354414097,[9, 1, 5, 6, 2, 3, 37]), (13578240,632212127849433617,[10, 6, 1, 3, 5, 37]), (13578240,631122511825259025,[10, 2, 1, 3, 5, 37]), (13578240,631086227941542417,[10, 6, 2, 1, 3, 5, 37]), (17248257,632248411733150225,[11, 3, 1, 2, 5, 37]), (17248257,632212127849433617,[11, 6, 3, 1, 2, 5, 37]), (272838672,632248411733150225,[13, 1, 2, 3, 37]), (272838672,632212127849433617,[13, 6, 1, 2, 3, 37]), (272838672,632248411733149201,[13, 5, 1, 2, 3, 37]), (272838672,632212127849432593,[13, 6, 5, 1, 2, 3, 37])]
def shardV1_330 : List St := decodeTapeV1 [(545468448,632212127849433617,[39, 6, 1, 2, 3, 5]), (30150657,631122511825259025,[14, 2, 1, 6, 5, 37]), (30150657,631122511825259025,[14, 2, 3, 1, 6, 5, 37]), (281870352,631122511825258001,[15, 2, 5, 1, 6, 3, 37]), (289738769,632248411733150225,[17, 3, 1, 6, 2, 37]), (289738769,632248411733149201,[17, 5, 1, 6, 2, 37]), (289738769,632248411733149201,[17, 3, 5, 1, 6, 2, 37]), (562434081,632248411733150225,[41, 3, 1, 6, 2, 5]), (818085936,632248411733149201,[42, 5, 1, 6, 2, 3]), (869216256,596219580354415121,[19, 6, 2, 3, 5, 37])]
def shardV1_340 : List St := decodeTapeV1 [(869007411,632212127849433617,[20, 1, 2, 3, 5, 37]), (855846963,631122511825259025,[21, 1, 6, 3, 5, 37]), (852172850,632248411733150225,[22, 1, 6, 2, 5, 37]), (852172850,632248411733150225,[22, 3, 1, 6, 2, 5, 37]), (596520995,632248411733149201,[23, 1, 6, 2, 3, 37]), (596520995,632248411733148177,[23, 5, 1, 6, 2, 3, 37]), (208947,597345479155009041,[0, 1, 24, 3, 5, 37]), (208947,633338026650027537,[0, 6, 24, 3, 5, 37]), (208947,597309195271292433,[0, 1, 6, 24, 3, 5, 37]), (855638067,597345479155009041,[25, 1, 6, 3, 5, 37])]
def shardV1_350 : List St := decodeTapeV1 [(855638067,633374309426446865,[25, 24, 6, 3, 5, 37]), (855638067,597345478047711761,[25, 1, 24, 6, 3, 5, 37]), (17043507,633374310533744145,[8, 3, 6, 24, 5, 37]), (17043507,597345479155009041,[8, 1, 3, 6, 24, 5, 37]), (272695347,633374310533744145,[9, 6, 24, 3, 37]), (272695347,597345479155009041,[9, 1, 6, 24, 3, 37]), (272695347,633374310533743121,[9, 5, 6, 24, 3, 37]), (272695347,597345479155008017,[9, 1, 5, 6, 24, 3, 37]), (855846912,633338026650027537,[26, 6, 1, 3, 5, 37]), (855846912,633374309426446865,[26, 24, 1, 3, 5, 37])]
def shardV1_360 : List St := decodeTapeV1 [(855846912,633338025542730257,[26, 6, 24, 1, 3, 5, 37]), (17248257,633338026650027537,[11, 6, 3, 1, 24, 5, 37]), (272838672,633338026650027537,[13, 6, 1, 24, 3, 37]), (272838672,633338026650026513,[13, 6, 5, 1, 24, 3, 37]), (545468448,633338026650027537,[39, 6, 1, 24, 3, 5]), (855904257,633374309426446865,[27, 24, 1, 6, 5, 37]), (855904257,633374309426446865,[27, 24, 3, 1, 6, 5, 37]), (864157728,633374310533744145,[43, 1, 6, 3, 5]), (864157728,633374309426446865,[43, 24, 1, 6, 3, 5]), (289738769,633374310533744145,[17, 3, 1, 6, 24, 37])]
def shardV1_370 : List St := decodeTapeV1 [(289738769,633374310533743121,[17, 5, 1, 6, 24, 37]), (289738769,633374310533743121,[17, 3, 5, 1, 6, 24, 37]), (562434081,633374310533744145,[41, 3, 1, 6, 24, 5]), (818085936,633374310533743121,[42, 5, 1, 6, 24, 3]), (869216256,597345479155009041,[19, 6, 24, 3, 5, 37]), (869007411,633338026650027537,[20, 1, 24, 3, 5, 37]), (13578291,633374309426446865,[29, 1, 6, 3, 5, 37]), (852172850,633374310533744145,[22, 1, 6, 24, 5, 37]), (852172850,633374310533744145,[22, 3, 1, 6, 24, 5, 37]), (596520995,633374310533743121,[23, 1, 6, 24, 3, 37])]
def shardV1_380 : List St := decodeTapeV1 [(13369395,596255863130834449,[7, 1, 24, 3, 5, 37]), (13369395,631158794601678353,[7, 2, 24, 3, 5, 37]), (13369395,595129963222943249,[7, 1, 2, 24, 3, 5, 37]), (855638067,596255863130834449,[25, 1, 2, 3, 5, 37]), (855638067,632284693402272273,[25, 24, 2, 3, 5, 37]), (855638067,596255862023537169,[25, 1, 24, 2, 3, 5, 37]), (17043507,596255863130834449,[8, 1, 3, 2, 24, 5, 37]), (272695347,596255863130834449,[9, 1, 2, 24, 3, 37]), (272695347,596255863130833425,[9, 1, 5, 2, 24, 3, 37]), (869007360,631158794601678353,[30, 2, 1, 3, 5, 37])]
def shardV1_390 : List St := decodeTapeV1 [(869007360,632284693402272273,[30, 24, 1, 3, 5, 37]), (869007360,631158793494381073,[30, 2, 24, 1, 3, 5, 37]), (30150657,631158794601678353,[14, 2, 1, 24, 5, 37]), (30150657,631158794601678353,[14, 2, 3, 1, 24, 5, 37]), (281870352,631158794601677329,[15, 2, 5, 1, 24, 3, 37]), (855904257,632284694509569553,[27, 1, 2, 5, 37]), (855904257,632284693402272273,[27, 24, 1, 2, 5, 37]), (855904257,632284694509569553,[27, 3, 1, 2, 5, 37]), (855904257,632284693402272273,[27, 24, 3, 1, 2, 5, 37]), (859897872,632284694509568529,[31, 5, 1, 2, 3, 37])]
def shardV1_400 : List St := decodeTapeV1 [(864157728,632284693402272273,[43, 24, 1, 2, 3, 5]), (289738769,632284694509569553,[17, 3, 1, 2, 24, 37]), (289738769,632284694509568529,[17, 5, 1, 2, 24, 37]), (289738769,632284694509568529,[17, 3, 5, 1, 2, 24, 37]), (562434081,632284694509569553,[41, 3, 1, 2, 24, 5]), (818085936,632284694509568529,[42, 5, 1, 2, 24, 3]), (869216256,596255863130834449,[19, 2, 24, 3, 5, 37]), (855846963,631158794601678353,[21, 1, 24, 3, 5, 37]), (13578291,632284693402272273,[29, 1, 2, 3, 5, 37]), (852172850,632284694509569553,[22, 1, 2, 24, 5, 37])]
def shardV1_410 : List St := decodeTapeV1 [(852172850,632284694509569553,[22, 3, 1, 2, 24, 5, 37]), (596520995,632284694509568529,[23, 1, 2, 24, 3, 37]), (13578240,668240958120871441,[10, 6, 24, 3, 5, 37]), (13578240,667151342096696849,[10, 2, 24, 3, 5, 37]), (13578240,667115058212980241,[10, 6, 2, 24, 3, 5, 37]), (855846912,668240958120871441,[26, 6, 2, 3, 5, 37]), (855846912,668277240897290769,[26, 24, 2, 3, 5, 37]), (855846912,668240957013574161,[26, 6, 24, 2, 3, 5, 37]), (17248257,668240958120871441,[11, 6, 3, 2, 24, 5, 37]), (272838672,668240958120871441,[13, 6, 2, 24, 3, 37])]
def shardV1_420 : List St := decodeTapeV1 [(272838672,668240958120870417,[13, 6, 5, 2, 24, 3, 37]), (545468448,668277242004588049,[39, 2, 24, 3, 5]), (545468448,668240958120871441,[39, 6, 2, 24, 3, 5]), (869007360,667151342096696849,[30, 2, 6, 3, 5, 37]), (869007360,668277240897290769,[30, 24, 6, 3, 5, 37]), (869007360,667151340989399569,[30, 2, 24, 6, 3, 5, 37]), (30150657,668277242004588049,[14, 6, 24, 5, 37]), (30150657,667151342096696849,[14, 2, 6, 24, 5, 37]), (30150657,668277242004588049,[14, 3, 6, 24, 5, 37]), (30150657,667151342096696849,[14, 2, 3, 6, 24, 5, 37])]
def shardV1_430 : List St := decodeTapeV1 [(281870352,668277242004587025,[15, 5, 6, 24, 3, 37]), (281870352,667151342096695825,[15, 2, 5, 6, 24, 3, 37]), (855904257,668277240897290769,[27, 24, 6, 2, 5, 37]), (855904257,668277240897290769,[27, 24, 3, 6, 2, 5, 37]), (864157728,668277240897290769,[43, 24, 6, 2, 3, 5]), (289738769,668277242004588049,[17, 3, 6, 2, 24, 37]), (289738769,668277242004587025,[17, 5, 6, 2, 24, 37]), (289738769,668277242004587025,[17, 3, 5, 6, 2, 24, 37]), (562434081,668277242004588049,[41, 3, 6, 2, 24, 5]), (818085936,668277242004587025,[42, 5, 6, 2, 24, 3])]
def shardV1_440 : List St := decodeTapeV1 [(869007411,668240958120871441,[20, 2, 24, 3, 5, 37]), (855846963,667151342096696849,[21, 6, 24, 3, 5, 37]), (13578291,668277240897290769,[29, 6, 2, 3, 5, 37]), (852172850,668277242004588049,[22, 6, 2, 24, 5, 37]), (852172850,668277242004588049,[22, 3, 6, 2, 24, 5, 37]), (596520995,668277242004587025,[23, 6, 2, 24, 3, 37]), (208947,596219579247117841,[0, 1, 2, 24, 3, 5, 37]), (208947,632212126742136337,[0, 6, 2, 24, 3, 5, 37]), (13369395,596219579247117841,[7, 1, 6, 24, 3, 5, 37]), (13369395,631122510717961745,[7, 2, 6, 24, 3, 5, 37])]
def shardV1_450 : List St := decodeTapeV1 [(855638067,596219579247117841,[25, 1, 6, 2, 3, 5, 37]), (855638067,632248409518555665,[25, 24, 6, 2, 3, 5, 37]), (1,596219579247117841,[32, 3, 6, 2, 24, 5, 37]), (17043507,632248410625852945,[8, 3, 6, 2, 24, 5, 37]), (272695347,632248410625852945,[9, 6, 2, 24, 3, 37]), (272695347,596219579247117841,[9, 1, 6, 2, 24, 3, 37]), (272695347,632248410625851921,[9, 5, 6, 2, 24, 3, 37]), (13578240,632212126742136337,[10, 6, 1, 24, 3, 5, 37]), (13578240,631122510717961745,[10, 2, 1, 24, 3, 5, 37]), (855846912,632212126742136337,[26, 6, 1, 2, 3, 5, 37])]
def shardV1_460 : List St := decodeTapeV1 [(855846912,632248409518555665,[26, 24, 1, 2, 3, 5, 37]), (4096,632212126742136337,[33, 3, 1, 2, 24, 5, 37]), (17248257,632248410625852945,[11, 3, 1, 2, 24, 5, 37]), (272838672,632248410625852945,[13, 1, 2, 24, 3, 37]), (272838672,632212126742136337,[13, 6, 1, 2, 24, 3, 37]), (272838672,632248410625851921,[13, 5, 1, 2, 24, 3, 37]), (545468448,632248410625852945,[39, 1, 2, 24, 3, 5]), (545468448,632212126742136337,[39, 6, 1, 2, 24, 3, 5]), (869007360,631122510717961745,[30, 2, 1, 6, 3, 5, 37]), (869007360,632248409518555665,[30, 24, 1, 6, 3, 5, 37])]
def shardV1_470 : List St := decodeTapeV1 [(262144,631122510717961745,[34, 3, 1, 6, 24, 5, 37]), (30150657,632248410625852945,[14, 1, 6, 24, 5, 37]), (30150657,631122510717961745,[14, 2, 1, 6, 24, 5, 37]), (30150657,632248410625852945,[14, 3, 1, 6, 24, 5, 37]), (281870352,632248410625851921,[15, 5, 1, 6, 24, 3, 37]), (16777216,632248409518555665,[35, 3, 1, 6, 2, 5, 37]), (855904257,632248410625852945,[27, 1, 6, 2, 5, 37]), (855904257,632248409518555665,[27, 24, 1, 6, 2, 5, 37]), (855904257,632248410625852945,[27, 3, 1, 6, 2, 5, 37]), (268435456,632248409518555665,[36, 5, 1, 6, 2, 3, 37])]
def shardV1_480 : List St := decodeTapeV1 [(859897872,632248410625851921,[31, 5, 1, 6, 2, 3, 37]), (864157728,632248410625852945,[43, 1, 6, 2, 3, 5]), (864157728,632248409518555665,[43, 24, 1, 6, 2, 3, 5]), (289738769,632248410625852945,[17, 3, 1, 6, 2, 24, 37]), (289738769,632248410625851921,[17, 5, 1, 6, 2, 24, 37]), (562434081,632248410625852945,[41, 3, 1, 6, 2, 24, 5]), (818085936,632248410625851921,[42, 5, 1, 6, 2, 24, 3]), (869216256,596219579247117841,[19, 6, 2, 24, 3, 5, 37]), (869007411,632212126742136337,[20, 1, 2, 24, 3, 5, 37]), (855846963,631122510717961745,[21, 1, 6, 24, 3, 5, 37])]
def shardV1_490 : List St := decodeTapeV1 [(13578291,632248409518555665,[29, 1, 6, 2, 3, 5, 37]), (852172850,632248410625852945,[22, 1, 6, 2, 24, 5, 37]), (596520995,632248410625851921,[23, 1, 6, 2, 24, 3, 37]), (208947,596218446448445968,[0, 1, 2, 4, 5, 37]), (208947,632210993943464464,[0, 6, 2, 4, 5, 37]), (208947,596182162564729360,[0, 1, 6, 2, 4, 5, 37]), (13369395,596218446448445968,[7, 1, 6, 4, 5, 37]), (13369395,631121377919289872,[7, 2, 6, 4, 5, 37]), (13369395,595092546540554768,[7, 1, 2, 6, 4, 5, 37]), (272695347,596218446448444944,[9, 1, 5, 6, 2, 4, 37])]
def shardV1_500 : List St := decodeTapeV1 [(545390643,596218446448445968,[44, 1, 6, 2, 4, 5]), (13578240,632210993943464464,[10, 6, 1, 4, 5, 37]), (13578240,631121377919289872,[10, 2, 1, 4, 5, 37]), (13578240,631085094035573264,[10, 6, 2, 1, 4, 5, 37]), (272838672,632247277827180048,[13, 5, 1, 2, 4, 37]), (272838672,632210993943463440,[13, 6, 5, 1, 2, 4, 37]), (46931970,631121377919289872,[45, 2, 1, 6, 5, 37]), (281870352,631121377919288848,[15, 2, 5, 1, 6, 4, 37]), (306782226,632247277827180048,[18, 5, 1, 6, 2, 37]), (818085936,632247277827180048,[42, 5, 1, 6, 2, 4])]
def shardV1_510 : List St := decodeTapeV1 [(869216256,596218446448445968,[19, 6, 2, 4, 5, 37]), (869007411,632210993943464464,[20, 1, 2, 4, 5, 37]), (855846963,631121377919289872,[21, 1, 6, 4, 5, 37]), (596520995,632247277827180048,[23, 1, 6, 2, 4, 37]), (596520995,632247277827179024,[23, 5, 1, 6, 2, 4, 37]), (208947,597344345249039888,[0, 1, 24, 4, 5, 37]), (208947,633336892744058384,[0, 6, 24, 4, 5, 37]), (208947,597308061365323280,[0, 1, 6, 24, 4, 5, 37]), (855638067,597344345249039888,[25, 1, 6, 4, 5, 37]), (855638067,633373175520477712,[25, 24, 6, 4, 5, 37])]
def shardV1_520 : List St := decodeTapeV1 [(855638067,597344344141742608,[25, 1, 24, 6, 4, 5, 37]), (272695347,633373176627773968,[9, 5, 6, 24, 4, 37]), (272695347,597344345249038864,[9, 1, 5, 6, 24, 4, 37]), (545390643,597344345249039888,[44, 1, 6, 24, 4, 5]), (855846912,633336892744058384,[26, 6, 1, 4, 5, 37]), (855846912,633373175520477712,[26, 24, 1, 4, 5, 37]), (855846912,633336891636761104,[26, 6, 24, 1, 4, 5, 37]), (272838672,633336892744057360,[13, 6, 5, 1, 24, 4, 37]), (856170498,633373175520477712,[28, 24, 1, 6, 5, 37]), (864157728,633373176627774992,[43, 1, 6, 4, 5])]
def shardV1_530 : List St := decodeTapeV1 [(864157728,633373175520477712,[43, 24, 1, 6, 4, 5]), (306782226,633373176627773968,[18, 5, 1, 6, 24, 37]), (818085936,633373176627773968,[42, 5, 1, 6, 24, 4]), (869216256,597344345249039888,[19, 6, 24, 4, 5, 37]), (869007411,633336892744058384,[20, 1, 24, 4, 5, 37]), (13578291,633373175520477712,[29, 1, 6, 4, 5, 37]), (596520995,633373176627773968,[23, 1, 6, 24, 4, 37]), (13369395,596254729224865296,[7, 1, 24, 4, 5, 37]), (13369395,631157660695709200,[7, 2, 24, 4, 5, 37]), (13369395,595128829316974096,[7, 1, 2, 24, 4, 5, 37])]
def shardV1_540 : List St := decodeTapeV1 [(855638067,596254729224865296,[25, 1, 2, 4, 5, 37]), (855638067,632283559496303120,[25, 24, 2, 4, 5, 37]), (855638067,596254728117568016,[25, 1, 24, 2, 4, 5, 37]), (272695347,596254729224864272,[9, 1, 5, 2, 24, 4, 37]), (545390643,632283560603600400,[44, 2, 24, 4, 5]), (545390643,596254729224865296,[44, 1, 2, 24, 4, 5]), (869007360,631157660695709200,[30, 2, 1, 4, 5, 37]), (869007360,632283559496303120,[30, 24, 1, 4, 5, 37]), (869007360,631157659588411920,[30, 2, 24, 1, 4, 5, 37]), (46931970,632283560603600400,[45, 1, 24, 5, 37])]
def shardV1_550 : List St := decodeTapeV1 [(46931970,631157660695709200,[45, 2, 1, 24, 5, 37]), (281870352,631157660695708176,[15, 2, 5, 1, 24, 4, 37]), (856170498,632283559496303120,[28, 24, 1, 2, 5, 37]), (859897872,632283560603599376,[31, 5, 1, 2, 4, 37]), (864157728,632283559496303120,[43, 24, 1, 2, 4, 5]), (306782226,632283560603599376,[18, 5, 1, 2, 24, 37]), (818085936,632283560603599376,[42, 5, 1, 2, 24, 4]), (869216256,596254729224865296,[19, 2, 24, 4, 5, 37]), (855846963,631157660695709200,[21, 1, 24, 4, 5, 37]), (13578291,632283559496303120,[29, 1, 2, 4, 5, 37])]
def shardV1_560 : List St := decodeTapeV1 [(596520995,632283560603599376,[23, 1, 2, 24, 4, 37]), (13578240,668239824214902288,[10, 6, 24, 4, 5, 37]), (13578240,667150208190727696,[10, 2, 24, 4, 5, 37]), (13578240,667113924307011088,[10, 6, 2, 24, 4, 5, 37]), (855846912,668239824214902288,[26, 6, 2, 4, 5, 37]), (855846912,668276106991321616,[26, 24, 2, 4, 5, 37]), (855846912,668239823107605008,[26, 6, 24, 2, 4, 5, 37]), (272838672,668239824214901264,[13, 6, 5, 2, 24, 4, 37]), (869007360,667150208190727696,[30, 2, 6, 4, 5, 37]), (869007360,668276106991321616,[30, 24, 6, 4, 5, 37])]
def shardV1_570 : List St := decodeTapeV1 [(869007360,667150207083430416,[30, 2, 24, 6, 4, 5, 37]), (46931970,667150208190727696,[45, 2, 6, 24, 5, 37]), (281870352,668276108098617872,[15, 5, 6, 24, 4, 37]), (281870352,667150208190726672,[15, 2, 5, 6, 24, 4, 37]), (856170498,668276108098618896,[28, 6, 2, 5, 37]), (856170498,668276106991321616,[28, 24, 6, 2, 5, 37]), (864157728,668276106991321616,[43, 24, 6, 2, 4, 5]), (306782226,668276108098617872,[18, 5, 6, 2, 24, 37]), (818085936,668276108098617872,[42, 5, 6, 2, 24, 4]), (869007411,668239824214902288,[20, 2, 24, 4, 5, 37])]
def shardV1_580 : List St := decodeTapeV1 [(855846963,667150208190727696,[21, 6, 24, 4, 5, 37]), (13578291,668276106991321616,[29, 6, 2, 4, 5, 37]), (596520995,668276108098617872,[23, 6, 2, 24, 4, 37]), (208947,596218445341148688,[0, 1, 2, 24, 4, 5, 37]), (208947,632210992836167184,[0, 6, 2, 24, 4, 5, 37]), (13369395,596218445341148688,[7, 1, 6, 24, 4, 5, 37]), (13369395,631121376811992592,[7, 2, 6, 24, 4, 5, 37]), (855638067,596218445341148688,[25, 1, 6, 2, 4, 5, 37]), (855638067,632247275612586512,[25, 24, 6, 2, 4, 5, 37]), (272695347,632247276719882768,[9, 5, 6, 2, 24, 4, 37])]
def shardV1_590 : List St := decodeTapeV1 [(545390643,632247276719883792,[44, 6, 2, 24, 4, 5]), (545390643,596218445341148688,[44, 1, 6, 2, 24, 4, 5]), (13578240,632210992836167184,[10, 6, 1, 24, 4, 5, 37]), (13578240,631121376811992592,[10, 2, 1, 24, 4, 5, 37]), (855846912,632210992836167184,[26, 6, 1, 2, 4, 5, 37]), (855846912,632247275612586512,[26, 24, 1, 2, 4, 5, 37]), (272838672,632247276719882768,[13, 5, 1, 2, 24, 4, 37]), (869007360,631121376811992592,[30, 2, 1, 6, 4, 5, 37]), (869007360,632247275612586512,[30, 24, 1, 6, 4, 5, 37]), (46931970,632247276719883792,[45, 1, 6, 24, 5, 37])]
def shardV1_600 : List St := decodeTapeV1 [(46931970,631121376811992592,[45, 2, 1, 6, 24, 5, 37]), (281870352,632247276719882768,[15, 5, 1, 6, 24, 4, 37]), (856170498,632247276719883792,[28, 1, 6, 2, 5, 37]), (856170498,632247275612586512,[28, 24, 1, 6, 2, 5, 37]), (268435456,632247275612586512,[36, 5, 1, 6, 2, 4, 37]), (859897872,632247276719882768,[31, 5, 1, 6, 2, 4, 37]), (864157728,632247276719883792,[43, 1, 6, 2, 4, 5]), (864157728,632247275612586512,[43, 24, 1, 6, 2, 4, 5]), (306782226,632247276719882768,[18, 5, 1, 6, 2, 24, 37]), (818085936,632247276719882768,[42, 5, 1, 6, 2, 24, 4])]
def shardV1_610 : List St := decodeTapeV1 [(869216256,596218445341148688,[19, 6, 2, 24, 4, 5, 37]), (869007411,632210992836167184,[20, 1, 2, 24, 4, 5, 37]), (855846963,631121376811992592,[21, 1, 6, 24, 4, 5, 37]), (13578291,632247275612586512,[29, 1, 6, 2, 4, 5, 37]), (596520995,632247276719882768,[23, 1, 6, 2, 24, 4, 37]), (208947,596218446448445968,[0, 1, 2, 3, 4, 5, 37]), (208947,632210993943464464,[0, 6, 2, 3, 4, 5, 37]), (13369395,596218446448445968,[7, 1, 6, 3, 4, 5, 37]), (13369395,631121377919289872,[7, 2, 6, 3, 4, 5, 37]), (13369395,595092546540554768,[7, 1, 2, 6, 3, 4, 5, 37])]
def shardV1_620 : List St := decodeTapeV1 [(17043507,596218446448445968,[8, 1, 6, 2, 4, 5, 37]), (34086963,632247277827181072,[38, 6, 2, 3, 5, 37]), (34086963,596218446448445968,[38, 1, 6, 2, 3, 5, 37]), (272695347,596218446448445968,[9, 1, 6, 2, 3, 4, 37]), (545390643,596218446448445968,[44, 1, 6, 2, 3, 4, 5]), (13578240,632210993943464464,[10, 6, 1, 3, 4, 5, 37]), (13578240,631121377919289872,[10, 2, 1, 3, 4, 5, 37]), (17248257,632247277827181072,[11, 1, 2, 4, 5, 37]), (17248257,632210993943464464,[11, 6, 1, 2, 4, 5, 37]), (17248257,632247277827181072,[11, 3, 1, 2, 4, 5, 37])]
def shardV1_630 : List St := decodeTapeV1 [(34287618,632210993943464464,[12, 6, 1, 2, 3, 5, 37]), (272838672,632247277827181072,[13, 1, 2, 3, 4, 37]), (272838672,632210993943464464,[13, 6, 1, 2, 3, 4, 37]), (272838672,632247277827180048,[13, 5, 1, 2, 3, 4, 37]), (545468448,632210993943464464,[39, 6, 1, 2, 3, 4, 5]), (30150657,631121377919289872,[14, 2, 1, 6, 4, 5, 37]), (46931970,631121377919289872,[45, 2, 1, 6, 3, 5, 37]), (281870352,631121377919289872,[15, 2, 1, 6, 3, 4, 37]), (550371360,632247277827181072,[40, 1, 6, 3, 4, 5]), (550371360,631121377919289872,[40, 2, 1, 6, 3, 4, 5])]
def shardV1_640 : List St := decodeTapeV1 [(51130371,632247277827181072,[16, 3, 1, 6, 2, 5, 37]), (289738769,632247277827181072,[17, 3, 1, 6, 2, 4, 37]), (289738769,632247277827180048,[17, 5, 1, 6, 2, 4, 37]), (562434081,632247277827181072,[41, 3, 1, 6, 2, 4, 5]), (306782226,632247277827180048,[18, 5, 1, 6, 2, 3, 37]), (818085936,632247277827180048,[42, 5, 1, 6, 2, 3, 4]), (869216256,596218446448445968,[19, 6, 2, 3, 4, 5, 37]), (869007411,632210993943464464,[20, 1, 2, 3, 4, 5, 37]), (855846963,631121377919289872,[21, 1, 6, 3, 4, 5, 37]), (852172850,632247277827181072,[22, 1, 6, 2, 4, 5, 37])]
def shardV1_650 : List St := decodeTapeV1 [(596520995,632247277827180048,[23, 1, 6, 2, 3, 4, 37]), (208947,597344345249039888,[0, 1, 24, 3, 4, 5, 37]), (208947,633336892744058384,[0, 6, 24, 3, 4, 5, 37]), (855638067,597344345249039888,[25, 1, 6, 3, 4, 5, 37]), (855638067,633373175520477712,[25, 24, 6, 3, 4, 5, 37]), (17043507,633373176627774992,[8, 6, 24, 4, 5, 37]), (17043507,597344345249039888,[8, 1, 6, 24, 4, 5, 37]), (17043507,633373176627774992,[8, 3, 6, 24, 4, 5, 37]), (34086963,597344345249039888,[38, 1, 6, 24, 3, 5, 37]), (272695347,633373176627774992,[9, 6, 24, 3, 4, 37])]
def shardV1_660 : List St := decodeTapeV1 [(272695347,597344345249039888,[9, 1, 6, 24, 3, 4, 37]), (272695347,633373176627773968,[9, 5, 6, 24, 3, 4, 37]), (545390643,597344345249039888,[44, 1, 6, 24, 3, 4, 5]), (855846912,633336892744058384,[26, 6, 1, 3, 4, 5, 37]), (855846912,633373175520477712,[26, 24, 1, 3, 4, 5, 37]), (17248257,633336892744058384,[11, 6, 1, 24, 4, 5, 37]), (34287618,633373176627774992,[12, 1, 24, 3, 5, 37]), (34287618,633336892744058384,[12, 6, 1, 24, 3, 5, 37]), (272838672,633336892744058384,[13, 6, 1, 24, 3, 4, 37]), (545468448,633336892744058384,[39, 6, 1, 24, 3, 4, 5])]
def shardV1_670 : List St := decodeTapeV1 [(855904257,633373175520477712,[27, 24, 1, 6, 4, 5, 37]), (856170498,633373175520477712,[28, 24, 1, 6, 3, 5, 37]), (859897872,633373175520477712,[31, 24, 1, 6, 3, 4, 37]), (864157728,633373176627774992,[43, 1, 6, 3, 4, 5]), (864157728,633373175520477712,[43, 24, 1, 6, 3, 4, 5]), (51130371,633373176627774992,[16, 3, 1, 6, 24, 5, 37]), (289738769,633373176627774992,[17, 3, 1, 6, 24, 4, 37]), (289738769,633373176627773968,[17, 5, 1, 6, 24, 4, 37]), (562434081,633373176627774992,[41, 3, 1, 6, 24, 4, 5]), (306782226,633373176627773968,[18, 5, 1, 6, 24, 3, 37])]
def shardV1_680 : List St := decodeTapeV1 [(818085936,633373176627773968,[42, 5, 1, 6, 24, 3, 4]), (869216256,597344345249039888,[19, 6, 24, 3, 4, 5, 37]), (869007411,633336892744058384,[20, 1, 24, 3, 4, 5, 37]), (13578291,633373175520477712,[29, 1, 6, 3, 4, 5, 37]), (852172850,633373176627774992,[22, 1, 6, 24, 4, 5, 37]), (596520995,633373176627773968,[23, 1, 6, 24, 3, 4, 37]), (13369395,596254729224865296,[7, 1, 24, 3, 4, 5, 37]), (13369395,631157660695709200,[7, 2, 24, 3, 4, 5, 37]), (13369395,595128829316974096,[7, 1, 2, 24, 3, 4, 5, 37]), (855638067,596254729224865296,[25, 1, 2, 3, 4, 5, 37])]
def shardV1_690 : List St := decodeTapeV1 [(855638067,632283559496303120,[25, 24, 2, 3, 4, 5, 37]), (17043507,596254729224865296,[8, 1, 2, 24, 4, 5, 37]), (34086963,596254729224865296,[38, 1, 2, 24, 3, 5, 37]), (272695347,596254729224865296,[9, 1, 2, 24, 3, 4, 37]), (545390643,632283560603600400,[44, 2, 24, 3, 4, 5]), (545390643,596254729224865296,[44, 1, 2, 24, 3, 4, 5]), (869007360,631157660695709200,[30, 2, 1, 3, 4, 5, 37]), (869007360,632283559496303120,[30, 24, 1, 3, 4, 5, 37]), (30150657,631157660695709200,[14, 2, 1, 24, 4, 5, 37]), (46931970,632283560603600400,[45, 1, 24, 3, 5, 37])]
def shardV1_700 : List St := decodeTapeV1 [(46931970,631157660695709200,[45, 2, 1, 24, 3, 5, 37]), (281870352,631157660695709200,[15, 2, 1, 24, 3, 4, 37]), (550371360,631157660695709200,[40, 2, 1, 24, 3, 4, 5]), (855904257,632283560603600400,[27, 1, 2, 4, 5, 37]), (855904257,632283559496303120,[27, 24, 1, 2, 4, 5, 37]), (855904257,632283560603600400,[27, 3, 1, 2, 4, 5, 37]), (856170498,632283559496303120,[28, 24, 1, 2, 3, 5, 37]), (859897872,632283560603600400,[31, 1, 2, 3, 4, 37]), (859897872,632283559496303120,[31, 24, 1, 2, 3, 4, 37]), (859897872,632283560603599376,[31, 5, 1, 2, 3, 4, 37])]
def shardV1_710 : List St := decodeTapeV1 [(864157728,632283559496303120,[43, 24, 1, 2, 3, 4, 5]), (51130371,632283560603600400,[16, 3, 1, 2, 24, 5, 37]), (289738769,632283560603600400,[17, 3, 1, 2, 24, 4, 37]), (289738769,632283560603599376,[17, 5, 1, 2, 24, 4, 37]), (562434081,632283560603600400,[41, 3, 1, 2, 24, 4, 5]), (306782226,632283560603599376,[18, 5, 1, 2, 24, 3, 37]), (818085936,632283560603599376,[42, 5, 1, 2, 24, 3, 4]), (869216256,596254729224865296,[19, 2, 24, 3, 4, 5, 37]), (855846963,631157660695709200,[21, 1, 24, 3, 4, 5, 37]), (13578291,632283559496303120,[29, 1, 2, 3, 4, 5, 37])]
def shardV1_720 : List St := decodeTapeV1 [(852172850,632283560603600400,[22, 1, 2, 24, 4, 5, 37]), (596520995,632283560603599376,[23, 1, 2, 24, 3, 4, 37]), (13578240,668239824214902288,[10, 6, 24, 3, 4, 5, 37]), (13578240,667150208190727696,[10, 2, 24, 3, 4, 5, 37]), (855846912,668239824214902288,[26, 6, 2, 3, 4, 5, 37]), (855846912,668276106991321616,[26, 24, 2, 3, 4, 5, 37]), (17248257,668239824214902288,[11, 6, 2, 24, 4, 5, 37]), (34287618,668239824214902288,[12, 6, 2, 24, 3, 5, 37]), (272838672,668239824214902288,[13, 6, 2, 24, 3, 4, 37]), (545468448,668276108098618896,[39, 2, 24, 3, 4, 5])]
def shardV1_730 : List St := decodeTapeV1 [(545468448,668239824214902288,[39, 6, 2, 24, 3, 4, 5]), (869007360,667150208190727696,[30, 2, 6, 3, 4, 5, 37]), (869007360,668276106991321616,[30, 24, 6, 3, 4, 5, 37]), (30150657,668276108098618896,[14, 6, 24, 4, 5, 37]), (30150657,667150208190727696,[14, 2, 6, 24, 4, 5, 37]), (30150657,668276108098618896,[14, 3, 6, 24, 4, 5, 37]), (46931970,667150208190727696,[45, 2, 6, 24, 3, 5, 37]), (281870352,668276108098618896,[15, 6, 24, 3, 4, 37]), (281870352,667150208190727696,[15, 2, 6, 24, 3, 4, 37]), (281870352,668276108098617872,[15, 5, 6, 24, 3, 4, 37])]
def shardV1_740 : List St := decodeTapeV1 [(550371360,667150208190727696,[40, 2, 6, 24, 3, 4, 5]), (855904257,668276106991321616,[27, 24, 6, 2, 4, 5, 37]), (856170498,668276108098618896,[28, 6, 2, 3, 5, 37]), (856170498,668276106991321616,[28, 24, 6, 2, 3, 5, 37]), (859897872,668276106991321616,[31, 24, 6, 2, 3, 4, 37]), (864157728,668276106991321616,[43, 24, 6, 2, 3, 4, 5]), (51130371,668276108098618896,[16, 3, 6, 2, 24, 5, 37]), (289738769,668276108098618896,[17, 3, 6, 2, 24, 4, 37]), (289738769,668276108098617872,[17, 5, 6, 2, 24, 4, 37]), (562434081,668276108098618896,[41, 3, 6, 2, 24, 4, 5])]
def shardV1_750 : List St := decodeTapeV1 [(306782226,668276108098617872,[18, 5, 6, 2, 24, 3, 37]), (818085936,668276108098617872,[42, 5, 6, 2, 24, 3, 4]), (869007411,668239824214902288,[20, 2, 24, 3, 4, 5, 37]), (855846963,667150208190727696,[21, 6, 24, 3, 4, 5, 37]), (13578291,668276106991321616,[29, 6, 2, 3, 4, 5, 37]), (852172850,668276108098618896,[22, 6, 2, 24, 4, 5, 37]), (596520995,668276108098617872,[23, 6, 2, 24, 3, 4, 37]), (208947,596182161457432080,[0, 1, 6, 2, 24, 3, 4, 5, 37]), (13369395,595092545433257488,[7, 1, 2, 6, 24, 3, 4, 5, 37]), (855638067,596218444233851408,[25, 1, 24, 6, 2, 3, 4, 5, 37])]
def shardV1_760 : List St := decodeTapeV1 [(1,596218445341148688,[32, 6, 2, 24, 4, 5, 37]), (17043507,632247276719883792,[8, 6, 2, 24, 4, 5, 37]), (17043507,596218445341148688,[8, 1, 6, 2, 24, 4, 5, 37]), (17043507,632247276719883792,[8, 3, 6, 2, 24, 4, 5, 37]), (17043507,596218445341148688,[8, 1, 3, 6, 2, 24, 4, 5, 37]), (34086963,632247276719883792,[38, 6, 2, 24, 3, 5, 37]), (34086963,596218445341148688,[38, 1, 6, 2, 24, 3, 5, 37]), (16,596218445341147664,[46, 6, 2, 24, 3, 4, 37]), (272695347,632247276719883792,[9, 6, 2, 24, 3, 4, 37]), (272695347,596218445341148688,[9, 1, 6, 2, 24, 3, 4, 37])]
def shardV1_770 : List St := decodeTapeV1 [(272695347,632247276719882768,[9, 5, 6, 2, 24, 3, 4, 37]), (272695347,596218445341147664,[9, 1, 5, 6, 2, 24, 3, 4, 37]), (545390643,632247276719883792,[44, 6, 2, 24, 3, 4, 5]), (545390643,596218445341148688,[44, 1, 6, 2, 24, 3, 4, 5]), (13578240,631085092928275984,[10, 6, 2, 1, 24, 3, 4, 5, 37]), (855846912,632210992836167184,[26, 6, 1, 2, 3, 4, 5, 37]), (855846912,632247275612586512,[26, 24, 1, 2, 3, 4, 5, 37]), (855846912,632210991728869904,[26, 6, 24, 1, 2, 3, 4, 5, 37]), (4096,632210992836167184,[33, 1, 2, 24, 4, 5, 37]), (4096,632210992836167184,[33, 3, 1, 2, 24, 4, 5, 37])]
def shardV1_780 : List St := decodeTapeV1 [(17248257,632247276719883792,[11, 1, 2, 24, 4, 5, 37]), (17248257,632210992836167184,[11, 6, 1, 2, 24, 4, 5, 37]), (17248257,632247276719883792,[11, 3, 1, 2, 24, 4, 5, 37]), (17248257,632210992836167184,[11, 6, 3, 1, 2, 24, 4, 5, 37]), (34287618,632247276719883792,[12, 1, 2, 24, 3, 5, 37]), (34287618,632210992836167184,[12, 6, 1, 2, 24, 3, 5, 37]), (65536,632210992836166160,[47, 1, 2, 24, 3, 4, 37]), (272838672,632247276719883792,[13, 1, 2, 24, 3, 4, 37]), (272838672,632210992836167184,[13, 6, 1, 2, 24, 3, 4, 37]), (272838672,632247276719882768,[13, 5, 1, 2, 24, 3, 4, 37])]
def shardV1_790 : List St := decodeTapeV1 [(272838672,632210992836166160,[13, 6, 5, 1, 2, 24, 3, 4, 37]), (545468448,632247276719883792,[39, 1, 2, 24, 3, 4, 5]), (545468448,632210992836167184,[39, 6, 1, 2, 24, 3, 4, 5]), (869007360,631121375704695312,[30, 2, 24, 1, 6, 3, 4, 5, 37]), (262144,631121376811992592,[34, 1, 6, 24, 4, 5, 37]), (30150657,632247276719883792,[14, 1, 6, 24, 4, 5, 37]), (30150657,631121376811992592,[14, 2, 1, 6, 24, 4, 5, 37]), (30150657,632247276719883792,[14, 3, 1, 6, 24, 4, 5, 37]), (30150657,631121376811992592,[14, 2, 3, 1, 6, 24, 4, 5, 37]), (46931970,632247276719883792,[45, 1, 6, 24, 3, 5, 37])]
def shardV1_800 : List St := decodeTapeV1 [(46931970,631121376811992592,[45, 2, 1, 6, 24, 3, 5, 37]), (4194304,631121376811991568,[48, 1, 6, 24, 3, 4, 37]), (281870352,632247276719883792,[15, 1, 6, 24, 3, 4, 37]), (281870352,631121376811992592,[15, 2, 1, 6, 24, 3, 4, 37]), (281870352,632247276719882768,[15, 5, 1, 6, 24, 3, 4, 37]), (281870352,631121376811991568,[15, 2, 5, 1, 6, 24, 3, 4, 37]), (550371360,632247276719883792,[40, 1, 6, 24, 3, 4, 5]), (550371360,631121376811992592,[40, 2, 1, 6, 24, 3, 4, 5]), (16777216,632247275612586512,[35, 1, 6, 2, 4, 5, 37]), (855904257,632247276719883792,[27, 1, 6, 2, 4, 5, 37])]
def shardV1_810 : List St := decodeTapeV1 [(855904257,632247275612586512,[27, 24, 1, 6, 2, 4, 5, 37]), (855904257,632247276719883792,[27, 3, 1, 6, 2, 4, 5, 37]), (855904257,632247275612586512,[27, 24, 3, 1, 6, 2, 4, 5, 37]), (856170498,632247276719883792,[28, 1, 6, 2, 3, 5, 37]), (856170498,632247275612586512,[28, 24, 1, 6, 2, 3, 5, 37]), (268435456,632247275612587536,[36, 1, 6, 2, 3, 4, 37]), (268435456,632247275612586512,[36, 5, 1, 6, 2, 3, 4, 37]), (859897872,632247276719883792,[31, 1, 6, 2, 3, 4, 37]), (859897872,632247275612586512,[31, 24, 1, 6, 2, 3, 4, 37]), (859897872,632247276719882768,[31, 5, 1, 6, 2, 3, 4, 37])]
def shardV1_820 : List St := decodeTapeV1 [(864157728,632247276719883792,[43, 1, 6, 2, 3, 4, 5]), (864157728,632247275612586512,[43, 24, 1, 6, 2, 3, 4, 5]), (289738769,632247276719882768,[17, 3, 5, 1, 6, 2, 24, 4, 37]), (869216256,596218445341148688,[19, 6, 2, 24, 3, 4, 5, 37]), (869007411,632210992836167184,[20, 1, 2, 24, 3, 4, 5, 37]), (855846963,631121376811992592,[21, 1, 6, 24, 3, 4, 5, 37]), (13578291,632247275612586512,[29, 1, 6, 2, 3, 4, 5, 37]), (852172850,632247276719883792,[22, 1, 6, 2, 24, 4, 5, 37]), (852172850,632247276719883792,[22, 3, 1, 6, 2, 24, 4, 5, 37]), (596520995,632247276719882768,[23, 1, 6, 2, 24, 3, 4, 37])]
def firstV1 : List St := shardV1_0 ++ shardV1_10 ++ shardV1_20 ++ shardV1_30 ++ shardV1_40 ++ shardV1_50 ++ shardV1_60 ++ shardV1_70 ++ shardV1_80 ++ shardV1_90 ++ shardV1_100 ++ shardV1_110 ++ shardV1_120 ++ shardV1_130 ++ shardV1_140 ++ shardV1_150 ++ shardV1_160 ++ shardV1_170 ++ shardV1_180 ++ shardV1_190 ++ shardV1_200 ++ shardV1_210 ++ shardV1_220 ++ shardV1_230 ++ shardV1_240 ++ shardV1_250 ++ shardV1_260 ++ shardV1_270 ++ shardV1_280 ++ shardV1_290 ++ shardV1_300 ++ shardV1_310 ++ shardV1_320 ++ shardV1_330 ++ shardV1_340 ++ shardV1_350 ++ shardV1_360 ++ shardV1_370 ++ shardV1_380 ++ shardV1_390 ++ shardV1_400 ++ shardV1_410 ++ shardV1_420 ++ shardV1_430 ++ shardV1_440 ++ shardV1_450 ++ shardV1_460 ++ shardV1_470 ++ shardV1_480 ++ shardV1_490 ++ shardV1_500 ++ shardV1_510 ++ shardV1_520 ++ shardV1_530 ++ shardV1_540 ++ shardV1_550 ++ shardV1_560 ++ shardV1_570 ++ shardV1_580 ++ shardV1_590 ++ shardV1_600 ++ shardV1_610 ++ shardV1_620 ++ shardV1_630 ++ shardV1_640 ++ shardV1_650 ++ shardV1_660 ++ shardV1_670 ++ shardV1_680 ++ shardV1_690 ++ shardV1_700 ++ shardV1_710 ++ shardV1_720 ++ shardV1_730 ++ shardV1_740 ++ shardV1_750 ++ shardV1_760 ++ shardV1_770 ++ shardV1_780 ++ shardV1_790 ++ shardV1_800 ++ shardV1_810 ++ shardV1_820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma firstV1_exact : symbolicV1 = firstV1 := by rfl
def continuationV1 (s : St) : Bool :=
  !noptF noBonus 0x33cf3033 0x100f2021 0x23c01012 0x7fffffffffffffff 595056260442243600 8 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_0 : shardV1_0.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_10 : shardV1_10.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_20 : shardV1_20.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_30 : shardV1_30.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_40 : shardV1_40.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_50 : shardV1_50.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_60 : shardV1_60.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_70 : shardV1_70.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_80 : shardV1_80.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_90 : shardV1_90.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_100 : shardV1_100.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_110 : shardV1_110.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_120 : shardV1_120.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_130 : shardV1_130.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_140 : shardV1_140.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_150 : shardV1_150.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_160 : shardV1_160.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_170 : shardV1_170.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_180 : shardV1_180.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_190 : shardV1_190.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_200 : shardV1_200.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_210 : shardV1_210.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_220 : shardV1_220.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_230 : shardV1_230.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_240 : shardV1_240.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_250 : shardV1_250.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_260 : shardV1_260.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_270 : shardV1_270.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_280 : shardV1_280.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_290 : shardV1_290.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_300 : shardV1_300.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_310 : shardV1_310.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_320 : shardV1_320.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_330 : shardV1_330.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_340 : shardV1_340.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_350 : shardV1_350.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_360 : shardV1_360.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_370 : shardV1_370.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_380 : shardV1_380.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_390 : shardV1_390.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_400 : shardV1_400.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_410 : shardV1_410.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_420 : shardV1_420.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_430 : shardV1_430.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_440 : shardV1_440.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_450 : shardV1_450.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_460 : shardV1_460.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_470 : shardV1_470.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_480 : shardV1_480.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_490 : shardV1_490.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_500 : shardV1_500.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_510 : shardV1_510.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_520 : shardV1_520.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_530 : shardV1_530.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_540 : shardV1_540.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_550 : shardV1_550.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_560 : shardV1_560.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_570 : shardV1_570.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_580 : shardV1_580.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_590 : shardV1_590.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_600 : shardV1_600.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_610 : shardV1_610.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_620 : shardV1_620.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_630 : shardV1_630.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_640 : shardV1_640.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_650 : shardV1_650.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_660 : shardV1_660.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_670 : shardV1_670.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_680 : shardV1_680.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_690 : shardV1_690.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_700 : shardV1_700.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_710 : shardV1_710.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_720 : shardV1_720.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_730 : shardV1_730.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_740 : shardV1_740.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_750 : shardV1_750.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_760 : shardV1_760.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_770 : shardV1_770.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_780 : shardV1_780.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_790 : shardV1_790.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_800 : shardV1_800.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_810 : shardV1_810.all continuationV1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkedV1_820 : shardV1_820.all continuationV1 = true := by decide +kernel

lemma impossibleV1 : rootsV1.all rejectedV1 = true := by
  apply expand_refute noBonus 0x33cf3033 0x100f2021 0x23c01012 0x7fffffffffffffff 595056260442243600 6
  · decide +kernel
  · change symbolicV1.all continuationV1 = true
    rw [firstV1_exact]
    simp only [firstV1, List.all_append, Bool.true_and, checkedV1_0, checkedV1_10, checkedV1_20, checkedV1_30, checkedV1_40, checkedV1_50, checkedV1_60, checkedV1_70, checkedV1_80, checkedV1_90, checkedV1_100, checkedV1_110, checkedV1_120, checkedV1_130, checkedV1_140, checkedV1_150, checkedV1_160, checkedV1_170, checkedV1_180, checkedV1_190, checkedV1_200, checkedV1_210, checkedV1_220, checkedV1_230, checkedV1_240, checkedV1_250, checkedV1_260, checkedV1_270, checkedV1_280, checkedV1_290, checkedV1_300, checkedV1_310, checkedV1_320, checkedV1_330, checkedV1_340, checkedV1_350, checkedV1_360, checkedV1_370, checkedV1_380, checkedV1_390, checkedV1_400, checkedV1_410, checkedV1_420, checkedV1_430, checkedV1_440, checkedV1_450, checkedV1_460, checkedV1_470, checkedV1_480, checkedV1_490, checkedV1_500, checkedV1_510, checkedV1_520, checkedV1_530, checkedV1_540, checkedV1_550, checkedV1_560, checkedV1_570, checkedV1_580, checkedV1_590, checkedV1_600, checkedV1_610, checkedV1_620, checkedV1_630, checkedV1_640, checkedV1_650, checkedV1_660, checkedV1_670, checkedV1_680, checkedV1_690, checkedV1_700, checkedV1_710, checkedV1_720, checkedV1_730, checkedV1_740, checkedV1_750, checkedV1_760, checkedV1_770, checkedV1_780, checkedV1_790, checkedV1_800, checkedV1_810, checkedV1_820]
lemma floorV1 : SubRefute rawV1 0x33cf3033 9 := by
  apply prove_submat rawV1 (noBonus_good (avM rawV1) lanesV1) wordsValidV1
  · intro p hp
    simp only [lanesV1,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact floorV1d0
    · exact floorV1d1
    · exact floorV1d2
    · exact floorV1d3
    · exact floorV1d4
    · exact floorV1d5
    · exact floorV1d6
    · exact floorV1d7
    · exact floorV1d8
    · exact floorV1d9
    · exact floorV1d10
    · exact floorV1d11
  · simpa [rootsV1,rejectedV1] using impossibleV1

def rawV2 : List ℕ := [63, 16515072, 1056964608, 1090785345, 2181570690, 17452565520]

def lanesV2Q0 : List (ℕ × ℕ) := []
def wordsV2Q0 : List W := [⟨0x33,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨0x33000000,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0x0,0x0,0x0⟩,⟨0x1001001,0x3f,0x30c30c30c,0x33,0x30c30c333,0x0,0x0,0x0⟩,⟨0x2002002,0x3f000,0x451451451,0x2e000,0x45146e451,0x0,0x0,0x0⟩,⟨0x10010010,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,0x0,0x0,0x0⟩]
def rootsV2Q0 : List St := (wordsV2Q0.sublists.filter (okRoot 0xfffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV2Q0 (s : St) : Bool :=
    !noptF noBonus 0x33033033 0x10032021 0x23001012 0xfffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV2Q0 : checkNode rawV2 0x33033033 0x10032021 0x23001012 0xfffffffff 0 0 7 lanesV2Q0 wordsV2Q0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV2Q0 : rootsV2Q0.all rejectedV2Q0 = true := by decide +kernel
lemma floorV2Q0 : SubRefute rawV2 0x33033033 7 := by
  apply prove_submat rawV2 (noBonus_good (avM rawV2) lanesV2Q0) wordsValidV2Q0
  · simp [lanesV2Q0]
  · simpa [rootsV2Q0,rejectedV2Q0] using impossibleV2Q0

def lanesV2Q1 : List (ℕ × ℕ) := []
def wordsV2Q1 : List W := [⟨0x23,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x8c0000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x41001,0x7007,0x12492,0x5005,0x15495,0x0,0x0,0x0⟩,⟨0x82002,0x381c0,0x9249,0x30180,0x31389,0x0,0x0,0x0⟩]
def rootsV2Q1 : List St := (wordsV2Q1.sublists.filter (okRoot 0x3ffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV2Q1 (s : St) : Bool :=
    !noptF noBonus 0x8e3023 0xe2021 0x801002 0x3ffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV2Q1 : checkNode rawV2 0x8e3023 0xe2021 0x801002 0x3ffff 0 0 7 lanesV2Q1 wordsV2Q1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV2Q1 : rootsV2Q1.all rejectedV2Q1 = true := by decide +kernel
lemma floorV2Q1 : SubRefute rawV2 0x8e3023 7 := by
  apply prove_submat rawV2 (noBonus_good (avM rawV2) lanesV2Q1) wordsValidV2Q1
  · simp [lanesV2Q1]
  · simpa [rootsV2Q1,rejectedV2Q1] using impossibleV2Q1

def lanesV2Q2 : List (ℕ × ℕ) := []
def wordsV2Q2 : List W := [⟨0x32,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x0,0x0,0x0⟩,⟨0xc80000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x0,0x0,0x0⟩,⟨0x32000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x0,0x0,0x0⟩,⟨0x2082002,0x3f000fc0,0x451451451,0x2e000b80,0x46e451b91,0x0,0x0,0x0⟩,⟨0x10410010,0xfc003f000,0x186186186,0xe40039000,0xe461b9186,0x0,0x0,0x0⟩]
def rootsV2Q2 : List St := (wordsV2Q2.sublists.filter (okRoot 0xfffffffff 0 0 8)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV2Q2 (s : St) : Bool :=
    !noptF noBonus 0x32cb2032 0x100b2020 0x22c00012 0xfffffffff 0 8 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV2Q2 : checkNode rawV2 0x32cb2032 0x100b2020 0x22c00012 0xfffffffff 0 0 8 lanesV2Q2 wordsV2Q2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV2Q2 : rootsV2Q2.all rejectedV2Q2 = true := by decide +kernel
lemma floorV2Q2 : SubRefute rawV2 0x32cb2032 8 := by
  apply prove_submat rawV2 (noBonus_good (avM rawV2) lanesV2Q2) wordsValidV2Q2
  · simp [lanesV2Q2]
  · simpa [rootsV2Q2,rejectedV2Q2] using impossibleV2Q2

def lanesV2Q3 : List (ℕ × ℕ) := []
def wordsV2Q3 : List W := [⟨0x31,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0x31000000,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨0x1001001,0xf,0x66666,0x9,0x66669,0x0,0x0,0x0⟩,⟨0x10010010,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
def rootsV2Q3 : List St := (wordsV2Q3.sublists.filter (okRoot 0xfffff 0 0 6)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV2Q3 (s : St) : Bool :=
    !noptF noBonus 0x31031031 0x10030021 0x21001010 0xfffff 0 6 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV2Q3 : checkNode rawV2 0x31031031 0x10030021 0x21001010 0xfffff 0 0 6 lanesV2Q3 wordsV2Q3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV2Q3 : rootsV2Q3.all rejectedV2Q3 = true := by decide +kernel
lemma floorV2Q3 : SubRefute rawV2 0x31031031 6 := by
  apply prove_submat rawV2 (noBonus_good (avM rawV2) lanesV2Q3) wordsValidV2Q3
  · simp [lanesV2Q3]
  · simpa [rootsV2Q3,rejectedV2Q3] using impossibleV2Q3

def lanesV2Q4 : List (ℕ × ℕ) := []
def wordsV2Q4 : List W := [⟨0x31,0xfff,0x41041041,0xfbe,0x41041fbe,0x0,0x0,0x0⟩,⟨0xc40000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x0,0x0,0x0⟩,⟨0x31000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x0,0x0,0x0⟩,⟨0x1041001,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0x0,0x0,0x0⟩,⟨0x10410010,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0x0,0x0,0x0⟩]
def rootsV2Q4 : List St := (wordsV2Q4.sublists.filter (okRoot 0xfffffffff 0 0 8)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV2Q4 (s : St) : Bool :=
    !noptF noBonus 0x31c71031 0x10070021 0x21c01010 0xfffffffff 0 8 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV2Q4 : checkNode rawV2 0x31c71031 0x10070021 0x21c01010 0xfffffffff 0 0 8 lanesV2Q4 wordsV2Q4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV2Q4 : rootsV2Q4.all rejectedV2Q4 = true := by decide +kernel
lemma floorV2Q4 : SubRefute rawV2 0x31c71031 8 := by
  apply prove_submat rawV2 (noBonus_good (avM rawV2) lanesV2Q4) wordsValidV2Q4
  · simp [lanesV2Q4]
  · simpa [rootsV2Q4,rejectedV2Q4] using impossibleV2Q4

def lanesV2 : List (ℕ × ℕ) := [(855846963, 8), (9318435, 8), (852172850, 9), (822284337, 7), (835129393, 9)]
def wordsV2 : List W := [⟨0x33,0xffff,0x181818183030303,0xfcfc,0x18181818303fcfc,0x0,0x0,0x0⟩,⟨0xcc0000,0x7fff8000000000,0xc0c0c0c18181818,0x73f38000000000,0xc73f38c18181818,0x8001,0x0,0x8001⟩,⟨0x33000000,0x7f80000000000000,0x7070707060e0e0e0,0xf80000000000000,0xff0707060e0e0e0,0x20,0x0,0x20⟩,⟨0x1041001,0x7f80000000ff,0x1212121204242424,0x6d80000000db,0x12126d92042424db,0x400,0x0,0x400⟩,⟨0x2082002,0x7f800000ff0000,0x20a0a0a0a1414141,0x5f000000be0000,0x20df20a0a1be4141,0x108000,0x0,0x108000⟩,⟨0x10410010,0x7f8000007f000000,0x50505050a0a0a0a,0x7a80000075000000,0x7a850505750a0a0a,0x20,0x0,0x20⟩]
def rootsV2 : List St := (wordsV2.sublists.filter (okRoot 0x7fffffffffffffff 17318416 18466386 10)).map
    (fun ws => ⟨0, 18466386 - sumC ws, ws⟩)
def rejectedV2 (s : St) : Bool :=
    !noptF noBonus 0x33cf3033 0x100f2021 0x23c01012 0x7fffffffffffffff 17318416 10 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV2 : checkNode rawV2 0x33cf3033 0x100f2021 0x23c01012 0x7fffffffffffffff 17318416 18466386 10 lanesV2 wordsV2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV2 : rootsV2.all rejectedV2 = true := by decide +kernel
lemma floorV2 : SubRefute rawV2 0x33cf3033 10 := by
  apply prove_submat rawV2 (noBonus_good (avM rawV2) lanesV2) wordsValidV2
  · intro p hp
    simp only [lanesV2,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact floorV2Q0
    · exact floorV2Q1
    · exact floorV2Q2
    · exact floorV2Q3
    · exact floorV2Q4
  · simpa [rootsV2,rejectedV2] using impossibleV2

def rawV3 : List ℕ := [63, 4032, 1056964608, 1090785345, 8726282760, 17452565520]

def lanesV3Q0 : List (ℕ × ℕ) := []
def wordsV3Q0 : List W := [⟨0xd40,0xffff,0x3030303,0xfcfc,0x303fcfc,0x0,0x0,0x0⟩,⟨0x35000000,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0x0,0x0,0x0⟩,⟨0x41000040,0xff000000,0x5050505,0xfa000000,0xfa050505,0x0,0x0,0x0⟩,⟨0x410000400,0xff0000,0x42424242,0xbd0000,0x42bd4242,0x0,0x0,0x0⟩]
def rootsV3Q0 : List St := (wordsV3Q0.sublists.filter (okRoot 0xffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV3Q0 (s : St) : Bool :=
    !noptF noBonus 0xd75000d40 0x50000900 0xd25000440 0xffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV3Q0 : checkNode rawV3 0xd75000d40 0x50000900 0xd25000440 0xffffffff 0 0 7 lanesV3Q0 wordsV3Q0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV3Q0 : rootsV3Q0.all rejectedV3Q0 = true := by decide +kernel
lemma floorV3Q0 : SubRefute rawV3 0xd75000d40 7 := by
  apply prove_submat rawV3 (noBonus_good (avM rawV3) lanesV3Q0) wordsValidV3Q0
  · simp [lanesV3Q0]
  · simpa [rootsV3Q0,rejectedV3Q0] using impossibleV3Q0

def lanesV3Q1 : List (ℕ × ℕ) := []
def wordsV3Q1 : List W := [⟨0xb40,0xffff,0x3030303,0xfcfc,0x303fcfc,0x0,0x0,0x0⟩,⟨0x2d000000,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0x0,0x0,0x0⟩,⟨0x41000040,0xff000000,0x5050505,0xfa000000,0xfa050505,0x0,0x0,0x0⟩,⟨0x208000200,0xff0000,0x42424242,0xbd0000,0x42bd4242,0x0,0x0,0x0⟩]
def rootsV3Q1 : List St := (wordsV3Q1.sublists.filter (okRoot 0xffffffff 0 0 7)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV3Q1 (s : St) : Bool :=
    !noptF noBonus 0xb6d000b40 0x48000900 0xb25000240 0xffffffff 0 7 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV3Q1 : checkNode rawV3 0xb6d000b40 0x48000900 0xb25000240 0xffffffff 0 0 7 lanesV3Q1 wordsV3Q1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV3Q1 : rootsV3Q1.all rejectedV3Q1 = true := by decide +kernel
lemma floorV3Q1 : SubRefute rawV3 0xb6d000b40 7 := by
  apply prove_submat rawV3 (noBonus_good (avM rawV3) lanesV3Q1) wordsValidV3Q1
  · simp [lanesV3Q1]
  · simpa [rootsV3Q1,rejectedV3Q1] using impossibleV3Q1

def lanesV3 : List (ℕ × ℕ) := [(57797512512, 8), (49073359680, 8)]
def wordsV3 : List W := [⟨0x3d,0xfffffffffff,0x10020040080100200400801,0xffdffbff7fe,0x100200400801ffdffbff7fe,0x21,0x0,0x21⟩,⟨0xf40,0x3fffff00000000000,0xe01c0380700e01c0380700e,0x3f8ff100000000000,0xe01c03bf8ff101c0380700e,0x0,0x0,0x0⟩,⟨0x3d000000,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,0x0,0x0,0x0⟩,⟨0x41000041,0x7ff00000000000000000007ff,0x120240480901202404809012,0x7ed00000000000000000007ed,0x7ed02404809012024048097ed,0x0,0x0,0x0⟩,⟨0x208000208,0x1ffc00000001ffc00000,0x1042084108210420841082104,0x1bec00000001bec00000,0x104209bec82104209bec82104,0x1,0x0,0x1⟩,⟨0x410000410,0xffe0000000000000000000,0x20941282504a0941282504a09,0xbec0000000000000000000,0x209bec82504a0941282504a09,0x20,0x0,0x20⟩]
def rootsV3 : List St := (wordsV3.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 528 594 10)).map
    (fun ws => ⟨0, 594 - sumC ws, ws⟩)
def rejectedV3 (s : St) : Bool :=
    !noptF noBonus 0xf7d000f7d 0x5800092d 0xf25000650 0x7ffffffffffffffffffffffff 528 10 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV3 : checkNode rawV3 0xf7d000f7d 0x5800092d 0xf25000650 0x7ffffffffffffffffffffffff 528 594 10 lanesV3 wordsV3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV3 : rootsV3.all rejectedV3 = true := by decide +kernel
lemma floorV3 : SubRefute rawV3 0xf7d000f7d 10 := by
  apply prove_submat rawV3 (noBonus_good (avM rawV3) lanesV3) wordsValidV3
  · intro p hp
    simp only [lanesV3,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl
    · exact floorV3Q0
    · exact floorV3Q1
  · simpa [rootsV3,rejectedV3] using impossibleV3

def rawV5 : List ℕ := [4032, 258048, 16515072, 1090785345, 17452565520, 34905131040]

def lanesV5 : List (ℕ × ℕ) := []
def wordsV5 : List W := [⟨0xcc0,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0x0,0x0,0x0⟩,⟨0x33000,0xffffff0000,0x404040404040404,0xfbfbfb0000,0x40404fbfbfb0404,0x0,0x0,0x0⟩,⟨0xcc0000,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0x0,0x0,0x0⟩,⟨0x40041040,0xff00ff0000000000,0x505050505050505,0xfa00fa0000000000,0xfa05fa0505050505,0x0,0x0,0x0⟩,⟨0x400410400,0xff000000,0x4a4a4a4a4a4a4a4a,0xb5000000,0x4a4a4a4ab54a4a4a,0x0,0x0,0x0⟩,⟨0x800820800,0xff0000ff00,0x9090909090909090,0x6f00006f00,0x9090906f90906f90,0x0,0x0,0x0⟩]
def rootsV5 : List St := (wordsV5.sublists.filter (okRoot 0xffffffffffffffff 0 0 9)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV5 (s : St) : Bool :=
    !noptF noBonus 0xcc0cf3cc0 0x400f2880 0xc80c01440 0xffffffffffffffff 0 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV5 : checkNode rawV5 0xcc0cf3cc0 0x400f2880 0xc80c01440 0xffffffffffffffff 0 0 9 lanesV5 wordsV5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV5 : rootsV5.all rejectedV5 = true := by decide +kernel
lemma floorV5 : SubRefute rawV5 0xcc0cf3cc0 9 := by
  apply prove_submat rawV5 (noBonus_good (avM rawV5) lanesV5) wordsValidV5
  · simp [lanesV5]
  · simpa [rootsV5,rejectedV5] using impossibleV5

def rawV6 : List ℕ := [63, 4032, 1056964608, 1090785345, 8726282760, 34905131040]

def lanesV6 : List (ℕ × ℕ) := []
def wordsV6 : List W := [⟨0x39,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0x0,0x0,0x0⟩,⟨0xe40,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0x0,0x0,0x0⟩,⟨0x39000000,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x0,0x0,0x0⟩,⟨0x41000041,0x7fc00000000001ff,0x482412090482412,0x7b400000000001ed,0x7b424120904825ed,0x0,0x0,0x0⟩,⟨0x208000208,0x1ff00003fe00,0x1108844221108844,0x1bb000037600,0x11089bb221137644,0x0,0x0,0x0⟩,⟨0x820000820,0xffffc0000,0x4824120904824120,0x6fb7c0000,0x48241206fb7e4120,0x0,0x0,0x0⟩]
def rootsV6 : List St := (wordsV6.sublists.filter (okRoot 0x7fffffffffffffff 0 0 9)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV6 (s : St) : Bool :=
    !noptF noBonus 0xe79000e79 0x58000829 0xe21000650 0x7fffffffffffffff 0 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV6 : checkNode rawV6 0xe79000e79 0x58000829 0xe21000650 0x7fffffffffffffff 0 0 9 lanesV6 wordsV6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV6 : rootsV6.all rejectedV6 = true := by decide +kernel
lemma floorV6 : SubRefute rawV6 0xe79000e79 9 := by
  apply prove_submat rawV6 (noBonus_good (avM rawV6) lanesV6) wordsValidV6
  · simp [lanesV6]
  · simpa [rootsV6,rejectedV6] using impossibleV6

def rawV7 : List ℕ := [63, 16515072, 1056964608, 1090785345, 2181570690, 34905131040]

def lanesV7 : List (ℕ × ℕ) := []
def wordsV7 : List W := [⟨0x2b,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x0,0x0,0x0⟩,⟨0xac0000,0xfffc0000000000,0xc183060c183060c,0xe7cc0000000000,0xce7cc60c183060c,0x0,0x0,0x0⟩,⟨0x2b000000,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0x0,0x0,0x0⟩,⟨0x1041001,0x1fc000000007f,0x1224489122448912,0x1b4000000006d,0x1225b4912244896d,0x0,0x0,0x0⟩,⟨0x2082002,0xfe00000fe00000,0x2142850a142850a1,0xbc00000bc00000,0x21bc850a1bc850a1,0x0,0x0,0x0⟩,⟨0x20820020,0x3f8001fc000,0x4891224489122448,0x1b8000dc000,0x489121bc890de448,0x0,0x0,0x0⟩]
def rootsV7 : List St := (wordsV7.sublists.filter (okRoot 0x7fffffffffffffff 0 0 9)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV7 (s : St) : Bool :=
    !noptF noBonus 0x2baeb02b 0x80ea029 0x23a01002 0x7fffffffffffffff 0 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV7 : checkNode rawV7 0x2baeb02b 0x80ea029 0x23a01002 0x7fffffffffffffff 0 0 9 lanesV7 wordsV7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV7 : rootsV7.all rejectedV7 = true := by decide +kernel
lemma floorV7 : SubRefute rawV7 0x2baeb02b 9 := by
  apply prove_submat rawV7 (noBonus_good (avM rawV7) lanesV7) wordsValidV7
  · simp [lanesV7]
  · simpa [rootsV7,rejectedV7] using impossibleV7

def rawV4S0 : List ℕ := [4032, 258048, 1056964608, 1090785345, 8726282760, 34905131040]

def lanesV4S0 : List (ℕ × ℕ) := []
def wordsV4S0 : List W := [⟨0xa40,0x7f,0x3060c183,0x7c,0x3060c1fc,0x0,0x0,0x0⟩,⟨0x29000,0x1fff80,0x40810204,0x1efd80,0x409efd84,0x0,0x0,0x0⟩,⟨0x29000000,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0x0,0x0,0x0⟩,⟨0x41001040,0x7f0000000,0xd1a3468d,0x720000000,0x721a3468d,0x0,0x0,0x0⟩,⟨0x208008200,0xfe03f80,0x224489122,0xba02e80,0x22ba8aea2,0x0,0x0,0x0⟩,⟨0x820020800,0x1fc07f,0x50a142850,0xbc02f,0x50a0be82f,0x0,0x0,0x0⟩]
def rootsV4S0 : List St := (wordsV4S0.sublists.filter (okRoot 0x7ffffffff 0 0 8)).map
    (fun ws => ⟨0, 0 - sumC ws, ws⟩)
def rejectedV4S0 (s : St) : Bool :=
    !noptF noBonus 0xa69029a40 0x48028800 0xa21001240 0x7ffffffff 0 8 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wordsValidV4S0 : checkNode rawV4S0 0xa69029a40 0x48028800 0xa21001240 0x7ffffffff 0 0 8 lanesV4S0 wordsV4S0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma impossibleV4S0 : rootsV4S0.all rejectedV4S0 = true := by decide +kernel
lemma floorV4S0 : SubRefute rawV4S0 0xa69029a40 8 := by
  apply prove_submat rawV4S0 (noBonus_good (avM rawV4S0) lanesV4S0) wordsValidV4S0
  · simp [lanesV4S0]
  · simpa [rootsV4S0,rejectedV4S0] using impossibleV4S0

end CircP
end PEqualNP.Outside.V_meta_124681__k14_aux.Packed

namespace PEqualNP.Outside.V_meta_124681__k14_aux.Core
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega

def separated (t a p n : ℕ) : Bool :=
  (a.testBit p && !a.testBit n) || ((t != 0) && a.testBit n && !a.testBit p)

lemma separated_up {t u a p n : ℕ} (ht : t ≤ u)
    (h : separated t a p n = true) : separated u a p n = true := by
  unfold separated at *
  by_cases ht0 : t = 0
  · simp_all
  · have hu0 : u ≠ 0 := by omega
    simpa [ht0, hu0] using h

lemma separated_op {t a b p n : ℕ} (r : Bool)
    (h : separated t (op r a b) p n = true) :
    separated t a p n = true ∨ separated t b p n = true := by
  cases r <;> by_cases ht : t = 0 <;>
    simp only [separated, op_bit, ht, ne_eq, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.or_false, Bool.cond_true, Bool.cond_false] at *
  all_goals cases hap : a.testBit p <;> cases han : a.testBit n <;>
    cases hbp : b.testBit p <;> cases hbn : b.testBit n <;> simp_all

lemma separated_complement {m t a p n : ℕ}
    (hp : m.testBit p = true) (hn : m.testBit n = true)
    (h : separated t (a ^^^ m) p n = true) : separated (t + 1) a p n = true := by
  have ht : t + 1 ≠ 0 := by omega
  unfold separated at *
  rw [Nat.testBit_xor, Nat.testBit_xor, hp, hn] at h
  cases hap : a.testBit p <;> cases han : a.testBit n <;> simp_all

lemma Live.smallSep {m T k t p n : ℕ} {S : Finset ℕ} (hl : Live R m T k t S)
    (hmp : m.testBit p = true) (hmn : m.testBit n = true)
    (htp : T.testBit p = true) (htn : T.testBit n = false) :
    ∃ a ∈ S, separated t a p n = true := by
  induction hl with
  | stop => exact ⟨T, by simp, by simp [separated, htp, htn]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hsep⟩ := ih
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact ⟨a, by simp, separated_complement hmp hmn hsep⟩
    · exact ⟨w, by simp [hw], separated_up (by omega) hsep⟩
  | @bi k t r a b U _ _ _ ih =>
    obtain ⟨w, hw, hsep⟩ := ih
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · rcases separated_op r hsep with ha | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
    · exact ⟨w, by simp [hw], hsep⟩

def keepWire (a : ℕ) (keep : Bool) (stock : List ℕ) : List ℕ :=
  if keep then stock else stock.filter (· != a)

def atPositive (m t pos : ℕ) (stock : List ℕ) : ℕ :=
  stock.foldr (fun a rec => rec ||| (if a.testBit pos then a ^^^ m else if t == 0 then 0 else a)) 0

def coverage (m negative t : ℕ) (positive stock : List ℕ) : Bool :=
  positive.all (fun p => (atPositive m t p stock &&& negative) == negative)

def newWire (m c : ℕ) (stock : List ℕ) : Bool :=
  c != 0 && c != m && !stock.contains c

def unaryChoices (m t : ℕ) (stock : List ℕ) (stepNext : ℕ → List ℕ → Bool) : Bool :=
  t != 0 && stock.any (fun a =>
    newWire m (a ^^^ m) stock &&
      [false,true].any (fun ka => stepNext (t-1) ((a ^^^ m) :: keepWire a ka stock)))

def binaryChoices (m t : ℕ) (stock : List ℕ) (stepNext : ℕ → List ℕ → Bool) : Bool :=
  stock.any (fun a => stock.any (fun b => a < b &&
    [false,true].any (fun d => newWire m (op d a b) stock &&
     [false,true].any (fun ka => [false,true].any (fun kb =>
       stepNext t (op d a b :: keepWire a ka (keepWire b kb stock)))))))

def compactCheck (m T negative : ℕ) (positive : List ℕ) :
    ℕ → ℕ → List ℕ → Bool
  | 0, t, v => t == 0 && v.contains T
  | k+1, t, v =>
    if t == 0 && v.contains T then true else
    Nat.ble (v.length + t) (k+2) && coverage m negative t positive v &&
      (unaryChoices m t v (compactCheck m T negative positive k) ||
       binaryChoices m t v (compactCheck m T negative positive k))

lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩

def constantAt (m w : ℕ) : Bool :=
  let q := w &&& m
  q == 0 || q == m

lemma constantAt_iff (m w : ℕ) : constantAt m w = true ↔ Cst m w := by
  simp [constantAt,Cst, Bool.or_eq_true]

def aliasesAt (m w : ℕ) (stock : List ℕ) : Bool :=
  constantAt m w || stock.any (fun u => (u &&& m) == (w &&& m))

lemma aliasesAt_toC {m w : ℕ} {stock : List ℕ} (h : aliasesAt m w stock = true) :
    w &&& m ∈ C m (Im m stock.toFinset) := by
  simp only [aliasesAt,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at h
  rcases h with fixed | ⟨u,hu,eq⟩
  · exact Cst_mem ((constantAt_iff _ _).mp fixed)
  · rw [← eq]
    exact Im_mem (by simpa using hu)

inductive BudgetSol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q s : ℕ} {S : Set ℕ} : T ∈ S → BudgetSol R m T q s S
  | un {q s : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S →
      BudgetSol R m T q s (insert (a ^^^ m) S) → BudgetSol R m T (q + 1) (s + 1) S
  | bi {q s : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      BudgetSol R m T q s (insert (op d a b) S) → BudgetSol R m T (q + 1) s S

lemma BudgetSol.mono {m T q s : ℕ} {S : Set ℕ} (h : BudgetSol R m T q s S) :
    ∀ {q' s' : ℕ} {S' : Set ℕ}, q ≤ q' → s ≤ s' → S ⊆ S' → BudgetSol R m T q' s' S' := by
  induction h with
  | done h => intro q' s' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' s' S' hq hs sub
    obtain ⟨v,rfl⟩ : ∃ r,q'=r+1 := ⟨q'-1,by omega⟩
    obtain ⟨w,rfl⟩ : ∃ r,s'=r+1 := ⟨s'-1,by omega⟩
    exact .un (sub h) (ih (by omega) (by omega) (Set.insert_subset_insert sub))
  | bi h1 h2 ha _ ih =>
    intro q' s' S' hq hs sub
    obtain ⟨v,rfl⟩ : ∃ r,q'=r+1 := ⟨q'-1,by omega⟩
    exact .bi (sub h1) (sub h2) ha (ih (by omega) hs (Set.insert_subset_insert sub))

lemma BudgetSol.live {m T q b : ℕ} {S : Set ℕ} (h : BudgetSol R m T q b S) :
    ∃ k ≤ q, ∃ t ≤ b, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q b S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q b S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a ^^^ m)),?_,.un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,by omega,t,by omega,S1,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q s S d a b ha hb hal _ ih =>
    obtain ⟨k,hk,t,ht,S1,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab
        rw [op_self] at hs
        exact ⟨k,by omega,t,ht,S1,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,by omega,t,ht,S1,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
section budgetProjection

variable {m T n : ℕ} (inside : n &&& m = n)
include inside

lemma Un.projectBudget {a k t : ℕ} {S S' : Finset ℕ} (step : Un m a S S')
    (rest : BudgetSol Z0 n (T &&& n) k t (C n (Im n S'))) :
    BudgetSol Z0 n (T &&& n) (k + 1) (t + 1) (C n (Im n S)) := by
  obtain ⟨first, sub⟩ := step.sub
  refine .un (Im_mem first) (rest.mono le_rfl le_rfl (C_Im_sub sub ?_ (Set.subset_insert _ _)))
  rw [and_neg inside]
  exact Or.inl rfl

omit inside in
lemma Bi.projectBudget {a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (step : Bi R d a b S S')
    (rest : BudgetSol Z0 n (T &&& n) k t (C n (Im n S'))) :
    BudgetSol Z0 n (T &&& n) (k + 1) t (C n (Im n S)) := by
  obtain ⟨first, second, sub⟩ := step.sub
  refine .bi (d := d) (Im_mem first) (Im_mem second) (al0 _ _ _)
    (rest.mono le_rfl le_rfl (C_Im_sub sub ?_ (Set.subset_insert _ _)))
  rw [and_op]
  exact Or.inl rfl

omit inside

lemma Un.projectBudgetAlias {a k t : ℕ} {S S' : Finset ℕ} (step : Un m a S S')
    (existing : ((a ^^^ m) &&& n) ∈ C n (Im n S))
    (rest : BudgetSol Z0 n (T &&& n) k t (C n (Im n S'))) :
    BudgetSol Z0 n (T &&& n) k (t + 1) (C n (Im n S)) :=
  rest.mono le_rfl (Nat.le_succ _) (C_Im_sub step.sub.2 existing subset_rfl)

lemma Bi.projectBudgetAlias {a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (step : Bi R d a b S S')
    (existing : (op d a b &&& n) ∈ C n (Im n S))
    (rest : BudgetSol Z0 n (T &&& n) k t (C n (Im n S'))) :
    BudgetSol Z0 n (T &&& n) k t (C n (Im n S)) :=
  rest.mono le_rfl le_rfl (C_Im_sub step.sub.2.2 existing subset_rfl)

lemma Un.projectBudgetExtraSaving {a k t saved : ℕ} {S S' : Finset ℕ} (step : Un m a S S')
    (existing : ((a ^^^ m) &&& n) ∈ C n (Im n S))
    (rest : ∃ q, q + saved ≤ k ∧ BudgetSol Z0 n (T &&& n) q t (C n (Im n S'))) :
    ∃ q, q + (saved + 1) ≤ k + 1 ∧ BudgetSol Z0 n (T &&& n) q (t + 1) (C n (Im n S)) := by
  obtain ⟨q, cost, projected⟩ := rest
  exact ⟨q, by omega, step.projectBudgetAlias existing projected⟩

lemma Bi.projectBudgetExtraSaving {a b k t saved : ℕ} {d : Bool} {S S' : Finset ℕ} (step : Bi R d a b S S')
    (existing : (op d a b &&& n) ∈ C n (Im n S))
    (rest : ∃ q, q + saved ≤ k ∧ BudgetSol Z0 n (T &&& n) q t (C n (Im n S'))) :
    ∃ q, q + (saved + 1) ≤ k + 1 ∧ BudgetSol Z0 n (T &&& n) q t (C n (Im n S)) := by
  obtain ⟨q, cost, projected⟩ := rest
  exact ⟨q, by omega, step.projectBudgetAlias existing projected⟩

end budgetProjection

lemma Live.budgeted {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) :
    BudgetSol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx
    simp at hx ⊢
    tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _)
      (ih.mono le_rfl le_rfl ?_)
    intro x hx
    simp at hx ⊢
    tauto

lemma C_stepSub {m g : ℕ} {S S' : Finset ℕ} (subset : S' ⊆ insert g S) :
    C m S' ⊆ insert g (C m S) := by
  rintro x (member | constant)
  · rcases Finset.mem_insert.mp (subset member) with rfl | other
    · exact Or.inl rfl
    · exact Or.inr (Or.inl other)
  · exact Or.inr (Or.inr constant)

lemma Un.budgeted {m T a q t : ℕ} {S S' : Finset ℕ} (step : Un m a S S')
    (tail : BudgetSol Z0 m T q t (C m S')) : BudgetSol Z0 m T (q + 1) (t + 1) (C m S) :=
  .un (sub_C _ _ step.sub.1) (tail.mono le_rfl le_rfl (C_stepSub step.sub.2))

lemma Bi.budgeted {m T a b q t : ℕ} {d : Bool} {S S' : Finset ℕ} (step : Bi R d a b S S')
    (tail : BudgetSol Z0 m T q t (C m S')) : BudgetSol Z0 m T (q + 1) t (C m S) :=
  .bi (d := d) (sub_C _ _ step.sub.1) (sub_C _ _ step.sub.2.1) (al0 _ _ _)
    (tail.mono le_rfl le_rfl (C_stepSub step.sub.2.2))

def BudgetMin (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop :=
  Live R m T k t S ∧ ∀ q < k, ¬ BudgetSol Z0 m T q t (C m S)

lemma Un.budgetMin {m T a k t : ℕ} {S S' : Finset ℕ} (step : Un m a S S')
    (live : Live R m T k t S')
    (least : ∀ q < k + 1, ¬ BudgetSol Z0 m T q (t + 1) (C m S)) : BudgetMin R m T k t S' :=
  ⟨live, fun q smaller tail => least (q + 1) (by omega) (step.budgeted tail)⟩

lemma Bi.budgetMin {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (step : Bi R d a b S S')
    (live : Live R m T k t S')
    (least : ∀ q < k + 1, ¬ BudgetSol Z0 m T q t (C m S)) : BudgetMin R m T k t S' :=
  ⟨live, fun q smaller tail => least (q + 1) (by omega) (step.budgeted tail)⟩

lemma Bi.budgetFresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (step : Bi R d a b S S')
    (live : Live R m T k t S')
    (least : ∀ q < k + 1, ¬ BudgetSol Z0 m T q t (C m S)) : op d a b ∉ C m S := by
  intro existing
  refine least k (by omega) (live.budgeted.mono le_rfl le_rfl ?_)
  intro x member
  rcases Finset.mem_insert.mp (step.sub.2.2 member) with rfl | other
  · exact existing
  · exact Or.inl other

lemma BudgetSol.minimalLive {m T q b : ℕ} {S : Set ℕ}
    (solution : BudgetSol Z0 m T q b S) (constants : ({0, m} : Set ℕ) ⊆ S) :
    ∃ k ≤ q, ∃ t ≤ b, ∃ stock : Finset ℕ, (stock : Set ℕ) ⊆ S ∧ BudgetMin Z0 m T k t stock := by
  classical
  let feasible : ∃ j, BudgetSol Z0 m T j b S := ⟨q, solution⟩
  obtain ⟨k, size, t, signs, stock, subset, live⟩ := (Nat.find_spec feasible).live
  have same : k = Nat.find feasible := le_antisymm size
    (Nat.find_min' feasible (live.budgeted.mono le_rfl signs subset))
  refine ⟨k, size.trans (Nat.find_min' feasible solution), t, signs, stock, subset, ⟨live, ?_⟩⟩
  intro j hj smaller
  have inScope : C m (stock : Set ℕ) ⊆ S := by
    rintro x (inStock | constant)
    · exact subset inStock
    · exact constants constant
  exact Nat.find_min feasible (by omega) (smaller.mono le_rfl signs inScope)

section projectedBudgetMinimum
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma BudgetMin.flat (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : BudgetMin R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ BudgetSol Z0 n (T &&& n) q t (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.budgetMin hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.projectBudgetAlias (Cst_mem ((Cst_neg hn).2 hc)) hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.projectBudget hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.budgetMin hl hm).2
    have hf : op d a b ∉ U := fun h => hu.budgetFresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.projectBudgetAlias (op_cst_mem d (Or.inl hca) hu.sub.1 hu.sub.2.1) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.projectBudgetAlias (op_cst_mem d (Or.inr hcb) hu.sub.1 hu.sub.2.1) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.projectBudget hs⟩
        rw [ite_eq_right hcb]; omega
end projectedBudgetMinimum

lemma BudgetMin.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : BudgetMin R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.flat (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
lemma Un.budgetFresh {m T a k t : ℕ} {S S' : Finset ℕ} (step : Un m a S S')
    (live : Live R m T k t S')
    (least : ∀ q < k + 1, ¬ BudgetSol Z0 m T q (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro existing
  refine least k (by omega) (live.budgeted.mono le_rfl (by omega) ?_)
  intro x member
  rcases Finset.mem_insert.mp (step.sub.2 member) with rfl | other
  · exact existing
  · exact Or.inl other

lemma BudgetMin.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ},
    BudgetMin R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have step : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have h := ih (step.budgetMin hl hm).2
    have fresh : a ^^^ m ∉ U := fun e =>
      step.budgetFresh hl hm (sub_C _ _ (by simp [e]))
    have card := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem fresh] at h
    omega
  | @bi k t d a b U hn hal hl ih =>
    have step : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) :=
      ⟨hn, U, rfl, rfl, hal⟩
    have h := ih (step.budgetMin hl hm).2
    have fresh : op d a b ∉ U := fun e =>
      step.budgetFresh hl hm (sub_C _ _ (by simp [e]))
    have aCard := Finset.card_insert_le a (insert b U)
    have bCard := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem fresh] at h
    omega

def CutReady (m T t : ℕ) (Q : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  ∀ e ∈ Q, e.1 &&& m = e.1 ∧ (T &&& e.1 ≠ 0) ∧ (T &&& e.1 ≠ e.1) ∧
    ∀ k < e.2, ¬ BudgetSol Z0 e.1 (T &&& e.1) k t (C e.1 (Im e.1 S))

lemma constantCount {m : ℕ} {stock : List ℕ} (hnd : stock.Nodup) :
    stock.countP (constantAt m) = (stock.toFinset.filter (Cst m)).card := by
  rw [List.countP_eq_length_filter]
  have shape : (stock.filter (constantAt m)).toFinset = stock.toFinset.filter (Cst m) := by
    ext x; simp [constantAt_iff]
  rw [← shape,List.toFinset_card_of_nodup (List.Nodup.filter _ hnd)]

def newLaneFloors (stock : List ℕ) (output : ℕ) (lanes : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  lanes.map (fun e => (e.1, if aliasesAt e.1 output stock then e.2 else e.2-1))

lemma keepFloors {m T step t u : ℕ} {Q : List (ℕ × ℕ)} {stock : List ℕ} {S S' : Finset ℕ}
    (heq : stock.toFinset = S) (signs : u ≤ t)
    (old : CutReady m T t Q S) (shape : S' ⊆ insert step S)
    (ordinary : ∀ n, n &&& m = n → ∀ q, BudgetSol Z0 n (T &&& n) q u (C n (Im n S')) →
      BudgetSol Z0 n (T &&& n) (q+1) t (C n (Im n S))) :
    CutReady m T u (newLaneFloors stock step Q) S' := by
  intro e he
  obtain ⟨base,base_in,rfl⟩ := List.mem_map.mp he
  obtain ⟨inside,low,high,cut⟩ := old base base_in
  refine ⟨inside,low,high,?_⟩
  intro q lt tail
  by_cases hitAlias : aliasesAt base.1 step stock = true
  · simp [hitAlias] at lt
    have asOld := aliasesAt_toC hitAlias
    rw [heq] at asOld
    exact cut q lt (tail.mono le_rfl signs (C_Im_sub shape asOld subset_rfl))
  · simp [hitAlias] at lt
    exact cut (q+1) (by omega) (ordinary base.1 inside q tail)

lemma Un.compactFloors {m T a t : ℕ} {S S' : Finset ℕ} {stock : List ℕ} {Q : List (ℕ × ℕ)}
    (step : Un m a S S') (heq : stock.toFinset = S) (old : CutReady m T (t+1) Q S) :
    CutReady m T t (newLaneFloors stock (a ^^^ m) Q) S' :=
  keepFloors heq (by omega) old step.sub.2 (fun _ inside _ sat => step.projectBudget inside sat)

lemma Bi.compactFloors {m T a b t : ℕ} {d : Bool} {S S' : Finset ℕ}
    {stock : List ℕ} {Q : List (ℕ × ℕ)}
    (step : Bi R d a b S S') (heq : stock.toFinset = S) (old : CutReady m T t Q S) :
    CutReady m T t (newLaneFloors stock (op d a b) Q) S' :=
  keepFloors heq le_rfl old step.sub.2.2 (fun _ _ _ sat => step.projectBudget sat)

def compactTarget : ℕ := 1477437869
def compactRaw : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def compactInputs (m : ℕ) : Set ℕ := {x | ∃ w ∈ compactRaw, x = w &&& m}
def activeRaw (m : ℕ) (hidden : List ℕ) : List ℕ :=
  ((compactRaw.map (· &&& m)).dedup).filter (fun w => w != 0 && w != m && !hidden.contains w)

def remapTruth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: tail, x => (if x.testBit i then 1 else 0) ||| (remapTruth tail x <<< 1)

lemma remapTruth_bit (table : List ℕ) (x j : ℕ) :
    (remapTruth table x).testBit j = ((table[j]?).map x.testBit).getD false := by
  induction table generalizing j with
  | nil => simp [remapTruth]
  | cons i tail ih =>
    cases j with
    | zero =>
      cases h : x.testBit i <;> simp [remapTruth, h, Nat.testBit_shiftLeft]
    | succ j =>
      cases h : x.testBit i <;>
        simp [remapTruth, h, Nat.testBit_shiftLeft, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]

lemma remapTruth_zero (table : List ℕ) : remapTruth table 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [remapTruth_bit]
  cases table[j]? <;> simp

lemma remapTruth_op (table : List ℕ) (c : Bool) (x y : ℕ) :
    remapTruth table (op c x y) = op c (remapTruth table x) (remapTruth table y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [op_bit, remapTruth_bit, remapTruth_bit, remapTruth_bit]
  cases table[j]? <;> cases c <;> simp [op_bit]

lemma remapTruth_xor (table : List ℕ) (x y : ℕ) :
    remapTruth table (x ^^^ y) = (remapTruth table x) ^^^ (remapTruth table y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, remapTruth_bit]
  cases table[j]? <;> simp

lemma BudgetSol.reindexed {m T q s : ℕ} {S : Set ℕ} (sat : BudgetSol Z0 m T q s S) (table : List ℕ) :
    BudgetSol Z0 (remapTruth table m) (remapTruth table T) q s (remapTruth table '' S) := by
  induction sat with
  | done h => exact .done ⟨_, h, rfl⟩
  | @un q s S a ha _ ih =>
    refine .un (a := remapTruth table a) ⟨a,ha,rfl⟩ (ih.mono le_rfl le_rfl ?_)
    rintro w ⟨x,hx,rfl⟩
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      exact Set.mem_insert_iff.mpr (Or.inl (remapTruth_xor _ _ _))
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨x,h,rfl⟩)
  | @bi q s S c a b ha hb _ _ ih =>
    refine .bi (d := c) (a := remapTruth table a) (b := remapTruth table b)
      ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    rintro w ⟨x,hx,rfl⟩
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      exact Set.mem_insert_iff.mpr (Or.inl (remapTruth_op _ _ _ _))
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨x,h,rfl⟩)

lemma BudgetMin.noCopyDelete {m n T k t x : ℕ} {S : Finset ℕ}
    (best : BudgetMin R m T k t S) (inside : n &&& m = n)
    (hasWire : x ∈ S) (fixed : Cst n x)
    (trueCell : T &&& n ≠ 0) (falseCell : T &&& n ≠ n)
    (table : List ℕ) (mask : remapTruth table n = m)
    (target : remapTruth table (T &&& n) = T)
    (allowed : ∀ w ∈ S, remapTruth table (w &&& n) = 0 ∨
       remapTruth table (w &&& n) = w) : False := by
  obtain ⟨q, saved, projected⟩ := best.flat inside trueCell falseCell
  have positive : 0 < (S.filter (Cst n)).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hasWire,fixed⟩⟩
  have copied := projected.reindexed table
  rw [mask,target] at copied
  apply best.2 q (by omega)
  refine copied.mono le_rfl le_rfl ?_
  intro y hy
  obtain ⟨w,h,rfl⟩ := hy
  rcases h with h | h
  · obtain ⟨a,ha,rfl⟩ := h
    rcases allowed a (by simpa using ha) with zero | own
    · exact Or.inr (by simp [zero])
    · exact Or.inl (by simpa only [own] using ha)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact Or.inr (by rw [remapTruth_zero]; simp)
    · exact Or.inr (by rw [mask]; simp)

def mirror5To2 : List ℕ := (List.range 36).map (fun i => if i%6 = 2 then i+3 else i)
def mirror2To5 : List ℕ := (List.range 36).map (fun i => if i%6 = 5 then i-3 else i)

lemma duplicateColumns_used_together {k t : ℕ} {S : Finset ℕ}
    (minimum : BudgetMin R 68719476735 compactTarget k t S)
    (words : ∀ w ∈ S, w ∈ compactRaw) : 4363141380 ∈ S ↔ 34905131040 ∈ S := by
  constructor
  · intro left
    by_contra right
    apply minimum.noCopyDelete (n := 64356335355) (by decide) left (by decide)
      (by decide) (by decide) mirror5To2 (by decide +kernel) (by decide +kernel)
    intro w hw
    have computed : compactRaw.all (fun a => decide (a ≠ 34905131040 →
        remapTruth mirror5To2 (a &&& 64356335355) = 0 ∨ remapTruth mirror5To2 (a &&& 64356335355) = a)) = true := by
      decide +kernel
    have neq : w ≠ 34905131040 := fun e => right (e ▸ hw)
    exact (of_decide_eq_true (List.all_eq_true.mp computed w (words w hw))) neq
  · intro right
    by_contra left
    apply minimum.noCopyDelete (n := 33814345695) (by decide) right (by decide)
      (by decide) (by decide) mirror2To5 (by decide +kernel) (by decide +kernel)
    intro w hw
    have computed : compactRaw.all (fun a => decide (a ≠ 4363141380 →
        remapTruth mirror2To5 (a &&& 33814345695) = 0 ∨ remapTruth mirror2To5 (a &&& 33814345695) = a)) = true := by
      decide +kernel
    have neq : w ≠ 4363141380 := fun e => left (e ▸ hw)
    exact (of_decide_eq_true (List.all_eq_true.mp computed w (words w hw))) neq

def rawImages (m : ℕ) (raw : List ℕ) : Set ℕ :=
  {x | ∃ w ∈ raw, x = w &&& m}

def CompactImpOn (raw : List ℕ) (m lower : ℕ) : Prop :=
  ∀ q < lower, ∀ t, ¬ BudgetSol Z0 m (compactTarget &&& m) q t (C m (rawImages m raw))

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
lemma BudgetMin.packedBuild {m T k t : ℕ} {S : Finset ℕ}
    (minimal : BudgetMin Z0 m T k t S) : build (bopM m) (uopM m) T k S := by
  obtain ⟨live,least⟩ := minimal
  induction live with
  | stop => simp [build]
  | @un k t a U live ih =>
    have step : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U,rfl,rfl⟩
    have fresh := step.budgetFresh live least
    have nz : a ^^^ m ≠ 0 := fun eq => fresh (Or.inr (by simp [eq]))
    have nf : a ^^^ m ≠ m := fun eq => fresh (Or.inr (by simp [eq]))
    refine Or.inr (Or.inr ⟨a,by simp,a ^^^ m,?_,?_⟩)
    · refine Finset.mem_filter.mpr ⟨?_,nz,nf⟩
      exact Finset.mem_singleton.mpr (Nat.xor_comm _ _)
    · apply build_subset (ih (step.budgetMin live least).2)
      intro x hx
      simp at hx ⊢
      tauto
  | @bi k t d a b U diff ok live ih =>
    have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) :=
      ⟨diff,U,rfl,rfl,ok⟩
    have fresh := step.budgetFresh live least
    have nz : op d a b ≠ 0 := fun eq => fresh (Or.inr (by simp [eq]))
    have nf : op d a b ≠ m := fun eq => fresh (Or.inr (by simp [eq]))
    refine Or.inr (Or.inl ⟨a,by simp,b,by simp,diff,op d a b,?_,?_⟩)
    · have hm : op d a b = a &&& b ∨ op d a b = a ||| b := by cases d <;> simp [op]
      simpa only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,nz,nf,and_true] using And.intro hm (And.intro nz nf)
    · apply build_subset (ih (step.budgetMin live least).2)
      intro x hx
      simp at hx ⊢
      tauto

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
lemma compactOfRaw {raw : List ℕ} {m k : ℕ} (targetNonzero : compactTarget &&& m ≠ 0)
    (targetNonfull : compactTarget &&& m ≠ m) (excluded : SubRefute raw m k) :
    CompactImpOn raw m (k+1) := by
  intro q hq tBudget solution
  obtain ⟨n,hn,t,_,S,includes,minimal⟩ := solution.minimalLive (fun _ h => Or.inr h)
  have inside : ∀ x ∈ S, x &&& m = x := by
    intro x hx
    rcases includes hx with ⟨w,hw,rfl⟩ | c
    · simp [Nat.and_assoc]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at c
      rcases c with rfl | rfl <;> simp
  obtain ⟨nz,nf⟩ := minimal.proper (by simp [Nat.and_assoc]) targetNonzero targetNonfull inside
  apply excluded
  apply build_mono (build_subset minimal.packedBuild ?_) (by omega)
  intro x hx
  have xnz : x ≠ 0 := fun h => nz (h ▸ hx)
  have xnf : x ≠ m := fun h => nf (h ▸ hx)
  rcases includes hx with ⟨w,hw,rfl⟩ | c
  · refine Finset.mem_filter.mpr ⟨?_,xnz,xnf⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (show w ∈ raw from hw))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at c
    rcases c with rfl | rfl <;> contradiction

structure CutSpec where
  mask : ℕ
  lower : ℕ
  words : List ℕ

def cutFits (K : ℕ) (cut : CutSpec) (stock : List ℕ) : Bool :=
  decide (K < stock.countP (constantAt cut.mask) + cut.lower) &&
    stock.all (fun w => constantAt cut.mask w ||
      cut.words.any (fun r => (r &&& cut.mask) == (w &&& cut.mask)))

def marksValid (m : ℕ) (mark : ℕ × ℕ) : Prop :=
  m.testBit mark.1 = true ∧ m.testBit mark.2 = true ∧
  (compactTarget &&& m).testBit mark.1 = true ∧ (compactTarget &&& m).testBit mark.2 = false

def stillPossible (K : ℕ) (cuts : List CutSpec) (marks : List (ℕ × ℕ)) (stock : List ℕ) : Bool :=
  (stock.contains 4363141380 == stock.contains 34905131040) &&
    (marks.all (fun p => stock.any (fun w => separated 1 w p.1 p.2))) &&
    !(cuts.any (fun e => cutFits K e stock))

lemma fullFloorFromCuts {K : ℕ} {cuts : List CutSpec} {marks : List (ℕ × ℕ)}
    (lanes : ∀ e ∈ cuts, e.mask &&& 68719476735 = e.mask ∧
      compactTarget &&& e.mask ≠ 0 ∧ compactTarget &&& e.mask ≠ e.mask ∧
      CompactImpOn e.words e.mask e.lower)
    (valid : ∀ p ∈ marks, marksValid 68719476735 p)
    (cleared : (activeRaw 68719476735 []).sublists.any (stillPossible K cuts marks) = false) :
    CompactImpOn compactRaw 68719476735 (K+1) := by
  intro q hq s sat
  obtain ⟨k,hk,t,_,S,inRoot,best⟩ := sat.minimalLive (fun _ member => Or.inr member)
  have value : compactTarget &&& 68719476735 = compactTarget := by decide
  have masked : ∀ x ∈ S, x &&& 68719476735 = x := by
    intro x hx
    rcases inRoot hx with ⟨w,hw,rfl⟩ | c
    · simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at c
      rcases c with rfl | rfl <;> decide
  obtain ⟨nozero,nofull⟩ := best.proper (by decide) (by decide) (by decide) masked
  have allRaw : ∀ x ∈ S, x ∈ compactRaw := by
    intro x hx
    rcases inRoot hx with ⟨w,hw,rfl⟩ | c
    · have checked : compactRaw.all (fun w => (w &&& 68719476735) == w) = true := by decide +kernel
      rw [Nat.beq_eq.mp (List.all_eq_true.mp checked w hw)]
      exact hw
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at c
      rcases c with rfl | rfl
      · exact (nozero hx).elim
      · exact (nofull hx).elim
  have hS : ∀ x ∈ S, x ∈ activeRaw 68719476735 [] := by
    intro x hx
    have hz : x ≠ 0 := fun e => nozero (e ▸ hx)
    have hn : x ≠ 68719476735 := fun e => nofull (e ▸ hx)
    simp only [activeRaw, List.mem_filter, List.mem_dedup, List.mem_map]
    refine ⟨⟨x, allRaw x hx,masked x hx⟩,?_⟩
    simp [hz,hn]
  let words := (activeRaw 68719476735 []).filter (fun x => decide (x ∈ S))
  have correct : words.toFinset = S := by
    ext x
    simp only [words,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨hS x h,h⟩⟩
  have unique : words.Nodup := by
    unfold words activeRaw
    exact List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_dedup _))
  have sub : words ∈ (activeRaw 68719476735 []).sublists := List.mem_sublists.mpr List.filter_sublist
  have coupled : (words.contains 4363141380 == words.contains 34905131040) = true := by
    apply beq_iff_eq.mpr
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_eq_mem,decide_eq_true_eq]
    rw [← List.mem_toFinset, ← List.mem_toFinset, correct]
    exact duplicateColumns_used_together (value ▸ best) allRaw
  have cover : (marks.all (fun p => words.any (fun w => separated 1 w p.1 p.2))) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨pIn,qIn,positive,negative⟩ := valid p hp
    obtain ⟨w,hw,sep⟩ := best.1.smallSep pIn qIn positive negative
    refine List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp (correct.symm ▸ hw),?_⟩
    cases t with
    | zero => exact separated_up (by decide) sep
    | succ t => simpa [separated] using sep
  have found : cuts.any (fun e => cutFits K e words) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro absent
    have still : stillPossible K cuts marks words = true := by
      unfold stillPossible
      rw [coupled,cover,absent]
      rfl
    exact Bool.false_ne_true (cleared.symm.trans (List.any_eq_true.mpr ⟨words,sub,still⟩))
  obtain ⟨e,he,hpass⟩ := List.any_eq_true.mp found
  obtain ⟨inArea,yes,no,floor⟩ := lanes e he
  simp only [cutFits, Bool.and_eq_true] at hpass
  obtain ⟨bound,context⟩ := hpass
  have count : K < (S.filter (Cst e.mask)).card + e.lower := by
    simpa only [constantCount unique,correct] using of_decide_eq_true bound
  have projectedValue : (compactTarget &&& 68719476735) &&& e.mask = compactTarget &&& e.mask := by
    rw [Nat.and_assoc,Nat.and_comm 68719476735 e.mask,inArea]
  obtain ⟨r,cost,proj⟩ := best.flat inArea (by rwa [projectedValue]) (by rwa [projectedValue])
  rw [projectedValue] at proj
  apply floor r (by omega) t
  refine proj.mono le_rfl le_rfl ?_
  intro y hy
  rcases hy with ⟨x,hx,rfl⟩ | existing
  ·
    have yesContext := List.all_eq_true.mp context x (List.mem_toFinset.mp (correct.symm ▸ hx))
    have app : Cst e.mask x ∨ e.words.any (fun u => (u &&& e.mask) == (x &&& e.mask)) = true := by
      simpa only [Bool.or_eq_true,constantAt_iff] using yesContext
    rcases app with h | h
    · exact Or.inr (h.elim (fun z => Or.inl z) (fun z => Or.inr z))
    · obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp h
      exact Or.inl ⟨u,hu,(Nat.beq_eq.mp eq).symm⟩
  · exact Or.inr existing

lemma CompactImpOn.reindexed {a b L : ℕ} {fromWords toWords : List ℕ} (transfer : List ℕ)
    (hm : remapTruth transfer a = b)
    (ht : remapTruth transfer (compactTarget &&& a) = compactTarget &&& b)
    (hr : (fromWords.map (fun w => remapTruth transfer (w &&& a))).toFinset ⊆
      (toWords.map (fun w => w &&& b)).toFinset)
    (bound : CompactImpOn toWords b L) : CompactImpOn fromWords a L := by
  intro q hq t sat
  have moved := sat.reindexed transfer
  rw [hm, ht] at moved
  refine bound q hq t (moved.mono le_rfl le_rfl ?_)
  rintro y ⟨x,hx,rfl⟩
  change x ∈ rawImages a fromWords ∪ {0, a} at hx
  rcases hx with hx | hx
  · obtain ⟨w,hw,rfl⟩ := hx
    have hva := hr (List.mem_toFinset.mpr (List.mem_map_of_mem hw))
    rcases List.mem_map.mp (List.mem_toFinset.mp hva) with ⟨u,hu,eq⟩
    exact .inl ⟨u,hu,eq.symm⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact .inr (by rw [remapTruth_zero]; simp)
    · exact .inr (by rw [hm]; simp)

def fixedCuts : List CutSpec := [⟨528222175, 12, [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520]⟩, ⟨869216307, 10, [63, 258048, 16515072, 1056964608, 1090785345, 2181570690, 17452565520, 34905131040]⟩, ⟨732695275, 10, [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 34905131040]⟩, ⟨869216307, 11, [63, 16515072, 1056964608, 1090785345, 2181570690, 17452565520]⟩, ⟨66521665405, 11, [63, 4032, 1056964608, 1090785345, 8726282760, 17452565520]⟩, ⟨44711451241, 10, [63, 4032, 258048, 1056964608, 1090785345, 8726282760, 34905131040]⟩, ⟨54774414528, 10, [4032, 258048, 16515072, 1090785345, 17452565520, 34905131040]⟩, ⟨62159588985, 10, [63, 4032, 1056964608, 1090785345, 8726282760, 34905131040]⟩, ⟨62159588985, 10, [63, 1056964608, 67645734912, 1090785345, 8726282760, 34905131040]⟩, ⟨732868651, 10, [63, 16515072, 1056964608, 1090785345, 2181570690, 34905131040]⟩]
def markedPairs : List (ℕ × ℕ) := [(19, 31), (15, 9), (3, 4), (2, 1), (2, 32), (27, 33), (8, 9), (7, 10), (8, 20), (13, 31), (3, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compiledLower
    (view0 : CompactImpOn [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520] 528222175 12)
    (view1 : CompactImpOn [63, 258048, 16515072, 1056964608, 1090785345, 2181570690, 17452565520, 34905131040] 869216307 10)
    (view2 : CompactImpOn [63, 16515072, 1056964608, 1090785345, 2181570690, 17452565520] 869216307 11)
    (view3 : CompactImpOn [63, 4032, 1056964608, 1090785345, 8726282760, 17452565520] 66521665405 11)
    (view4 : CompactImpOn [63, 4032, 258048, 1056964608, 1090785345, 8726282760, 34905131040] 44711451241 10)
    (view5 : CompactImpOn [4032, 258048, 16515072, 1090785345, 17452565520, 34905131040] 54774414528 10)
    (view6 : CompactImpOn [63, 4032, 1056964608, 1090785345, 8726282760, 34905131040] 62159588985 10)
    (view7 : CompactImpOn [63, 16515072, 1056964608, 1090785345, 2181570690, 34905131040] 732868651 10) : CompactImpOn compactRaw 68719476735 14 := by
  apply fullFloorFromCuts (K := 13) (cuts := fixedCuts) (marks := markedPairs)
  · intro c member
    simp only [fixedCuts,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, by decide, view0⟩
    · exact ⟨by decide, by decide, by decide, view1⟩
    · exact ⟨by decide, by decide, by decide, CompactImpOn.reindexed [7, 6, 36, 36, 9, 11, 36, 36, 36, 36, 36, 36, 1, 0, 36, 36, 3, 5, 19, 18, 36, 36, 21, 23, 25, 24, 36, 36, 27, 29, 36, 36, 36, 36, 36, 36] (by decide +kernel) (by decide +kernel) (by decide +kernel) view1⟩
    · exact ⟨by decide, by decide, by decide, view2⟩
    · exact ⟨by decide, by decide, by decide, view3⟩
    · exact ⟨by decide, by decide, by decide, view4⟩
    · exact ⟨by decide, by decide, by decide, view5⟩
    · exact ⟨by decide, by decide, by decide, view6⟩
    · exact ⟨by decide, by decide, by decide, CompactImpOn.reindexed [5, 36, 36, 3, 4, 0, 35, 36, 36, 33, 34, 30, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 29, 36, 36, 27, 28, 24, 11, 36, 36, 9, 10, 6] (by decide +kernel) (by decide +kernel) (by decide +kernel) view6⟩
    · exact ⟨by decide, by decide, by decide, view7⟩

  · intro p hp
    have checked : markedPairs.all (fun p =>
      (68719476735 : ℕ).testBit p.1 && (68719476735 : ℕ).testBit p.2 &&
      compactTarget.testBit p.1 && !compactTarget.testBit p.2) = true := by decide +kernel
    simpa [marksValid,compactTarget,Bool.and_eq_true,and_assoc] using List.all_eq_true.mp checked p hp
  · decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
def countsAsNot (g : Gate) : Bool :=
  @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not)

lemma ex_budget_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → BudgetSol Z0 m T gs.length ((gs.filter countsAsNot).length) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → BudgetSol Z0 m T (g :: gs).length (((g :: gs).filter countsAsNot).length) S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) (by simp only [List.filter_cons]; split <;> simp) subset_rfl
    have go : BudgetSol Z0 m T gs.length ((gs.filter countsAsNot).length) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · simp only [List.filter_cons, show countsAsNot ⟨GateOp.and, l⟩ = false from rfl, if_false]
      match l with
        | [] => exact stay hm
        | [i] => exact stay (rd i)
        | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · simp only [List.filter_cons, show countsAsNot ⟨GateOp.or, l⟩ = false from rfl, if_false]
      match l with
        | [] => exact stay h0
        | [i] => exact stay (rd i)
        | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · simp only [List.filter_cons, show countsAsNot ⟨GateOp.not, l⟩ = true from rfl, if_true, List.length_cons]
      match l with
        | [] => exact stay hm
        | i :: _ => exact .un (rd i) go

lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

def fullArea : ℕ := 68719476735
def targetFunction (i j : Fin 6) : Bool := compactTarget.testBit (6 * i.val + j.val)
def cellPair (c : ℕ) : Fin 6 × Fin 6 := (⟨(c/6)%6, by omega⟩, ⟨c%6, by omega⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cellBits : ∀ c : Fin 36,
    compactRaw.map (fun w => w.testBit c.val) =
      PEqualNP.Represents.oneEach (cellPair c.val).1 (cellPair c.val).2 ∧
    targetFunction (cellPair c.val).1 (cellPair c.val).2 = compactTarget.testBit c.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedCircuit (D : Circuit) (fan : FanInTwo D)
    (evaluates : PEqualNP.Represents.Represents targetFunction D) :
    BudgetSol Z0 fullArea (compactTarget &&& fullArea) D.size
      (PEqualNP.NotBracket.notCount D) (C fullArea (compactInputs fullArea)) := by
  obtain ⟨gates, out⟩ := D
  let init := compactRaw.map (· &&& fullArea)
  have hinit_sub : ∀ x ∈ init, x &&& fullArea = x := by
    intro x hx
    simp only [init,List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc,Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C fullArea (compactInputs fullArea) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨w, hw, rfl⟩
  have hout : (ex fullArea gates init).getD out 0 = compactTarget &&& fullArea := by
    have hsub : ∀ x ∈ ex fullArea gates init, x &&& fullArea = x := ex_sub fullArea hinit_sub
    have e := getD_mem (S := {x | x &&& fullArea = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq
    intro k
    have e1 := congrArg (fun x => x.testBit k) e
    simp only [Nat.testBit_and] at e1
    rw [← e1]
    cases hk : fullArea.testBit k with
    | false => simp [Nat.testBit_and, hk]
    | true =>
      simp only [Nat.testBit_and, hk, Bool.and_true]
      rw [← getD_map, ex_bit fullArea hk gates init fan]
      have bound : k < 36 := by
        by_contra! large
        have small : fullArea < 2^k := lt_of_lt_of_le (show fullArea < 2^36 by decide)
          (Nat.pow_le_pow_right (by decide) large)
        rw [Nat.testBit_lt_two_pow small] at hk
        contradiction
      have inputs : init.map (fun w => w.testBit k) =
          PEqualNP.Represents.oneEach (cellPair k).1 (cellPair k).2 := by
        simpa [init,List.map_map,Function.comp_def,Nat.testBit_and,hk] using (cellBits ⟨k,bound⟩).1
      rw [inputs]
      have h := evaluates (cellPair k).1 (cellPair k).2
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) _).getD out false = _ at h
      exact h.trans (cellBits ⟨k,bound⟩).2
  exact ex_budget_sol fullArea gates init (C fullArea (compactInputs fullArea)) hinit_mem
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out,hout⟩

def maskValue (i j : Fin 6) := (1477437869 : ℕ).testBit (6*i.val+j.val)

def witness : Circuit := ⟨[⟨.or, [8, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [13, 18]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [15, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [23, 24]⟩], 25⟩

theorem witnessFit : FanInTwo witness := by
  intro g h
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witnessReads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witnessEval : PEqualNP.Represents.Represents maskValue witness := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactFromViews
    (view0 : CompactImpOn [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520] 528222175 12)
    (view1 : CompactImpOn [63, 258048, 16515072, 1056964608, 1090785345, 2181570690, 17452565520, 34905131040] 869216307 10)
    (view2 : CompactImpOn [63, 16515072, 1056964608, 1090785345, 2181570690, 17452565520] 869216307 11)
    (view3 : CompactImpOn [63, 4032, 1056964608, 1090785345, 8726282760, 17452565520] 66521665405 11)
    (view4 : CompactImpOn [63, 4032, 258048, 1056964608, 1090785345, 8726282760, 34905131040] 44711451241 10)
    (view5 : CompactImpOn [4032, 258048, 16515072, 1090785345, 17452565520, 34905131040] 54774414528 10)
    (view6 : CompactImpOn [63, 4032, 1056964608, 1090785345, 8726282760, 34905131040] 62159588985 10)
    (view7 : CompactImpOn [63, 16515072, 1056964608, 1090785345, 2181570690, 34905131040] 732868651 10) : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness,witnessFit,witnessReads,by decide +kernel,witnessEval⟩,?_⟩
  intro C fan _ outputs
  by_contra! below
  exact compiledLower view0 view1 view2 view3 view4 view5 view6 view7 C.size below (PEqualNP.NotBracket.notCount C) (packedCircuit C fan outputs)

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
lemma buildIntoBudget {m T k : ℕ} {S : Finset ℕ}
    (h : build (bopM m) (uopM m) T k S) :
    ∃ t, BudgetSol Z0 m T k t (S : Set ℕ) := by
  induction k generalizing S with
  | zero => exact ⟨0,.done h⟩
  | succ k ih =>
    rcases h with h | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · obtain ⟨t,h⟩ := ih h
      exact ⟨t,h.mono (by omega) le_rfl subset_rfl⟩
    · have tagged : z = a &&& b ∨ z = a ||| b :=
        Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 |>.imp id Finset.mem_singleton.mp
      obtain ⟨t,h⟩ := ih tail
      rcases tagged with rfl | rfl
      · refine ⟨t,.bi (d := false) ha hb (al0 _ _ _) ?_⟩
        change BudgetSol Z0 m T k t (insert (a &&& b) (S : Set ℕ))
        simpa only [Finset.coe_insert] using h
      · refine ⟨t,.bi (d := true) ha hb (al0 _ _ _) ?_⟩
        change BudgetSol Z0 m T k t (insert (a ||| b) (S : Set ℕ))
        simpa only [Finset.coe_insert] using h
    · have eq : z = a ^^^ m := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1).trans (Nat.xor_comm _ _)
      obtain ⟨t,h⟩ := ih tail
      subst z
      exact ⟨t+1,.un ha (by simpa only [Finset.coe_insert] using h)⟩

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
lemma rawToPacked {m k : ℕ} {raw : List ℕ} (h : CompactImpOn raw m (k+1)) : SubRefute raw m k := by
  intro buildPossible
  obtain ⟨t,sat⟩ := buildIntoBudget buildPossible
  apply h k (by omega) t
  refine sat.mono le_rfl le_rfl ?_
  intro x hx
  change x ∈ avM raw m at hx
  obtain ⟨seen,_,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp seen)
  exact Or.inl ⟨w,hw,eq.symm⟩

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
lemma borrowFirst : SubRefute rawV0 255591375 9 := by
  have base : CompactImpOn rawV1 869216307 10 :=
    compactOfRaw (by decide) (by decide) floorV1
  have transported : CompactImpOn [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760] 255591375 10 :=
    CompactImpOn.reindexed [7, 6, 36, 36, 9, 8, 36, 36, 36, 36, 36, 36, 1, 0, 36, 36, 3, 2, 19, 18, 36, 36, 21, 20, 25, 24, 36, 36, 27, 26, 36, 36, 36, 36, 36, 36] (by decide +kernel) (by decide +kernel) (by decide +kernel) base
  have done := rawToPacked transported
  unfold SubRefute at done ⊢
  exact (show avM [63, 4032, 16515072, 1056964608, 1090785345, 2181570690, 8726282760] 255591375 = avM rawV0 255591375 by decide +kernel) ▸ done

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
lemma wholeView0 : CompactImpOn rawV0 528222175 12 :=
  compactOfRaw (by decide) (by decide) (floorV0 borrowFirst floorV0d1 floorV10 floorV11 floorV12Strong floorV0d5 floorV0d6 floorV0d7)

def activeRawOn (m : ℕ) (bank : List ℕ) : List ℕ :=
  ((bank.map (· &&& m)).dedup).filter (fun w => w != 0 && w != m)

def stillPossibleOn (K : ℕ) (cuts : List CutSpec) (marks : List (ℕ × ℕ)) (stock : List ℕ) : Bool :=
    (marks.all (fun p => stock.any (fun w => separated 1 w p.1 p.2))) &&
    !(cuts.any (fun e => cutFits K e stock))

lemma scopeFloorFromCuts {m K : ℕ} {bank : List ℕ} {cuts : List CutSpec} {marks : List (ℕ × ℕ)}
    (hasTrue : compactTarget &&& m ≠ 0) (hasFalse : compactTarget &&& m ≠ m)
    (lanes : ∀ e ∈ cuts, e.mask &&& m = e.mask ∧
      compactTarget &&& e.mask ≠ 0 ∧ compactTarget &&& e.mask ≠ e.mask ∧
      CompactImpOn e.words e.mask e.lower)
    (valid : ∀ p ∈ marks, marksValid m p)
    (cleared : (activeRawOn m bank).sublists.any (stillPossibleOn K cuts marks) = false) :
    CompactImpOn bank m (K+1) := by
  intro q hq s sat
  obtain ⟨k,hk,t,_,S,inRoot,best⟩ := sat.minimalLive (fun _ member => Or.inr member)
  have masked : ∀ x ∈ S, x &&& m = x := by
    intro x hx
    rcases inRoot hx with ⟨w,hw,rfl⟩ | c
    · simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at c
      rcases c with rfl | rfl <;> simp
  obtain ⟨nozero,nofull⟩ := best.proper (by simp [Nat.and_assoc]) hasTrue hasFalse masked
  have hS : ∀ x ∈ S, x ∈ activeRawOn m bank := by
    intro x hx
    have hz : x ≠ 0 := fun e => nozero (e ▸ hx)
    have hn : x ≠ m := fun e => nofull (e ▸ hx)
    rcases inRoot hx with data | c
    · obtain ⟨w,hw,eq⟩ := data
      simp only [activeRawOn, List.mem_filter, List.mem_dedup, List.mem_map]
      exact ⟨⟨w,hw,eq.symm⟩, by simp [hz,hn]⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at c
      rcases c with rfl | rfl <;> contradiction
  let words := (activeRawOn m bank).filter (fun x => decide (x ∈ S))
  have correct : words.toFinset = S := by
    ext x
    simp only [words,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨hS x h,h⟩⟩
  have unique : words.Nodup := by
    unfold words activeRawOn
    exact List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_dedup _))
  have sub : words ∈ (activeRawOn m bank).sublists := List.mem_sublists.mpr List.filter_sublist
  have cover : (marks.all (fun p => words.any (fun w => separated 1 w p.1 p.2))) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨pIn,qIn,positive,negative⟩ := valid p hp
    obtain ⟨w,hw,sep⟩ := best.1.smallSep pIn qIn positive negative
    refine List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp (correct.symm ▸ hw),?_⟩
    cases t with
    | zero => exact separated_up (by decide) sep
    | succ t => simpa [separated] using sep
  have found : cuts.any (fun e => cutFits K e words) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro absent
    have still : stillPossibleOn K cuts marks words = true := by
      unfold stillPossibleOn
      rw [cover,absent]
      rfl
    exact Bool.false_ne_true (cleared.symm.trans (List.any_eq_true.mpr ⟨words,sub,still⟩))
  obtain ⟨e,he,hpass⟩ := List.any_eq_true.mp found
  obtain ⟨inArea,yes,no,floor⟩ := lanes e he
  simp only [cutFits, Bool.and_eq_true] at hpass
  obtain ⟨bound,context⟩ := hpass
  have count : K < (S.filter (Cst e.mask)).card + e.lower := by
    simpa only [constantCount unique,correct] using of_decide_eq_true bound
  have projectedValue : (compactTarget &&& m) &&& e.mask = compactTarget &&& e.mask := by
    rw [Nat.and_assoc,Nat.and_comm m e.mask,inArea]
  obtain ⟨r,cost,proj⟩ := best.flat inArea (by rwa [projectedValue]) (by rwa [projectedValue])
  rw [projectedValue] at proj
  apply floor r (by omega) t
  refine proj.mono le_rfl le_rfl ?_
  intro y hy
  rcases hy with ⟨x,hx,rfl⟩ | existing
  ·
    have yesContext := List.all_eq_true.mp context x (List.mem_toFinset.mp (correct.symm ▸ hx))
    have app : Cst e.mask x ∨ e.words.any (fun u => (u &&& e.mask) == (x &&& e.mask)) = true := by
      simpa only [Bool.or_eq_true,constantAt_iff] using yesContext
    rcases app with h | h
    · exact Or.inr (h.elim (fun z => Or.inl z) (fun z => Or.inr z))
    · obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp h
      exact Or.inl ⟨u,hu,(Nat.beq_eq.mp eq).symm⟩
  · exact Or.inr existing

def rawSetV4 : List ℕ := [63, 4032, 258048, 1056964608, 1090785345, 8726282760, 34905131040]
def leavesV4 : List CutSpec := [⟨44711451200, 9, PEqualNP.Outside.V_meta_124681__k14_aux.Packed.rawV4S0⟩]
def marksV4 : List (ℕ × ℕ) := [(3, 33)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lowerV4 : CompactImpOn rawSetV4 44711451241 10 := by
  apply scopeFloorFromCuts (K := 9) (cuts := leavesV4) (marks := marksV4) (by decide) (by decide)
  · intro e he
    simp only [leavesV4,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl
    · exact ⟨by decide, by decide, by decide, compactOfRaw (by decide) (by decide) PEqualNP.Outside.V_meta_124681__k14_aux.Packed.floorV4S0⟩

  · intro e he
    have check : marksV4.all (fun p => (44711451241 : ℕ).testBit p.1 &&
       (44711451241 : ℕ).testBit p.2 && (compactTarget &&& 44711451241).testBit p.1 &&
       !(compactTarget &&& 44711451241).testBit p.2) = true := by decide +kernel
    have h := List.all_eq_true.mp check e he
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
    exact ⟨a,b,c,d⟩
  · decide +kernel

open PEqualNP.Outside.V_meta_124681__k14_aux.Packed in
theorem assembledExact  : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  apply exactFromViews wholeView0
  · exact compactOfRaw (by decide) (by decide) floorV1
  · exact compactOfRaw (by decide) (by decide) floorV2
  · exact compactOfRaw (by decide) (by decide) floorV3
  · exact lowerV4
  · exact compactOfRaw (by decide) (by decide) floorV5
  · exact compactOfRaw (by decide) (by decide) floorV6
  · exact compactOfRaw (by decide) (by decide) floorV7

end PEqualNP.Outside.V_meta_124681__k14_aux.Core


namespace PEqualNP.Outside.V_meta_124681__k14

theorem methodDonorExact : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C →
  14 ≤ C.size) :=
  PEqualNP.Outside.V_meta_124681__k14_aux.Core.assembledExact


def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [8, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [13, 18]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [15, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [23, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_124681__k14

theorem PEqualNP.Outside.V_meta_124681__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1477437869 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124681__k14.methodWitness, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.V_meta_124681__k14.methodWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
    all_goals rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro C hf hb _ hr
    exact PEqualNP.Outside.V_meta_124681__k14.methodDonorExact.2 C hf hb hr
