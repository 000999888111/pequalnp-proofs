import PEqualNP.Defs.NotBracket
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124731__k14_aux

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
def TARGET_FULL : ℕ := 3593214148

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (3593214148 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K))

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

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  exact hRoots l hl_root zs hzs_le hpor'

theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : a = true := boolAndL (boolAndL h)
theorem boolAnd41 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : b = true := boolAndR (boolAndL h)
theorem boolAnd42 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : c = true := boolAndL (boolAndR h)
theorem boolAnd43 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : d = true := boolAndR (boolAndR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  let L1 := (avList M A).map (permGateWord xs)
  let L2 := avList M' A'
  L1.all (fun x => L2.contains x) && L2.all (fun x => L1.contains x)

theorem mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', land_eq]
  have hne : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro h he; subst he; simp at h
    · intro h; cases hb : a.beq b
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
  simp only [hne]

theorem transportAFast (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportA xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem projectionRoot {M D K k : ℕ} {A : List ℕ} {lanes : List (ℕ × ℕ)}
    (hsub : D &&& M = D)
    (h0 : (TARGET_FULL &&& M) &&& D ≠ 0)
    (h1 : (TARGET_FULL &&& M) &&& D ≠ D)
    (hc : K ≤ k + ((avMA M A).filter (fun w => isFlatOn D w = true)).card)
    (hp : (D, k + 1) ∈ lanes)
    (hl : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) : RootFree M A K A := by
  intro zs S hlen hs hreq hpor
  have heq : S = avMA M A := Finset.Subset.antisymm hs (by
    intro w hw
    obtain ⟨⟨u, hu, rfl⟩, _⟩ := (show (∃ u ∈ A, u &&& M = w) ∧ w ≠ 0 ∧ w ≠ M by
      simpa only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] using hw)
    exact hreq u hu)
  subst S
  have hav : ∀ w ∈ avMA M A, inAvailM D (avMA D A) (w &&& D) := by
    intro w hw
    obtain ⟨⟨a, ha, rfl⟩, _⟩ := (show (∃ a ∈ A, a &&& M = w) ∧ w ≠ 0 ∧ w ≠ M by
      simpa only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] using hw)
    rw [Nat.and_assoc, Nat.and_comm M D, hsub]
    by_cases hz : a &&& D = 0
    · exact Or.inl hz
    by_cases ho : a &&& D = D
    · exact Or.inr (Or.inl ho)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨a, ha, rfl⟩), hz, ho⟩))
  obtain ⟨m, hc', hb⟩ := liveTrace_proj_submat hsub h0 h1 zs (avMA M A) (avMA D A) (livePor_to_trace hpor) hav
  rw [Nat.and_assoc, Nat.and_comm M D, hsub] at hb
  have href : SubRefuteFrom D A k := by simpa using hl (D, k + 1) hp
  exact href (build_mono hb (by omega))

theorem rootFreeComputed {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {input : List W}
    (hchkA : checkNodeA M target ngoal m60 guard binit K lanes input A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := input
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((input).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ input, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ input, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = input := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem noptF_step1 (cell target ngoal m60 guard k : ℕ) (st0 : St)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsL cell m60 guard (k + 2) st0).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    !noptF cell target ngoal m60 guard (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

theorem prove_rootFreeExactStep1 {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {input : List W}
    (hchk : checkNodeA M target ngoal m60 guard binit (k + 3) lanes input A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (h1 : !isGoalW target (input) = true)
    (h2 : (kidsL M m60 guard (k + 2) ⟨0, Nat.sub binit (sumC (input)), input⟩).all
      (fun s => !noptF M target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    RootFree M A (k + 3) A := by
  apply prove_rootFreeExact hchk hL
  dsimp only
  split_ifs
  · exact noptF_step1 M target ngoal m60 guard k _ h1 h2
  · rfl

def wZ0 : W := ⟨7,7,219,4,220,0,0,0⟩
def wZ1 : W := ⟨448,504,292,216,220,0,0,0⟩
def wZ2 : W := ⟨65,56,73,48,113,0,0,0⟩
def wZ3 : W := ⟨130,448,146,320,338,0,0,0⟩
def wZ4 : W := ⟨260,7,292,3,291,0,0,0⟩
def wZ5 : W := ⟨448,32736,135300,28512,159588,0,0,0⟩
def wZ6 : W := ⟨28672,1015808,811800,229376,254744,1,0,1⟩
def wZ7 : W := ⟨4161,1016800,33825,984000,985025,0,0,0⟩
def wZ8 : W := ⟨8322,31744,338250,21504,349514,0,0,0⟩
def wZ9 : W := ⟨16644,31,676500,11,676491,0,0,0⟩
def wZ10 : W := ⟨7,31,101475,28,101500,0,0,0⟩
def wZ11 : W := ⟨29,1023,7889003452832775,1016,7889003452833784,262144,0,262144⟩
def wZ12 : W := ⟨7602176,0xfffff00000,0x300c0300c0300c0,893150822400,0x300c0cff3f300c0,1,0,1⟩
def wZ13 : W := ⟨486539264,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,4096,0,4096⟩
def wZ14 : W := ⟨17043457,1073740800,0x405014050140501,803993600,0x40501406febf901,64,0,64⟩
def wZ15 : W := ⟨68173828,0x3ff00000003ff,81144035514851400,0x3b700000003b7,82110506235667383,0,0,0⟩
def wZ16 : W := ⟨272695312,0xffc000000000000,0x290a4290a4290a4,0xd6c000000000000,0xd6ca4290a4290a4,266240,0,266240⟩
def wZ17 : W := ⟨2816,4032,49932,3264,52428,0,0,0⟩
def wZ18 : W := ⟨11534336,258048,199728,61440,64560,0,0,0⟩
def wZ19 : W := ⟨1048836,63,83220,43,83243,0,0,0⟩
def wZ20 : W := ⟨2097672,258048,37449,221184,221769,0,0,0⟩
def wZ21 : W := ⟨8390688,4032,141474,1856,141154,0,0,0⟩
def wZ22 : W := ⟨2880,2097024,6493178904,1700736,6494483352,0,0,0⟩
def wZ23 : W := ⟨11796480,34357641216,25972715616,8386510848,8388096096,262144,0,262144⟩
def wZ24 : W := ⟨262209,266354560,270549121,264257280,532709121,4096,0,4096⟩
def wZ25 : W := ⟨1048836,127,10821964840,87,10821964887,0,0,0⟩
def wZ26 : W := ⟨2097672,34091302912,4869884178,29259464704,29297510674,262145,0,262145⟩
def wZ27 : W := ⟨8390688,2080768,18397340228,966656,18397192772,64,0,64⟩
def wZ28 : W := ⟨53,127,1893843847,120,1893843960,262144,0,262144⟩
def wZ29 : W := ⟨889192448,34357641216,25972715616,8386510848,8388096096,4096,0,4096⟩
def wZ30 : W := ⟨16777281,16256,8928120993,12032,8928128801,64,0,64⟩
def wZ31 : W := ⟨67109124,266338431,2164392968,249561207,2397176951,262144,0,262144⟩
def wZ32 : W := ⟨268436496,34091302912,4869884178,29259464704,29297510674,4096,0,4096⟩
def wZ33 : W := ⟨536872992,2080768,18397340228,966656,18397192772,1,0,1⟩
def wZ34 : W := ⟨53,127,1893843847,120,1893843960,16781312,0,16781312⟩
def wZ35 : W := ⟨3392,2097024,6493178904,1700736,6494483352,0,0,0⟩
def wZ36 : W := ⟨889192448,34357641216,25972715616,8386510848,8388096096,262144,0,262144⟩
def wZ37 : W := ⟨67109124,266338431,2164392968,249561207,2397176951,4096,0,4096⟩
def wZ38 : W := ⟨268436496,34091302912,4869884178,29259464704,29297510674,17039360,0,17039360⟩
def wZ39 : W := ⟨53,1023,7889003452832775,1016,7889003452833784,285941759737856,0,285941759737856⟩
def wZ40 : W := ⟨217088,0xffc0000000,0x380e0380e0380e0,857919717376,0x380e0c7ce0380e0,285873023225921,0,285873023225921⟩
def wZ41 : W := ⟨889192448,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,1073741824,0,1073741824⟩
def wZ42 : W := ⟨16781377,0xffc00ffc00,0x405014050140501,822487021568,0x40501bf901bf901,4096,0,4096⟩
def wZ43 : W := ⟨67125508,0x3ff00000003ff,0xa0280a0280a028,0x3d700000003d7,0xa3d70a0280a3d7,281474993487872,0,281474993487872⟩
def wZ44 : W := ⟨268502032,0xffc000000000000,92414040447469650,0xeb4000000000000,0xeb4521485214852,4467839729664,0,4467839729664⟩
def wZ45 : W := ⟨537004064,1072693248,0xa1284a1284a1284,397410304,0xa1284a117ba1284,64,0,64⟩
def wZ46 : W := ⟨58,0,0x3c0f03c0f03c0f,0,0x3c0f03c0f03c0f,1,0,1⟩
def wZ47 : W := ⟨3712,1048575,0xc0300c0300c030,999375,0xc0300c030f3fcf,0,0,0⟩
def wZ48 : W := ⟨15204352,0xfffff00000,0x300c0300c0300c0,893150822400,0x300c0cff3f300c0,0,0,0⟩
def wZ49 : W := ⟨973078528,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩
def wZ50 : W := ⟨34078850,0x3ff003ff003ff,0x4010040100401,0x3fe003fe003fe,0x7fe007fe007fe,1,0,1⟩
def wZ51 : W := ⟨272630800,0xffc000000000000,0x190641906419064,0xe6c000000000000,0xe6c641906419064,0,0,0⟩
def wZ52 : W := ⟨545261600,1047552,0xa2288a2288a2288,384000,0xa2288a22885de88,0,0,0⟩
def wZ53 : W := ⟨45,1023,7889003452832775,1016,7889003452833784,0,0,0⟩
def wZ54 : W := ⟨2880,1073740800,0x60180601806018,1048550400,0x6018063e7f9c18,4096,0,4096⟩
def wZ55 : W := ⟨184320,0xffc0000000,0x380e0380e0380e0,857919717376,0x380e0c7ce0380e0,262145,0,262145⟩
def wZ56 : W := ⟨11796480,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,64,0,64⟩
def wZ57 : W := ⟨266305,0x3ffffc00ffc00,0x4010040100401,0x3feff800ff800,0x7feff801ff801,0,0,0⟩
def wZ58 : W := ⟨1065220,1023,0x4a1284a1284a128,727,0x4a1284a1284a2d7,0,0,0⟩
def wZ59 : W := ⟨2130440,0xffc000000000000,92414040447469650,0xeb4000000000000,0xeb4521485214852,65,0,65⟩
def wZ60 : W := ⟨8521760,1072693248,0xa1284a1284a1284,397410304,0xa1284a117ba1284,266240,0,266240⟩
def wZ61 : W := ⟨15,511,0x1c0e070381c0e07,504,0x1c0e070381c0ff8,0,0,0⟩
def wZ62 : W := ⟨960,134217216,0x6030180c0603018,127913472,0x6030180c79fce18,4097,0,4097⟩
def wZ63 : W := ⟨61440,68585259008,0x381c0e070381c0e0,38520487936,0x381c0e08fb81c0e0,262144,0,262144⟩
def wZ64 : W := ⟨3932160,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,64,0,64⟩
def wZ65 : W := ⟨266305,35184238132736,0x40201008040201,35115384437760,0x403feff007fc01,0,0,0⟩
def wZ66 : W := ⟨532610,0x3fe00007fc0000,0x884422110884422,0x3ba00007740000,0x8bba22117744422,266240,0,266240⟩
def wZ67 : W := ⟨1065220,511,0x5229148a45229148,183,0x5229148a452290b7,0,0,0⟩
def wZ68 : W := ⟨2130440,0x7fc0000000000000,0x25128944a2512894,0x5ac0000000000000,0x5ad28944a2512894,65,0,65⟩
def wZ69 : W := ⟨45,127,1893843847,120,1893843960,0,0,0⟩
def wZ70 : W := ⟨11796480,34357641216,25972715616,8386510848,8388096096,0,0,0⟩
def wZ71 : W := ⟨262209,266354560,270549121,264257280,532709121,0,0,0⟩
def wZ72 : W := ⟨2097672,34091302912,4869884178,29259464704,29297510674,1,0,1⟩
def wZ73 : W := ⟨2624,1023,33825,990,34782,0,0,0⟩
def wZ74 : W := ⟨10747904,1047552,67650,979968,980034,0,0,0⟩
def wZ75 : W := ⟨687865856,0,947100,0,947100,0,0,0⟩
def wZ76 : W := ⟨17039424,31775,135300,27675,158875,0,0,0⟩
def wZ77 : W := ⟨136315392,1015808,304425,720896,730409,0,0,0⟩
def wZ78 : W := ⟨545261568,992,608850,416,608690,0,0,0⟩
def wZ79 : W := ⟨42,0,7704104934407,0,7704104934407,0,0,0⟩
def wZ80 : W := ⟨2688,1048575,8804691353608,1040375,8804692385783,0,0,0⟩
def wZ81 : W := ⟨172032,0,0x701c0701c070,0,0x701c0701c070,1,0,1⟩
def wZ82 : W := ⟨11010048,0xfffff00000,0x802008020080,961937408000,0x80dff7f20080,0,0,0⟩
def wZ83 : W := ⟨704643072,0x3ff0000000000,845250369946368,0xff0000000000,0xffc0300c0300,1,0,1⟩
def wZ84 : W := ⟨34087042,0x3ff003ff003ff,18709969126417,0x3ee003ee003ee,0x3ee047ee047ee,0,0,0⟩
def wZ85 : W := ⟨136348168,0xffc0000000,327974752921898,778462822400,328433240680746,0,0,0⟩
def wZ86 : W := ⟨545392672,1047552,779215184794308,322560,779215184391876,0,0,0⟩
def wZ87 : W := ⟨46,16383,0x1c007001c007001c007,16376,0x1c007001c007001fff8,1073741824,0,1073741824⟩
def wZ88 : W := ⟨2944,4398046494720,0x6001800600180060018,4391603650560,0x600180063fe7ff9c018,64,0,64⟩
def wZ89 : W := ⟨188416,0,0x7801e007801e007801e0,0,0x7801e007801e007801e0,266305,0,266305⟩
def wZ90 : W := ⟨12058624,0x3ffffffc0000000000,0x180060018006001800600,0x39ffe7fc0000000000,0x18039ffe7fc6001800600,1,0,1⟩
def wZ91 : W := ⟨49392123904,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,1074008064,0,1074008064⟩
def wZ92 : W := ⟨2148016258,0xfffc000fffc000fffc000,0x8402100840210084021,0xff78000ff78000ff78000,0xff78021ff78021ff78021,0,0,0⟩
def wZ93 : W := ⟨4296032516,16383,0x2920a482920a482920a48,13751,0x2920a482920a4829235b7,1090519040,0,1090519040⟩
def wZ94 : W := ⟨8592065032,0x3fff00000000000000,0x424909242490924249092,0x2f6d00000000000000,0x424af6d42490924249092,262145,0,262145⟩
def wZ95 : W := ⟨34368260128,4397778075648,0x941250494125049412504,1854083694592,0x94125049411afb9412504,4160,0,4160⟩
def wZ96 : W := ⟨47,255,0xf0f0f0f0f0f0f,240,0xf0f0f0f0f0ff0,0,0,0⟩
def wZ97 : W := ⟨3008,4294967040,0x30303030303030,3486502656,0x303030cfcfcf30,4096,0,4096⟩
def wZ98 : W := ⟨12320768,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,262144,0,262144⟩
def wZ99 : W := ⟨262209,0xff0000ff00,282578800148737,0xfe0000fe00,283665426939393,64,0,64⟩
def wZ100 : W := ⟨524418,0xff0000ff0000,565157600297474,0xfd0000fd0000,841135035318786,1,0,1⟩
def wZ101 : W := ⟨1048836,255,0x50505050505050,175,0x505050505050af,0,0,0⟩
def wZ102 : W := ⟨2097672,0xff000000000000,0x24242424242424,0xdb000000000000,0xdb242424242424,266240,0,266240⟩
def wZ103 : W := ⟨8390688,4278190080,0x88888888888888,1996488704,0x88888877888888,266304,0,266304⟩
def wZ104 : W := ⟨47,2047,0xf01e03c0780f01e03c0780f,2032,0xf01e03c0780f01e03c07ff0,0,0,0⟩
def wZ105 : W := ⟨3008,0xffffffff800,0x300600c0180300600c018030,0xf9ff3fe7800,0x300600c018030f9ff3fe7830,4096,0,4096⟩
def wZ106 : W := ⟨12320768,0x1ffffffff00000000000,0xc0180300600c0180300600c0,0x1cff9ff3f00000000000,0xc0181cff9ff3f180300600c0,64,0,64⟩
def wZ107 : W := ⟨50465865728,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,1,0,1⟩
def wZ108 : W := ⟨1074004033,0xffe000007ff000003ff800,0x10020040080100200400801,0xffc000007fe000003ff000,0x1ffc00400ffe002007ff001,0,0,0⟩
def wZ109 : W := ⟨2148008066,0x7ff000003ff800001ffc00000,0x20040080100200400801002,0x7fd000003fe800001ff400000,0x7fd00400bfe802005ff401002,4160,0,4160⟩
def wZ110 : W := ⟨4296016132,2047,0x1502a0540a81502a0540a8150,1711,0x1502a0540a81502a0540a86af,0,0,0⟩
def wZ111 : W := ⟨8592032264,0x1ffc0000000000000000,0x2244488911222444889112224,0x176c0000000000000000,0x22444976d1222444889112224,64,0,64⟩
def wZ112 : W := ⟨34368129056,0xffe00000000,0x4889112224448891122244488,7619271983104,0x488911222444886ef22244488,4096,0,4096⟩
def wZ113 : W := ⟨47,8191,0x3c01e00f007803c01e00f,8176,0x3c01e00f007803c01fff0,0,0,0⟩
def wZ114 : W := ⟨3008,0xfffffffffe000,0xc006003001800c0060030,0xfe7ff3ff9e000,0xc0060030fe7ff3ff9e030,4096,0,4096⟩
def wZ115 : W := ⟨192512,0x1fff0000000000000,0xf007803c01e00f007803c0,0x1c3f0000000000000,0xf00781c3f1e00f007803c0,64,0,64⟩
def wZ116 : W := ⟨50465865728,0x7fffffe0000000000000000,0x7003801c00e007003801c00,0xffc7fe0000000000000000,0xffc7ffc00e007003801c00,1,0,1⟩
def wZ117 : W := ⟨1073745985,0x3ffffff0000003ffe000,0x40020010008004002001,0x3ffdffe0000003ffc000,0x7ffdffe0008007ffc001,64,0,64⟩
def wZ118 : W := ⟨2147491970,0x7ffc0000000007ffc000000,0x1080840420210108084042,0x7ef40000000007ef4000000,0x7ef40840420217ef4084042,1,0,1⟩
def wZ119 : W := ⟨4294983940,8191,0x12409204902481240920490,7023,0x12409204902481240921b6f,0,0,0⟩
def wZ120 : W := ⟨8589967880,0,0x24912489244922491248924,0,0x24912489244922491248924,4161,0,4161⟩
def wZ121 : W := ⟨34359871520,0xfff8000000000,0x48224112089044822411208,0x6fb8000000000,0x48224112086fbc822411208,4096,0,4096⟩
def wZ122 : W := ⟨2752,2097151,72624976668147841,2080638,72624976670211966,0,0,0⟩
def wZ123 : W := ⟨176128,266338304,0xe1c3870e1c3870e,236978176,0xe1c3870ee23870e,0,0,0⟩
def wZ124 : W := ⟨11272192,562949684985856,0x1020408102040810,492026890027008,0x1021bf7ef2040810,0,0,0⟩
def wZ125 : W := ⟨46170898432,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0,0,0⟩
def wZ126 : W := ⟨1074008128,0xfe0007ffe0007f,0,0xfe0007ffe0007f,0xfe0007ffe0007f,0,0,0⟩
def wZ127 : W := ⟨2148016256,0x7f0003f800003f80,0x204081020408102,0x7d0003e800003e80,0x7d040be82040be82,0,0,0⟩
def wZ128 : W := ⟨8592065024,558551906910208,0x254a952a54a952a5,395824185999360,0x254b692a54a952a5,0,0,0⟩
def wZ129 : W := ⟨34368260096,2080768,0x58b162c58b162c58,638976,0x58b162c58b09ec58,0,0,0⟩
def wZ130 : W := ⟨47,32767,0x7800f001e003c007800f001e003c007800f,32752,0x7800f001e003c007800f001e003c007fff0,0x1000000000000000000000,0,0x1000000000000000000000⟩
def wZ131 : W := ⟨3008,0xfffffffffff8000,0x180030006000c00180030006000c00180030,0xff9fff3ffe78000,0x180030006000c00180030ff9fff3ffe78030,0x40000001040040000000,0,0x40000001040040000000⟩
def wZ132 : W := ⟨192512,0x7fff000000000000000,0x1e003c007800f001e003c007800f001e003c0,0x7c3f000000000000000,0x1e003c007800f001e07c3f07800f001e003c0,0x40041001041040000,0,0x40041001041040000⟩
def wZ133 : W := ⟨12320768,0xfffffffffff8000000000000000000,0x6000c00180030006000c00180030006000c00,0xe7ffcfff9ff8000000000000000000,0x6000c00e7ffcfff9ff8c00180030006000c00,0x1000000041001000000,0,0x1000000041001000000⟩
def wZ134 : W := ⟨50465865728,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0x40000000041041,0,0x40000000041041⟩
def wZ135 : W := ⟨1074008129,0x7fff00000003fffffff00000003fff8000,0x8001000200040008001000200040008001,0x7ffe00000003fff7ffe00000003fff0000,0xfffe00020007fff7ffe00020007fff0001,0x1041001000040000,0,0x1041001000040000⟩
def wZ136 : W := ⟨2148016258,0x3fff80000001fffc00000000001fffc0000000,0x210042008401080210042008401080210042,0x3fde80000001fef400000000001fef40000000,0x3fde80420085fef402100420085fef40210042,1090519041,0,1090519041⟩
def wZ137 : W := ⟨4296032516,32767,0xa48149029205240a48149029205240a481490,27503,0xa48149029205240a48149029205240a486b6f,0x1000000040000000000000,0,0x1000000040000000000000⟩
def wZ138 : W := ⟨8592065032,0xfffe00000000000000000000000000,0x10922124424884910922124424884910922124,0xbdb600000000000000000000000000,0x10922124bdb684910922124424884910922124,4466782765120,0,4466782765120⟩
def wZ139 : W := ⟨34368260128,0xfffe00000000000,0x25044a08941128225044a08941128225044a08,0x6bee00000000000,0x25044a08941128225044a086bef28225044a08,285874096967680,0,285874096967680⟩
def wZ140 : W := ⟨7,15,209715,12,209724,0,0,0⟩
def wZ141 : W := ⟨448,4080,279620,2992,281524,0,0,0⟩
def wZ142 : W := ⟨117440512,1044480,559240,487424,489608,1,0,1⟩
def wZ143 : W := ⟨16777281,240,629145,96,629097,0,0,0⟩
def wZ144 : W := ⟨33554562,65280,139810,56576,187682,0,0,0⟩
def wZ145 : W := ⟨67109124,983055,279620,720907,738379,0,0,0⟩
def wZ146 : W := ⟨3392,255,13107,204,13260,0,0,0⟩
def wZ147 : W := ⟨889192448,65280,52428,13056,13260,0,0,0⟩
def wZ148 : W := ⟨16777280,15,17476,11,17483,0,0,0⟩
def wZ149 : W := ⟨67109120,3840,4369,3584,7697,0,0,0⟩
def wZ150 : W := ⟨268436480,61440,8738,53248,53794,1,0,1⟩
def wZ151 : W := ⟨536872960,240,34952,112,34936,64,0,64⟩
def wZ152 : W := ⟨7,63,3272356035,60,3272356092,1,0,1⟩
def wZ153 : W := ⟨448,262080,4363141380,245440,4363370180,262144,0,262144⟩
def wZ154 : W := ⟨28672,16515072,26178848280,10223616,26182780440,4096,0,4096⟩
def wZ155 : W := ⟨117440512,68702699520,34905131040,33806090240,33814612000,64,0,64⟩
def wZ156 : W := ⟨16781377,16519104,35995916385,7866240,35995129761,0,0,0⟩
def wZ157 : W := ⟨33562754,1057222656,10907853450,889409536,11629449866,16777216,0,16777216⟩
def wZ158 : W := ⟨67125508,67645734975,21815706900,46170898475,46511768875,0,0,0⟩
def wZ159 : W := ⟨23,63,7635497415,56,7635497464,0,0,0⟩
def wZ160 : W := ⟨1472,262080,26178848280,162240,26178910680,0,0,0⟩
def wZ161 : W := ⟨385875968,68719214592,34905131040,33814216704,33814349856,0,0,0⟩
def wZ162 : W := ⟨16777281,4032,35995916385,1920,35995916193,0,0,0⟩
def wZ163 : W := ⟨33554562,16773120,2181570690,16240640,2197278850,0,0,0⟩
def wZ164 : W := ⟨67109124,1056964671,8726282760,922746935,9514811959,0,0,0⟩
def wZ165 : W := ⟨268436496,67645734912,21815706900,46170898432,46511768852,1,0,1⟩
def wZ166 : W := ⟨448,63,37449,54,37494,0,0,0⟩
def wZ167 : W := ⟨1835008,4032,74898,2880,76626,0,0,0⟩
def wZ168 : W := ⟨117440512,258048,149796,110592,112932,0,0,0⟩
def wZ169 : W := ⟨17039424,455,149796,195,149731,0,0,0⟩
def wZ170 : W := ⟨34078848,32312,0,32312,32312,1,0,1⟩
def wZ171 : W := ⟨68157696,229376,112347,131072,145115,0,0,0⟩
def wZ172 : W := ⟨7,31,3325135971,28,3325135996,4096,0,4096⟩
def wZ173 : W := ⟨448,32736,4433514628,28512,4433538916,1,0,1⟩
def wZ174 : W := ⟨1835008,33521664,8867029256,24870912,8883249416,64,0,64⟩
def wZ175 : W := ⟨117440512,34326183936,17734058512,16609443840,16626762256,17039360,0,17039360⟩
def wZ176 : W := ⟨17039425,1016800,18842437169,459200,18842338769,16777216,0,16777216⟩
def wZ177 : W := ⟨34078850,1072724992,2216757314,1003516928,3151066178,262144,0,262144⟩
def wZ178 : W := ⟨68157700,33285996575,13300543884,20401094675,20816736659,0,0,0⟩
def wZ179 : W := ⟨960,1023,3325135971,924,3325136796,0,0,0⟩
def wZ180 : W := ⟨3932160,33553408,4433514628,29223936,4458409092,0,0,0⟩
def wZ181 : W := ⟨251658240,34326183936,26601087768,7751073792,7777051416,0,0,0⟩
def wZ182 : W := ⟨17039424,31775,8867029256,23575,8867044631,0,0,0⟩
def wZ183 : W := ⟨34078848,1041204192,0,1041204192,1041204192,1,0,1⟩
def wZ184 : W := ⟨68157696,33285996544,5541893285,27917287424,28090471589,0,0,0⟩
def wZ185 : W := ⟨136315392,32505856,19950815826,13631488,19945572946,0,0,0⟩
def wZ186 : W := ⟨15,127,1893843847,120,1893843960,0,0,0⟩
def wZ187 : W := ⟨960,2097024,6493178904,1700736,6494483352,0,0,0⟩
def wZ188 : W := ⟨251658240,34357641216,25972715616,8386510848,8388096096,0,0,0⟩
def wZ189 : W := ⟨33554562,268419072,541098242,264192000,801063170,0,0,0⟩
def wZ190 : W := ⟨67109124,34091303039,2164392968,31943819383,31960728695,0,0,0⟩
def wZ191 : W := ⟨134218248,0,22726126164,0,22726126164,1,0,1⟩
def wZ192 : W := ⟨15,255,0x707070707070707,248,0x7070707070707f8,281474976714752,0,281474976714752⟩
def wZ193 : W := ⟨960,16776960,0x1818181818181818,15197952,0x1818181818e7e718,4399120252928,0,4399120252928⟩
def wZ194 : W := ⟨3932160,0xffffff000000,0x2020202020202020,0xdfdfdf000000,0x2020dfdfdf202020,262144,0,262144⟩
def wZ195 : W := ⟨251658240,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,68736253952,0,68736253952⟩
def wZ196 : W := ⟨17039425,4278255360,0x4141414141414141,3187719680,0x41414141be41be41,4398063288320,0,4398063288320⟩
def wZ197 : W := ⟨34078850,0xff00ff00ff0000,0x202020202020202,0xfd00fd00fd0000,0x2fd02fd02fd0202,281543696187456,0,281543696187456⟩
def wZ198 : W := ⟨68157700,0xff000000000000ff,0x2828282828282828,0xd7000000000000d7,0xd7282828282828d7,0,0,0⟩
def wZ199 : W := ⟨136315400,0xff0000000000,0x9494949494949494,0x6b0000000000,0x94946b9494949494,1073741825,0,1073741825⟩
def wZ200 : W := ⟨15,2047,0x700e01c0380700e01c03807,2040,0x700e01c0380700e01c03ff8,64,0,64⟩
def wZ201 : W := ⟨960,8589932544,0x180300600c0180300600c018,8489220096,0x180300600c018031f9ff3818,16781376,0,16781376⟩
def wZ202 : W := ⟨61440,0xffe00000000,0xe01c0380700e01c0380700e0,0xe3e00000000,0xe01c0380700e0e3e380700e0,262144,0,262144⟩
def wZ203 : W := ⟨3932160,0x1ffffffff00000000000,0x1002004008010020040080100,0x1bff7feff00000000000,0x100201bff7feff20040080100,1,0,1⟩
def wZ204 : W := ⟨251658240,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,4096,0,4096⟩
def wZ205 : W := ⟨17043521,0x7ffffe003ff800,0x20140280500a0140280500a01,0x5febfc002ff000,0x20140280500dfebfc806ff201,16777216,0,16777216⟩
def wZ206 : W := ⟨34087042,0xffe003ff800001ffc00000,0x220440881102204408811022,0xfba003ee800001f7400000,0x22fba08bee822045f7411022,4096,0,4096⟩
def wZ207 : W := ⟨68174084,0x7ff00000000000000000007ff,0x148290520a4148290520a4148,0x6b700000000000000000006b7,0x6b7290520a4148290520a46b7,0,0,0⟩
def wZ208 : W := ⟨136348168,0x1ffc0000000000000000,0x4949292524a4949292524a494,0xdac0000000000000000,0x494928dae4a4949292524a494,1,0,1⟩
def wZ209 : W := ⟨960,134217216,0x6030180c0603018,127913472,0x6030180c79fce18,64,0,64⟩
def wZ210 : W := ⟨251658240,35184237871104,0x180c06030180c060,28574283202560,0x180c19fcf980c060,0,0,0⟩
def wZ211 : W := ⟨16106127360,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,4096,0,4096⟩
def wZ212 : W := ⟨1090519105,0x3fe0000003fe00,0x844221108844221,0x3bc0000003bc00,0x87bc2110887bc21,0,0,0⟩
def wZ213 : W := ⟨2181038210,0x7fc0000ffffc0000,0x80402010080402,0x7f40000feff40000,0x7f40402feff40402,0,0,0⟩
def wZ214 : W := ⟨4362076420,35115652612607,0x2211088442211088,25769803776375,0x2211177442211177,0,0,0⟩
def wZ215 : W := ⟨8724152840,0,0x552a954aa552a954,0,0x552a954aa552a954,1,0,1⟩
def wZ216 : W := ⟨47,65535,0xf000f000f000f000f000f000f000f000f,65520,0xf000f000f000f000f000f000f000ffff0,281543712964608,0,281543712964608⟩
def wZ217 : W := ⟨3008,0xffffffffffff0000,0x3000300030003000300030003000300030,0xffcfffcfffcf0000,0x300030003000300030ffcfffcfffcf0030,68719738880,0,68719738880⟩
def wZ218 : W := ⟨192512,0xffff0000000000000000,0x3c003c003c003c003c003c003c003c003c0,0xfc3f0000000000000000,0x3c003c003c003c0fc3f03c003c003c003c0,0x40040040041040,0,0x40040040041040⟩
def wZ219 : W := ⟨788529152,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,0x41040000000000000,0,0x41040000000000000⟩
def wZ220 : W := ⟨50465865728,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,0x1001040041000000,0,0x1001040041000000⟩
def wZ221 : W := ⟨1090523201,0xffff00000000ffff00000000ffff0000,0x40104010401040104010401040104010401,0xfbfe00000000fbfe00000000fbfe0000,0x401fbfe04010401fbfe04010401fbfe0401,0x40040000000000,0,0x40040000000000⟩
def wZ222 : W := ⟨2181046402,0xffff00000000ffff00000000ffff00000000,0x4200420042004200420042004200420042,0xffbd00000000ffbd00000000ffbd00000000,0xffbd00420042ffbd00420042ffbd00420042,281474976714752,0,281474976714752⟩
def wZ223 : W := ⟨4362092804,0xffff00000000000000000000ffff,0x209020902090209020902090209020902090,0xdf6f00000000000000000000df6f,0x20902090df6f20902090209020902090df6f,0,0,0⟩
def wZ224 : W := ⟨8724185608,0,0x492449244924492449244924492449244924,0,0x492449244924492449244924492449244924,0x1041000000001001,0,0x1041000000001001⟩
def wZ225 : W := ⟨34896742432,0xffff000000000000,0x920892089208920892089208920892089208,0x6df7000000000000,0x920892089208920892086df7920892089208,0x1000001041040040,0,0x1000001041040040⟩
def wZ226 : W := ⟨3648,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,64,0,64⟩
def wZ227 : W := ⟨14942208,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,1,0,1⟩
def wZ228 : W := ⟨956301312,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩
def wZ229 : W := ⟨1090781248,0xffc00003ff003ff,0x40100401004010,0xfbc00003ef003ef,0xfbc10043ef043ef,0,0,0⟩
def wZ230 : W := ⟨8726249984,0xffc0000000,0x284a1284a1284a1,925565452288,0x284a1d78a1284a1,1,0,1⟩
def wZ231 : W := ⟨34904999936,1047552,0x922489224892248,449536,0x92248922486de48,64,0,64⟩
def wZ232 : W := ⟨2624,15,85,10,90,0,0,0⟩
def wZ233 : W := ⟨10747904,240,170,80,90,0,0,0⟩
def wZ234 : W := ⟨262208,51,0,51,51,0,0,0⟩
def wZ235 : W := ⟨2097664,192,85,128,149,0,0,0⟩
def wZ236 : W := ⟨8390656,12,170,4,166,0,0,0⟩
def wZ237 : W := ⟨41,0,236775,0,236775,1,0,1⟩
def wZ238 : W := ⟨10747904,1047552,541200,506880,507408,0,0,0⟩
def wZ239 : W := ⟨262209,31775,33825,30750,63550,0,0,0⟩
def wZ240 : W := ⟨2097672,1015808,338250,688128,698698,0,0,0⟩
def wZ241 : W := ⟨8390688,992,676500,352,676212,0,0,0⟩
def wZ242 : W := ⟨385875968,16777152,8726282760,14646720,8738799048,0,0,0⟩
def wZ243 : W := ⟨1090519041,1056964608,9817068105,905969664,10572042825,0,0,0⟩
def wZ244 : W := ⟨4362076164,258111,17452565520,192559,17452692527,64,0,64⟩
def wZ245 : W := ⟨17448304656,16515072,39268272420,7077888,39265913124,1,0,1⟩
def wZ246 : W := ⟨46,511,0x1c0e070381c0e07,504,0x1c0e070381c0ff8,0,0,0⟩
def wZ247 : W := ⟨2944,134217216,0x6030180c0603018,127913472,0x6030180c79fce18,4160,0,4160⟩
def wZ248 : W := ⟨12058624,35184237871104,0x180c06030180c060,28574283202560,0x180c19fcf980c060,262145,0,262145⟩
def wZ249 : W := ⟨771751936,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,69809995776,0,69809995776⟩
def wZ250 : W := ⟨34078850,0x3fe00ff803fe00,0x40201008040201,0x3fc00ff003fc00,0x7fc01ff007fc01,0,0,0⟩
def wZ251 : W := ⟨68157700,0x7fc00000000001ff,0xa05028140a05028,0x75c00000000001d7,0x75c5028140a051d7,68719476736,0,68719476736⟩
def wZ252 : W := ⟨136315400,35115652612096,0x2492492492492492,25082609008640,0x249256d492492492,1074003968,0,1074003968⟩
def wZ253 : W := ⟨545261600,133955584,0x5128944a25128944,49020928,0x5128944a22ee8944,16781312,0,16781312⟩
def wZ254 : W := ⟨58,0,0x3c0f03c0f03c0f,0,0x3c0f03c0f03c0f,0,0,0⟩
def wZ255 : W := ⟨3712,1048575,0xc0300c0300c030,999375,0xc0300c030f3fcf,4096,0,4096⟩
def wZ256 : W := ⟨15204352,0xfffff00000,0x300c0300c0300c0,893150822400,0x300c0cff3f300c0,1,0,1⟩
def wZ257 : W := ⟨973078528,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,64,0,64⟩
def wZ258 : W := ⟨34078850,0x3ff003ff003ff,0x4010040100401,0x3fe003fe003fe,0x7fe007fe007fe,0,0,0⟩
def wZ259 : W := ⟨136315400,0xffc0000000,0x449124491244912,804232626176,0x44912bb51244912,1,0,1⟩
def wZ260 : W := ⟨272630800,0xffc000000000000,0x190641906419064,0xe6c000000000000,0xe6c641906419064,64,0,64⟩
def wZ261 : W := ⟨545261600,1047552,0xa2288a2288a2288,384000,0xa2288a22885de88,4096,0,4096⟩
def wZ262 : W := ⟨46,8191,0x1c00e007003801c00e007,8184,0x1c00e007003801c00fff8,64,0,64⟩
def wZ263 : W := ⟨2944,549755805696,0x6003001800c0060030018,548144996352,0x6003001800c7f9ffce018,262144,0,262144⟩
def wZ264 : W := ⟨188416,0,0x7803c01e00f007803c01e0,0,0x7803c01e00f007803c01e0,69809995777,0,69809995777⟩
def wZ265 : W := ⟨12058624,0x1ffffff8000000000,0x1800c006003001800c00600,0x19ffcff8000000000,0x1800c019ffcff9800c00600,4096,0,4096⟩
def wZ266 : W := ⟨771751936,0x7fffffe0000000000000000,0x6003001800c006003001800,0x1ffcffe0000000000000000,0x1ffcfff800c006003001800,69809995776,0,69809995776⟩
def wZ267 : W := ⟨34087042,0x3ffe000fff8003ffe000,0x840420210108084042021,0x3fbc000fef0003fbc000,0x87fbc021fef0087fbc021,0,0,0⟩
def wZ268 : W := ⟨68174084,0x7ffc0000000000000001fff,0x9204902481240920490248,0x76dc0000000000000001db7,0x76dc4902481240920491db7,4466765987840,0,4466765987840⟩
def wZ269 : W := ⟨136348168,0x1fff0000000000000,0x22491248924492249124892,0x176d0000000000000,0x224912576d4492249124892,1073745920,0,1073745920⟩
def wZ270 : W := ⟨545392672,549688705024,0x5412a09504a825412a09504,188643016704,0x5412a09504a822beea09504,17039360,0,17039360⟩
def wZ271 : W := ⟨960,65535,0x303030303030303,64764,0x30303030303fcfc,65,0,65⟩
def wZ272 : W := ⟨3932160,0xffffff000000,0x2020202020202020,0xdfdfdf000000,0x2020dfdfdf202020,4096,0,4096⟩
def wZ273 : W := ⟨251658240,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩
def wZ274 : W := ⟨17043520,4294902015,0x4040404040404040,3216965823,0x40404040bfbf40bf,0,0,0⟩
def wZ275 : W := ⟨34087040,0xff00ff0000ff00,0x404040404040404,0xfb00fb0000fb00,0x4fb04fb0404fb04,64,0,64⟩
def wZ276 : W := ⟨68174080,0xff00000000000000,0x2929292929292929,0xd600000000000000,0xd629292929292929,0,0,0⟩
def wZ277 : W := ⟨136348160,0xff0000000000,0x9292929292929292,0x6d0000000000,0x92926d9292929292,4097,0,4097⟩
def wZ278 : W := ⟨2752,16777215,72340172838076673,16711422,72340172854722302,0,0,0⟩
def wZ279 : W := ⟨176128,4278190080,0xe0e0e0e0e0e0e0e,4043309056,0xe0e0e0ef10e0e0e,1,0,1⟩
def wZ280 : W := ⟨11272192,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0,0,0⟩
def wZ281 : W := ⟨721420288,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩
def wZ282 : W := ⟨17043520,0xffff0000ff,0x2020202020202020,961519026399,0x202020dfdf2020df,0,0,0⟩
def wZ283 : W := ⟨34087040,0xff00ff000000ff00,0x202020202020202,0xfd00fd000000fd00,0xfd02fd020202fd02,1,0,1⟩
def wZ284 : W := ⟨136348160,0xff000000000000,0x4545454545454545,0xba000000000000,0x45ba454545454545,0,0,0⟩
def wZ285 : W := ⟨545392640,16711680,0x9898989898989898,6750208,0x9898989898679898,0,0,0⟩
def wZ286 : W := ⟨3008,2097151,0x60c183060c183,2047612,0x60c18307f3e7c,0,0,0⟩
def wZ287 : W := ⟨12320768,4398044413952,6808591562638860,3982481162240,6812158480549388,0,0,0⟩
def wZ288 : W := ⟨788529152,0xfffc0000000000,0xe1c3870e1c3870,8510219998986240,8514098591185008,0,0,0⟩
def wZ289 : W := ⟨17039424,266338431,9078122083518480,232783983,9078122282748015,0,0,0⟩
def wZ290 : W := ⟨68157696,0xfe000000000000,0xa142850a14285,0xf4000000000000,0xf4142850a14285,0,0,0⟩
def wZ291 : W := ⟨136315392,4363686772736,0x44891224489122,3195455668224,0x448aea24489122,1,0,1⟩
def wZ292 : W := ⟨545261568,2080768,0x91224489122448,901120,0x912244890de448,64,0,64⟩
def wZ293 : W := ⟨960,65535,0x303030303030303,64764,0x30303030303fcfc,64,0,64⟩
def wZ294 : W := ⟨61440,16711680,0x1c1c1c1c1c1c1c1c,14876672,0x1c1c1c1c1ce31c1c,1,0,1⟩
def wZ295 : W := ⟨3932160,0xffffff000000,0x2020202020202020,0xdfdfdf000000,0x2020dfdfdf202020,266240,0,266240⟩
def wZ296 : W := ⟨68174080,0xff00000000000000,0x2929292929292929,0xd600000000000000,0xd629292929292929,4096,0,4096⟩
def wZ297 : W := ⟨136348160,0xff0000000000,0x9292929292929292,0x6d0000000000,0x92926d9292929292,262208,0,262208⟩
def wZ298 : W := ⟨2496,16777215,72340172838076673,16711422,72340172854722302,4160,0,4160⟩
def wZ299 : W := ⟨159744,4278190080,0xe0e0e0e0e0e0e0e,4043309056,0xe0e0e0ef10e0e0e,262145,0,262145⟩
def wZ300 : W := ⟨654311424,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩
def wZ301 : W := ⟨1090523200,0xff0000ff0000ff,0x1010101010101010,0xef0000ef0000ef,0x10ef1010ef1010ef,0,0,0⟩
def wZ302 : W := ⟨2181046400,0xff0000ff0000ff00,0x202020202020202,0xfd0000fd0000fd00,0xfd0202fd0202fd02,262144,0,262144⟩
def wZ303 : W := ⟨4362092800,0xff0000000000,0x4545454545454545,0xba0000000000,0x4545ba4545454545,0,0,0⟩
def wZ304 : W := ⟨34896742400,16711680,0xa8a8a8a8a8a8a8a8,5701632,0xa8a8a8a8a857a8a8,4096,0,4096⟩
def wZ305 : W := ⟨16777281,16256,8928120993,12032,8928128801,0,0,0⟩
def wZ306 : W := ⟨15,1023,7889003452832775,1016,7889003452833784,0,0,0⟩
def wZ307 : W := ⟨61440,0xffc0000000,0x380e0380e0380e0,857919717376,0x380e0c7ce0380e0,1,0,1⟩
def wZ308 : W := ⟨251658240,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩
def wZ309 : W := ⟨16781377,0xffc00ffc00,0x405014050140501,822487021568,0x40501bf901bf901,0,0,0⟩
def wZ310 : W := ⟨33562754,0x3ff003ff00000,0x88220882208822,0x3dd003dd00000,0x8bdd08bdd08822,0,0,0⟩
def wZ311 : W := ⟨67125508,0xffc0000000003ff,81144035514851400,0xedc0000000003b7,0xedc4812048123b7,0,0,0⟩
def wZ312 : W := ⟨134251016,0,0xa5294a5294a5294,0,0xa5294a5294a5294,0,0,0⟩
def wZ313 : W := ⟨53,1023,7889003452832775,1016,7889003452833784,262144,0,262144⟩
def wZ314 : W := ⟨3392,1073740800,0x60180601806018,1048550400,0x6018063e7f9c18,64,0,64⟩
def wZ315 : W := ⟨217088,0xffc0000000,0x380e0380e0380e0,857919717376,0x380e0c7ce0380e0,4096,0,4096⟩
def wZ316 : W := ⟨889192448,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,1,0,1⟩
def wZ317 : W := ⟨67125508,0x3ff00000003ff,0xa0280a0280a028,0x3d700000003d7,0xa3d70a0280a3d7,0,0,0⟩
def wZ318 : W := ⟨268502032,0xffc000000000000,92414040447469650,0xeb4000000000000,0xeb4521485214852,262145,0,262145⟩
def wZ319 : W := ⟨537004064,1072693248,0xa1284a1284a1284,397410304,0xa1284a117ba1284,4160,0,4160⟩
def wZ320 : W := ⟨60,2047,0x700e01c03807,2040,0x700e01c03ff8,0,0,0⟩
def wZ321 : W := ⟨3840,4192256,985643689820216,4077568,985643693783096,1,0,1⟩
def wZ322 : W := ⟨15728640,8585740288,7885149518561728,6706692096,7885154346205632,64,0,64⟩
def wZ323 : W := ⟨1006632960,0x7ffffe00000000,0x600c0180300600,8993996525273088,8994002970871296,0,0,0⟩
def wZ324 : W := ⟨68157700,0xffe000007ff,0x4809012024048,0xf6e000007b7,0x48f6e120247b7,0,0,0⟩
def wZ325 : W := ⟨136315400,8585740288,9310812712765969,6366953472,9310816860932625,64,0,64⟩
def wZ326 : W := ⟨272630800,0x7ff00000000000,0xa2144288510a2,0x75d00000000000,0x75d144288510a2,0,0,0⟩
def wZ327 : W := ⟨545261600,4192256,0x504a0941282504,1562624,0x504a094117dd04,1,0,1⟩
def wZ328 : W := ⟨61,131071,0x78003c001e000f00078003c001e000f,131056,0x78003c001e000f00078003c001ffff0,0x41000000040001001,0,0x41000000040001001⟩
def wZ329 : W := ⟨3904,0x7fffffffe0000,0x38001c000e000700038001c000e00070,0x7fe3fff1e0000,0x38001c000e0007000387fe3fff1e0070,0x1001000040000000000,0,0x1001000040000000000⟩
def wZ330 : W := ⟨249856,0xffff8000000000000,0x3c001e000f00078003c001e000f000780,0xfc3f8000000000000,0x3c001e000f000780fc3f81e000f000780,69810257984,0,69810257984⟩
def wZ331 : W := ⟨15990784,0x3ffffffff00000000000000000,0x1c000e000700038001c000e00070003800,0x38fffc7ff00000000000000000,0x1c000e0038fffc7ff1c000e00070003800,0x40040041000000000000,0,0x40040041000000000000⟩
def wZ332 : W := ⟨1023410176,0xffffffffc0000000000000000000000000,0xe000700038001c000e000700038001c000,0x1fff8fffc0000000000000000000000000,0x1fff8ffff8001c000e000700038001c000,0x41000000001000000000,0,0x41000000001000000000⟩
def wZ333 : W := ⟨17043521,0x1ffffffff80003fffe0000,0x2000900048002400120009000480024001,0x1bffedfff000037ffc0000,0x2000900048003bffedfff100077ffc4001,16777216,0,16777216⟩
def wZ334 : W := ⟨68174084,0x7fffc000000000000000000001ffff,0x448022401120089004480224011200890,0x7ddbc000000000000000000001f76f,0x4487ddbc112008900448022401121f76f,0x40000000040001000,0,0x40000000040001000⟩
def wZ335 : W := ⟨136348168,0x3fffe000000000000000000000,0x4091204890244812240912048902448122,0x2fdba000000000000000000000,0x40912048afdba812240912048902448122,0x40040041040000000040,0,0x40040041040000000040⟩
def wZ336 : W := ⟨272696336,0xffff800000000000000000000000000000,0x922049102488124409220491024881244,0xf6dd800000000000000000000000000000,0xf6dd849102488124409220491024881244,0x41000040001000000001,0,0x41000040001000000001⟩
def wZ337 : W := ⟨545392672,0x7fffc00000000,0x9204490224811240892044902248112408,967415613620224,0x92044902248112408920436fde48112408,0x1001001040000040000,0,0x1001001040000040000⟩
def wZ343 : W := ⟨1090785345,0xfffffe00000000000000000000000000003fffffffffff000000000003fffff800000,0x10001020002040004080008100010200020400040800081000102000204000408000810001,0xfdfffc00000000000000000000000000003f7fff7efffe000000000003f7fff000000,0x10001fdfffc04000408000810001020002040007f7fff7efffe020002040007f7fff010001,0,0,0⟩
def wZ344 : W := ⟨2181570690,0x7fffff000000000000000007fffff000001fffffc00000000000000001fffffc00000000000,0x102000204000408000810001020002040004080008100010200020400040800081000102,0x7ffefd000000000000000007ffefd000001fffbf400000000000000001fffbf400000000000,0x7ffefd000204000408000817ffefd000205fffbf400081000102000205fffbf400081000102,1,0,1⟩
def wZ354 : W := ⟨1056964608,0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000,0x1e3ffffc7ffff8ffff0000000000000000000000000000000000000000000000,0x700000e0001e3ffffc7ffff8ffff0e00001c0000380000700000e00001c000038000070000,1,0,1⟩
def wZ355 : W := ⟨63,8388607,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,8388576,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,4096,0,4096⟩
def wZ356 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,16777216,0,16777216⟩
def wZ357 : W := ⟨258048,0x7fffff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00,0x7fe0ff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f807fe0ff003e00007c0000f80001f00,4399120252993,0,4399120252993⟩
def wZ358 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,68719476737,0,68719476737⟩
def wZ359 : W := ⟨1056964608,0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000,0x1e3ffffc7ffff8ffff0000000000000000000000000000000000000000000000,0x700000e0001e3ffffc7ffff8ffff0e00001c0000380000700000e00001c000038000070000,4398046773248,0,4398046773248⟩
def wZ360 : W := ⟨67645734912,0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000,0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,4399120257089,0,4399120257089⟩
def wZ361 : W := ⟨1090785345,0xfffffe00000000000000000000000000003fffffffffff000000000003fffff800000,0x10001020002040004080008100010200020400040800081000102000204000408000810001,0xfdfffc00000000000000000000000000003f7fff7efffe000000000003f7fff000000,0x10001fdfffc04000408000810001020002040007f7fff7efffe020002040007f7fff010001,4398046515265,0,4398046515265⟩
def wZ362 : W := ⟨4363141380,0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220,0x3beeef800000000000000000000000000000000000000000000077dddf,0x82220104440208883beeef882220104440208880411100822201044402088804111077dddf,64,0,64⟩
def wZ363 : W := ⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444,0xdbf7760000000000000000000000000000000000000000,0x12044424088848111090222120444dbf7764811109022212044424088848111090222120444,69793218561,0,69793218561⟩
def wZ364 : W := ⟨17452565520,0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888,0x17edddc000000000000000000000000000000000000000000000000000000000,0x2048884091117edddd024442048884091108122210244420488840911081222102444204888,4467856773120,0,4467856773120⟩
def wZ365 : W := ⟨4363141380,0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220,0x3beeef800000000000000000000000000000000000000000000077dddf,0x82220104440208883beeef882220104440208880411100822201044402088804111077dddf,1,0,1⟩
def wZ369 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,68719476737,0,68719476737⟩
def wZ370 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,16777216,0,16777216⟩
def wZ371 : W := ⟨34905131040,0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010,0x76dfde00000000000000000,0x449010892021124042248084490108920211240422480844901076dfdf12404224808449010,69793218561,0,69793218561⟩
def wZ372 : W := ⟨63,8388607,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,8388576,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,17043456,0,17043456⟩
def wZ373 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,4096,0,4096⟩
def wZ374 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,262144,0,262144⟩
def wZ375 : W := ⟨67645734912,0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000,0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,16777280,0,16777280⟩
def wZ376 : W := ⟨1090785345,0xfffffe00000000000000000000000000003fffffffffff000000000003fffff800000,0x10001020002040004080008100010200020400040800081000102000204000408000810001,0xfdfffc00000000000000000000000000003f7fff7efffe000000000003f7fff000000,0x10001fdfffc04000408000810001020002040007f7fff7efffe020002040007f7fff010001,64,0,64⟩
def wZ377 : W := ⟨4363141380,0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220,0x3beeef800000000000000000000000000000000000000000000077dddf,0x82220104440208883beeef882220104440208880411100822201044402088804111077dddf,17043456,0,17043456⟩
def wZ378 : W := ⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444,0xdbf7760000000000000000000000000000000000000000,0x12044424088848111090222120444dbf7764811109022212044424088848111090222120444,262144,0,262144⟩
def wZ379 : W := ⟨17452565520,0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888,0x17edddc000000000000000000000000000000000000000000000000000000000,0x2048884091117edddd024442048884091108122210244420488840911081222102444204888,16777281,0,16777281⟩
def wZ380 : W := ⟨34905131040,0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010,0x76dfde00000000000000000,0x449010892021124042248084490108920211240422480844901076dfdf12404224808449010,4096,0,4096⟩
def wZ382 : W := ⟨63,8388607,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,8388576,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,69793218561,0,69793218561⟩
def wZ383 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,281474976710656,0,281474976710656⟩
def wZ384 : W := ⟨258048,0x7fffff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00,0x7fe0ff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f807fe0ff003e00007c0000f80001f00,16781377,0,16781377⟩
def wZ385 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,4398046511104,0,4398046511104⟩
def wZ386 : W := ⟨1056964608,0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000,0x1e3ffffc7ffff8ffff0000000000000000000000000000000000000000000000,0x700000e0001e3ffffc7ffff8ffff0e00001c0000380000700000e00001c000038000070000,262144,0,262144⟩
def wZ387 : W := ⟨67645734912,0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000,0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,285942833221697,0,285942833221697⟩
def wZ388 : W := ⟨1090785345,0xfffffe00000000000000000000000000003fffffffffff000000000003fffff800000,0x10001020002040004080008100010200020400040800081000102000204000408000810001,0xfdfffc00000000000000000000000000003f7fff7efffe000000000003f7fff000000,0x10001fdfffc04000408000810001020002040007f7fff7efffe020002040007f7fff010001,16777216,0,16777216⟩
def wZ389 : W := ⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444,0xdbf7760000000000000000000000000000000000000000,0x12044424088848111090222120444dbf7764811109022212044424088848111090222120444,285941742698560,0,285941742698560⟩
def wZ390 : W := ⟨17452565520,0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888,0x17edddc000000000000000000000000000000000000000000000000000000000,0x2048884091117edddd024442048884091108122210244420488840911081222102444204888,285942833483840,0,285942833483840⟩
def wZ391 : W := ⟨34905131040,0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010,0x76dfde00000000000000000,0x449010892021124042248084490108920211240422480844901076dfdf12404224808449010,285874096967680,0,285874096967680⟩
def wZ392 : W := ⟨63,8388607,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,8388576,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,69793218624,0,69793218624⟩
def wZ393 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,4398063550529,0,4398063550529⟩
def wZ394 : W := ⟨258048,0x7fffff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00,0x7fe0ff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f807fe0ff003e00007c0000f80001f00,262145,0,262145⟩
def wZ395 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,69810257921,0,69810257921⟩
def wZ396 : W := ⟨1056964608,0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000,0x1e3ffffc7ffff8ffff0000000000000000000000000000000000000000000000,0x700000e0001e3ffffc7ffff8ffff0e00001c0000380000700000e00001c000038000070000,4398046515200,0,4398046515200⟩
def wZ397 : W := ⟨4363141380,0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220,0x3beeef800000000000000000000000000000000000000000000077dddf,0x82220104440208883beeef882220104440208880411100822201044402088804111077dddf,1073741888,0,1073741888⟩
def wZ398 : W := ⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444,0xdbf7760000000000000000000000000000000000000000,0x12044424088848111090222120444dbf7764811109022212044424088848111090222120444,69809995777,0,69809995777⟩
def wZ399 : W := ⟨17452565520,0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888,0x17edddc000000000000000000000000000000000000000000000000000000000,0x2048884091117edddd024442048884091108122210244420488840911081222102444204888,4466783031296,0,4466783031296⟩
def wZ400 : W := ⟨34905131040,0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010,0x76dfde00000000000000000,0x449010892021124042248084490108920211240422480844901076dfdf12404224808449010,4398046773313,0,4398046773313⟩
def wZ401 : W := ⟨63,8388607,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,8388576,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,4466766254080,0,4466766254080⟩
def wZ402 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,68719476801,0,68719476801⟩
def wZ403 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,4398046511169,0,4398046511169⟩
def wZ404 : W := ⟨1056964608,0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000,0x1e3ffffc7ffff8ffff0000000000000000000000000000000000000000000000,0x700000e0001e3ffffc7ffff8ffff0e00001c0000380000700000e00001c000038000070000,1073741824,0,1073741824⟩
def wZ405 : W := ⟨67645734912,0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000,0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,17043521,0,17043521⟩
def wZ406 : W := ⟨4363141380,0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220,0x3beeef800000000000000000000000000000000000000000000077dddf,0x82220104440208883beeef882220104440208880411100822201044402088804111077dddf,4466766249984,0,4466766249984⟩
def wZ407 : W := ⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444,0xdbf7760000000000000000000000000000000000000000,0x12044424088848111090222120444dbf7764811109022212044424088848111090222120444,4398046511169,0,4398046511169⟩
def wZ408 : W := ⟨17452565520,0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888,0x17edddc000000000000000000000000000000000000000000000000000000000,0x2048884091117edddd024442048884091108122210244420488840911081222102444204888,1090523200,0,1090523200⟩
def wZ409 : W := ⟨34905131040,0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010,0x76dfde00000000000000000,0x449010892021124042248084490108920211240422480844901076dfdf12404224808449010,68719743041,0,68719743041⟩
def wZ410 : W := ⟨63,8388607,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,8388576,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,0x1041001000000040000,0,0x1041001000000040000⟩
def wZ411 : W := ⟨4032,0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0,0xfffe3ffffc7ffff8f800000,0xe00001c0000380000700000e00001c0000380000700000e0fffe3ffffc7ffff8f8000e0,0x1000000000000001,0,0x1000000000000001⟩
def wZ412 : W := ⟨258048,0x7fffff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00,0x7fe0ff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f807fe0ff003e00007c0000f80001f00,0x40040040001001040,0,0x40040040001001040⟩
def wZ413 : W := ⟨16515072,0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000,0xfe3ffffc7ffff8fff80000000000000000000000000000,0xe00001c0000380000700000e000fe3ffffc7ffff8fff80e00001c0000380000700000e000,0x1000001001000000000,0,0x1000001001000000000⟩
def wZ414 : W := ⟨1056964608,0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000,0x1e3ffffc7ffff8ffff0000000000000000000000000000000000000000000000,0x700000e0001e3ffffc7ffff8ffff0e00001c0000380000700000e00001c000038000070000,0x40000040000040000000,0,0x40000040000040000000⟩
def wZ415 : W := ⟨67645734912,0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000,0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x41041041041000041041,0,0x41041041041000041041⟩
def wZ416 : W := ⟨1090785345,0xfffffe00000000000000000000000000003fffffffffff000000000003fffff800000,0x10001020002040004080008100010200020400040800081000102000204000408000810001,0xfdfffc00000000000000000000000000003f7fff7efffe000000000003f7fff000000,0x10001fdfffc04000408000810001020002040007f7fff7efffe020002040007f7fff010001,0x40000000001000,0,0x40000000001000⟩
def wZ417 : W := ⟨2181570690,0x7fffff000000000000000007fffff000001fffffc00000000000000001fffffc00000000000,0x102000204000408000810001020002040004080008100010200020400040800081000102,0x7ffefd000000000000000007ffefd000001fffbf400000000000000001fffbf400000000000,0x7ffefd000204000408000817ffefd000205fffbf400081000102000205fffbf400081000102,0x1041000000001000000,0,0x1041000000001000000⟩
def wZ418 : W := ⟨4363141380,0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220,0x3beeef800000000000000000000000000000000000000000000077dddf,0x82220104440208883beeef882220104440208880411100822201044402088804111077dddf,0x40001000000040000,0,0x40001000000040000⟩
def wZ419 : W := ⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444,0xdbf7760000000000000000000000000000000000000000,0x12044424088848111090222120444dbf7764811109022212044424088848111090222120444,0x1000000041000000001,0,0x1000000041000000001⟩
def wZ420 : W := ⟨17452565520,0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888,0x17edddc000000000000000000000000000000000000000000000000000000000,0x2048884091117edddd024442048884091108122210244420488840911081222102444204888,0x40000040041040041041,0,0x40000040041040041041⟩
def wZ421 : W := ⟨34905131040,0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010,0x76dfde00000000000000000,0x449010892021124042248084490108920211240422480844901076dfdf12404224808449010,0x40001001001000000041,0,0x40001001001000000041⟩
theorem wireListValid {M target ngoal m60 guard binit K : ℕ}
    {lanes : List (ℕ × ℕ)} {A : List ℕ} {ws : List W}
    (s : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (e : ws = mkInpwA M target lanes A) :
    checkNodeA M target ngoal m60 guard binit K lanes ws A = true := by
  rw [e]
  exact checkNodeA_mk s

def transportFits (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  ((avList M A).map (permGateWord xs)).all (fun x => (avList M' A').contains x)

theorem mapBound (xs : List (ℕ × ℕ)) {M M' k k' : ℕ} {A A' : List ℕ}
    (chk : transportFits xs M M' A A' = true)
    (hk : k ≤ k') (known : SubRefuteFrom M' A' k') : SubRefuteFrom M A k := by
  unfold transportFits at chk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at chk
  obtain ⟨⟨hm, ht⟩, hs⟩ := chk
  intro hb
  have hp := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hm, ht] at hp
  apply known
  apply build_mono (build_subset hp ?_) hk
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mem_avList_iff_mem_avMA.mp (hs _ (List.mem_map.mpr ⟨x, mem_avList_iff_mem_avMA.mpr hx, rfl⟩))

def readPair (fallback : Nat → Nat × Nat) (w : Nat) : List (Nat × (Nat × Nat)) → Nat × Nat
  | [] => fallback w
  | p :: ps => if p.1 = w then p.2 else readPair fallback w ps

theorem readPair_eq {fallback : Nat → Nat × Nat} {ps : List (Nat × (Nat × Nat))}
    (h : ps.all (fun p => decide (p.2 = fallback p.1)) = true) (w : Nat) :
    readPair fallback w ps = fallback w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hh := List.all_eq_true.mp h
    have h₁ := of_decide_eq_true (hh p (List.mem_cons_self ..))
    have h₂ := List.all_eq_true.mpr (fun q hq => hh q (List.mem_cons_of_mem _ hq))
    change (if p.1 = w then p.2 else readPair fallback w ps) = fallback w
    split
    next eq => exact h₁.trans (congrArg fallback eq)
    next => exact ih h₂

def pairFields (M target w : Nat) : Nat × Nat :=
  let ps := mkPairs M target (List.range NM)
  (loOf ps w, hiOf ps w)

def packFromPair (values : Nat → Nat × Nat) (lanes : List (Nat × Nat)) (w : Nat) : W :=
  let p := values w
  let d := p.1 ^^^ p.2
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, p.1, p.2, p.1 &&& d, d, a, b, a ||| b⟩

def cachedBank (M : Nat) (A : List Nat) (L : List (Nat × Nat)) (values : Nat → Nat × Nat) : List W :=
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (packFromPair values L)

theorem cachedBank_eq {M target : Nat} {A : List Nat} {L : List (Nat × Nat)}
    {f : Nat → Nat × Nat} (hf : ∀ w, f w = pairFields M target w) :
    cachedBank M A L f = mkInpwA M target L A := by
  have e : f = pairFields M target := funext hf
  subst f
  rfl

def pairData29127 : List (Nat × (Nat × Nat)) := [(7,(0x1f,0x18c63)),(448,(0x7fe0,0x21084)),(4161,(0xf83e0,0x8421)),(8322,(0x7c00,0x5294a)),(16644,(0x1f,0xa5294)),(28672,(0xf8000,0xc6318))]
abbrev pairMap29127 (w : Nat) := readPair (pairFields 29127 4292) w pairData29127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq29127 (w : Nat) : pairMap29127 w = pairFields 29127 4292 w := readPair_eq (ps := pairData29127) (fallback := pairFields 29127 4292) (by decide +kernel) w
def pairData11799405 : List (Nat × (Nat × Nat)) := [(45,(0x7f,0x70e1c387)),(2880,(0x1fff80,0x183060c18)),(262209,(0xfe03f80,0x10204081)),(1048836,(0x7f,0x2850a1428)),(2097672,(0x7f0000000,0x122448912)),(8390688,(0x1fc000,0x448912244)),(11796480,(0x7ffe00000,0x60c183060))]
abbrev pairMap11799405 (w : Nat) := readPair (pairFields 11799405 2361412) w pairData11799405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq11799405 (w : Nat) : pairMap11799405 w = pairFields 11799405 2361412 w := readPair_eq (ps := pairData11799405) (fallback := pairFields 11799405 2361412) (by decide +kernel) w
def pairData117440967 : List (Nat × (Nat × Nat)) := [(7,(0xf,0x33333)),(448,(0xff0,0x44444)),(16777281,(0xf0,0x99999)),(33554562,(0xff00,0x22222)),(67109124,(0xf000f,0x44444)),(117440512,(0xff000,0x88888))]
abbrev pairMap117440967 (w : Nat) := readPair (pairFields 117440967 100663492) w pairData117440967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq117440967 (w : Nat) : pairMap117440967 w = pairFields 117440967 100663492 w := readPair_eq (ps := pairData117440967) (fallback := pairFields 117440967 100663492) (by decide +kernel) w
def pairData251659215 : List (Nat × (Nat × Nat)) := [(15,(0x7f,0x70e1c387)),(960,(0x1fff80,0x183060c18)),(16777281,(0x3f80,0x2142850a1)),(33554562,(0xfffc000,0x20408102)),(67109124,(0x7f000007f,0x81020408)),(134218248,(0x0,0x54a952a54)),(251658240,(0x7ffe00000,0x60c183060))]
abbrev pairMap251659215 (w : Nat) := readPair (pairFields 251659215 100663492) w pairData251659215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq251659215 (w : Nat) : pairMap251659215 w = pairFields 251659215 100663492 w := readPair_eq (ps := pairData251659215) (fallback := pairFields 251659215 100663492) (by decide +kernel) w
def pairData255652800 : List (Nat × (Nat × Nat)) := [(960,(0xffff,0x303030303030303)),(61440,(0xff0000,0x1c1c1c1c1c1c1c1c)),(3932160,(0xffffff000000,0x2020202020202020)),(17043520,(0xffff00ff,0x4040404040404040)),(34087040,(0xff00ff0000ff00,0x404040404040404)),(68174080,(0xff00000000000000,0x2929292929292929)),(136348160,(0xff0000000000,0x9292929292929292)),(251658240,(0xffff000000000000,0xc0c0c0c0c0c0c0c0))]
abbrev pairMap255652800 (w : Nat) := readPair (pairFields 255652800 103551168) w pairData255652800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq255652800 (w : Nat) : pairMap255652800 w = pairFields 255652800 103551168 w := readPair_eq (ps := pairData255652800) (fallback := pairFields 255652800 103551168) (by decide +kernel) w
def pairData889195893 : List (Nat × (Nat × Nat)) := [(53,(0x7f,0x70e1c387)),(3392,(0x1fff80,0x183060c18)),(16777281,(0x3f80,0x2142850a1)),(67109124,(0xfe0007f,0x81020408)),(268436496,(0x7f0000000,0x122448912)),(536872992,(0x1fc000,0x448912244)),(889192448,(0x7ffe00000,0x60c183060))]
abbrev pairMap889195893 (w : Nat) := readPair (pairFields 889195893 335546436) w pairData889195893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq889195893 (w : Nat) : pairMap889195893 w = pairFields 889195893 335546436 w := readPair_eq (ps := pairData889195893) (fallback := pairFields 889195893 335546436) (by decide +kernel) w
def pairData889412981 : List (Nat × (Nat × Nat)) := [(53,(0x3ff,0x1c0701c0701c07)),(3392,(0x3ffffc00,0x60180601806018)),(217088,(0xffc0000000,0x380e0380e0380e0)),(16781377,(0xffc00ffc00,0x405014050140501)),(67125508,(0x3ff00000003ff,0xa0280a0280a028)),(268502032,(0xffc000000000000,0x148521485214852)),(537004064,(0x3ff00000,0xa1284a1284a1284)),(889192448,(0xfffff0000000000,0xc0300c0300c0300))]
abbrev pairMap889412981 (w : Nat) := readPair (pairFields 889412981 335550532) w pairData889412981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq889412981 (w : Nat) : pairMap889412981 w = pairFields 889412981 335550532 w := readPair_eq (ps := pairData889412981) (fallback := pairFields 889412981 335550532) (by decide +kernel) w
def pairData988286650 : List (Nat × (Nat × Nat)) := [(58,(0x0,0x3c0f03c0f03c0f)),(3712,(0xfffff,0xc0300c0300c030)),(15204352,(0xfffff00000,0x300c0300c0300c0)),(34078850,(0x3ff003ff003ff,0x4010040100401)),(136315400,(0xffc0000000,0x449124491244912)),(272630800,(0xffc000000000000,0x190641906419064)),(545261600,(0xffc00,0xa2288a2288a2288)),(973078528,(0xfffff0000000000,0xc0300c0300c0300))]
abbrev pairMap988286650 (w : Nat) := readPair (pairFields 988286650 304613504) w pairData988286650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq988286650 (w : Nat) : pairMap988286650 w = pairFields 988286650 304613504 w := readPair_eq (ps := pairData988286650) (fallback := pairFields 988286650 304613504) (by decide +kernel) w
def pairData68719476735 : List (Nat × (Nat × Nat)) := [(63,(0x7fffff,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f)),(4032,(0xfffffffffffffffff800000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e0)),(258048,(0x7fffff00000000000000000000000,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00)),(16515072,(0xfffffffffffffffff80000000000000000000000000000,0xe00001c0000380000700000e00001c0000380000700000e00001c0000380000700000e000)),(1056964608,(0x1fffffffffffffffff0000000000000000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000070000)),(1090785345,(0xfffffe00000000000000000000000000003fffffffffff000000000003fffff800000,0x10001020002040004080008100010200020400040800081000102000204000408000810001)),(2181570690,(0x7fffff000000000000000007fffff000001fffffc00000000000000001fffffc00000000000,0x102000204000408000810001020002040004080008100010200020400040800081000102)),(4363141380,(0x3fffff80000000000000000000000000000000000000000000007fffff,0x82220104440208880411100822201044402088804111008222010444020888041110082220)),(8726282760,(0xfffffe0000000000000000000000000000000000000000,0x120444240888481110902221204442408884811109022212044424088848111090222120444)),(17452565520,(0x1fffffc000000000000000000000000000000000000000000000000000000000,0x204888409110812221024442048884091108122210244420488840911081222102444204888)),(34905131040,(0xfffffe00000000000000000,0x449010892021124042248084490108920211240422480844901089202112404224808449010)),(67645734912,(0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000))]
abbrev pairMap68719476735 (w : Nat) := readPair (pairFields 68719476735 3593214148) w pairData68719476735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairMapEq68719476735 (w : Nat) : pairMap68719476735 w = pairFields 68719476735 3593214148 w := readPair_eq (ps := pairData68719476735) (fallback := pairFields 68719476735 3593214148) (by decide +kernel) w
abbrev packedValue0 : Nat := ((34087042 * 4294967296 + 136348168) * 4294967296 + 545392672)
abbrev packedValue1 : Nat := ((35135618 * 4294967296 + 144803336) * 4294967296 + 1619404897)
abbrev packedValue2 : Nat := ((35135874 * 4294967296 + 140610072) * 4294967296 + 1635915808)
abbrev packedValue3 : Nat := ((35135622 * 4294967296 + 144868888) * 4294967296 + 2709919776)
abbrev packedValue4 : Nat := ((35152002 * 4294967296 + 140675592) * 4294967296 + 2692880416)
abbrev packedValue5 : Nat := ((36184194 * 4294967296 + 140609032) * 4294967296 + 1619138592)
abbrev packedValue6 : Nat := ((35135618 * 4294967296 + 140609032) * 4294967296 + 1619138592)
abbrev packedValue7 : Nat := ((35135618 * 4294967296 + 144737816) * 4294967296 + 562436257)
abbrev packedValue8 : Nat := ((35135874 * 4294967296 + 140544552) * 4294967296 + 578947168)
abbrev packedValue9 : Nat := ((35135622 * 4294967296 + 144803368) * 4294967296 + 1652951136)
abbrev packedValue10 : Nat := ((35152002 * 4294967296 + 140610072) * 4294967296 + 1635911776)
abbrev packedValue11 : Nat := ((36184194 * 4294967296 + 140543512) * 4294967296 + 562169952)
abbrev packedValue12 : Nat := ((35135618 * 4294967296 + 140543512) * 4294967296 + 562169952)
abbrev packedValue13 : Nat := ((36184194 * 4294967296 + 148931080) * 4294967296 + 545658977)
abbrev packedValue14 : Nat := ((36184450 * 4294967296 + 144737816) * 4294967296 + 562169888)
abbrev packedValue15 : Nat := ((36184198 * 4294967296 + 148996632) * 4294967296 + 1636173856)
abbrev packedValue16 : Nat := ((36200578 * 4294967296 + 144803336) * 4294967296 + 1619134496)
abbrev packedValue17 : Nat := ((37232770 * 4294967296 + 144736776) * 4294967296 + 545392672)
abbrev packedValue18 : Nat := ((36184194 * 4294967296 + 144736776) * 4294967296 + 545392672)
abbrev packedValue19 : Nat := ((35135618 * 4294967296 + 144736776) * 4294967296 + 1636178018)
abbrev packedValue20 : Nat := ((35135874 * 4294967296 + 140543512) * 4294967296 + 1652688929)
abbrev packedValue21 : Nat := ((35135622 * 4294967296 + 144802328) * 4294967296 + 2726692897)
abbrev packedValue22 : Nat := ((35152002 * 4294967296 + 140609032) * 4294967296 + 2709653537)
abbrev packedValue23 : Nat := ((36184194 * 4294967296 + 140542472) * 4294967296 + 1635911713)
abbrev packedValue24 : Nat := ((35135618 * 4294967296 + 140542472) * 4294967296 + 1635911713)
abbrev packedValue25 : Nat := ((35135618 * 4294967296 + 417432088) * 4294967296 + 545921121)
abbrev packedValue26 : Nat := ((35135874 * 4294967296 + 413238824) * 4294967296 + 562432032)
abbrev packedValue27 : Nat := ((35135622 * 4294967296 + 417497640) * 4294967296 + 1636436000)
abbrev packedValue28 : Nat := ((35152002 * 4294967296 + 413304344) * 4294967296 + 1619396640)
abbrev packedValue29 : Nat := ((36184194 * 4294967296 + 413237784) * 4294967296 + 545654816)
abbrev packedValue30 : Nat := ((35135618 * 4294967296 + 413237784) * 4294967296 + 545654816)
abbrev packedValue31 : Nat := ((35135618 * 4294967296 + 144736776) * 4294967296 + 545658977)
abbrev packedValue32 : Nat := ((35135874 * 4294967296 + 140543512) * 4294967296 + 562169888)
abbrev packedValue33 : Nat := ((35135622 * 4294967296 + 144802328) * 4294967296 + 1636173856)
abbrev packedValue34 : Nat := ((35152002 * 4294967296 + 140609032) * 4294967296 + 1619134496)
abbrev packedValue35 : Nat := ((36184194 * 4294967296 + 140542472) * 4294967296 + 545392672)
abbrev packedValue36 : Nat := ((35135618 * 4294967296 + 140542472) * 4294967296 + 545392672)
abbrev packedValue37 : Nat := ((37249414 * 4294967296 + 426021449) * 4294967296 + 613296290)
abbrev packedValue38 : Nat := ((130 * 4294967296 + 136348168) * 4294967296 + 545392672)
abbrev packedValue39 : Nat := ((130 * 4294967296 + 677545480) * 4294967296 + 1635915808)
abbrev packedValue40 : Nat := ((134 * 4294967296 + 681673224) * 4294967296 + 545396768)
abbrev packedValue41 : Nat := ((130 * 4294967296 + 413238792) * 4294967296 + 1619404896)
abbrev packedValue42 : Nat := ((130 * 4294967296 + 409043480) * 4294967296 + 545658912)
abbrev packedValue43 : Nat := ((130 * 4294967296 + 409109016) * 4294967296 + 562173984)
abbrev packedValue44 : Nat := ((130 * 4294967296 + 409043464) * 4294967296 + 545396768)
abbrev packedValue45 : Nat := ((134 * 4294967296 + 1227132472) * 4294967296 + 3817748640)
abbrev packedValue46 : Nat := ((532610 * 4294967296 + 136348168) * 4294967296 + 545392672)
abbrev packedValue47 : Nat := ((549506 * 4294967296 + 404850200) * 4294967296 + 545654816)
abbrev packedValue48 : Nat := ((549254 * 4294967296 + 409110024) * 4294967296 + 545654816)
abbrev packedValue49 : Nat := ((532866 * 4294967296 + 404850200) * 4294967296 + 1636436064)
abbrev packedValue50 : Nat := ((533122 * 4294967296 + 673286664) * 4294967296 + 545654816)
abbrev packedValue51 : Nat := ((532870 * 4294967296 + 673285640) * 4294967296 + 1619400737)
abbrev packedValue52 : Nat := ((532866 * 4294967296 + 404850184) * 4294967296 + 545654816)
abbrev packedValue53 : Nat := ((565890 * 4294967296 + 140542504) * 4294967296 + 545392673)
abbrev packedValue54 : Nat := ((565638 * 4294967296 + 144802328) * 4294967296 + 545392673)
abbrev packedValue55 : Nat := ((549250 * 4294967296 + 140542504) * 4294967296 + 1636173921)
abbrev packedValue56 : Nat := ((549506 * 4294967296 + 408978968) * 4294967296 + 545392673)
abbrev packedValue57 : Nat := ((549254 * 4294967296 + 408977944) * 4294967296 + 1619138594)
abbrev packedValue58 : Nat := ((549250 * 4294967296 + 140542488) * 4294967296 + 545392673)
abbrev packedValue59 : Nat := ((565638 * 4294967296 + 140609048) * 4294967296 + 545392736)
abbrev packedValue60 : Nat := ((565386 * 4294967296 + 144868872) * 4294967296 + 545392736)
abbrev packedValue61 : Nat := ((548998 * 4294967296 + 140609048) * 4294967296 + 1636173984)
abbrev packedValue62 : Nat := ((549254 * 4294967296 + 409045512) * 4294967296 + 545392736)
abbrev packedValue63 : Nat := ((549002 * 4294967296 + 409044488) * 4294967296 + 1619138657)
abbrev packedValue64 : Nat := ((548998 * 4294967296 + 140609032) * 4294967296 + 545392736)
abbrev packedValue65 : Nat := ((549254 * 4294967296 + 136348184) * 4294967296 + 1619138592)
abbrev packedValue66 : Nat := ((549002 * 4294967296 + 140608008) * 4294967296 + 1619138592)
abbrev packedValue67 : Nat := ((532614 * 4294967296 + 136348184) * 4294967296 + 2709919840)
abbrev packedValue68 : Nat := ((532870 * 4294967296 + 404784648) * 4294967296 + 1619138592)
abbrev packedValue69 : Nat := ((532618 * 4294967296 + 404783624) * 4294967296 + 2692884513)
abbrev packedValue70 : Nat := ((532614 * 4294967296 + 136348168) * 4294967296 + 1619138592)
abbrev packedValue71 : Nat := ((549250 * 4294967296 + 136348184) * 4294967296 + 562169888)
abbrev packedValue72 : Nat := ((548998 * 4294967296 + 140608008) * 4294967296 + 562169888)
abbrev packedValue73 : Nat := ((532610 * 4294967296 + 136348184) * 4294967296 + 1652951136)
abbrev packedValue74 : Nat := ((532866 * 4294967296 + 404784648) * 4294967296 + 562169888)
abbrev packedValue75 : Nat := ((532614 * 4294967296 + 404783624) * 4294967296 + 1635915809)
abbrev packedValue76 : Nat := ((532610 * 4294967296 + 136348168) * 4294967296 + 562169888)
abbrev packedValue77 : Nat := ((549250 * 4294967296 + 136348184) * 4294967296 + 545392672)
abbrev packedValue78 : Nat := ((548998 * 4294967296 + 140608008) * 4294967296 + 545392672)
abbrev packedValue79 : Nat := ((532610 * 4294967296 + 136348184) * 4294967296 + 1636173920)
abbrev packedValue80 : Nat := ((532866 * 4294967296 + 404784648) * 4294967296 + 545392672)
abbrev packedValue81 : Nat := ((532614 * 4294967296 + 404783624) * 4294967296 + 1619138593)
abbrev packedValue82 : Nat := ((599186 * 4294967296 + 954437176) * 4294967296 + 3800705186)
abbrev packedValue83 : Nat := ((616090 * 4294967296 + 1772524120) * 4294967296 + 2727495973)
abbrev L0 : List (ℕ × ℕ) := []
def I0 : List W := [wZ0,wZ1,wZ2,wZ3,wZ4]
abbrev f0 (k : ℕ) (s : St) : Bool := !noptF 455 196 259 0x1ff 0 k s.ls s.pz s.ws
abbrev r0 : List St := (I0.sublists.filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L1 : List (ℕ × ℕ) := [(455,4)]
def I1 : List W := [wZ5,wZ6,wZ7,wZ8,wZ9]
abbrev f1 (k : ℕ) (s : St) : Bool := !noptF 29127 4292 24835 0xfffff 32 k s.ls s.pz s.ws
abbrev r1 : List St := (I1.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L4 : List (ℕ × ℕ) := [(455,4)]
def I4 : List W := [wZ10,wZ5,wZ6,wZ7,wZ8,wZ9]
abbrev f4 (k : ℕ) (s : St) : Bool := !noptF 29127 4292 24835 0xfffff 32 k s.ls s.pz s.ws
abbrev r4 : List St := (I4.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L7 : List (ℕ × ℕ) := [(352407573,7),(477102108,7),(3461133,6),(221564928,6)]
def I7 : List W := [wZ11,wZ12,wZ13,wZ14,wZ15,wZ16]
abbrev f7 (k : ℕ) (s : St) : Bool := !noptF 494260253 337907716 156352537 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r7 : List St := (I7.sublists.filter (okRoot 0xfffffffffffffff 8521760 9320610 9)).map (fun l => ⟨0, Nat.sub 9320610 (sumC l), l⟩)
abbrev L11 : List (ℕ × ℕ) := []
def I11 : List W := [wZ17,wZ18,wZ19,wZ20,wZ21]
abbrev f11 (k : ℕ) (s : St) : Bool := !noptF 11537196 2099204 9437992 0x3ffff 0 k s.ls s.pz s.ws
abbrev r11 : List St := (I11.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L13 : List (ℕ × ℕ) := [(9701733,7),(3408717,7),(11537196,6),(2405,4)]
def I13 : List W := [wZ22,wZ23,wZ24,wZ25,wZ26,wZ27]
abbrev f13 (k : ℕ) (s : St) : Bool := !noptF 11799405 2361412 9437993 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev r13 : List St := (I13.sublists.filter (okRoot 0x7ffffffff 8521760 9578593 8)).map (fun l => ⟨0, Nat.sub 9578593 (sumC l), l⟩)
abbrev L20 : List (ℕ × ℕ) := [(352322901,7),(872418612,7),(2405,4),(822086720,4)]
def I20 : List W := [wZ28,wZ29,wZ30,wZ31,wZ32,wZ33]
abbrev f20 (k : ℕ) (s : St) : Bool := !noptF 889195893 335546436 553649457 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev r20 : List St := (I20.sublists.filter (okRoot 0x7ffffffff 8521760 9320480 7)).map (fun l => ⟨0, Nat.sub 9320480 (sumC l), l⟩)
abbrev L24 : List (ℕ × ℕ) := [(352322901,6),(872418612,6),(822086720,4),(2405,4),(620759360,4)]
def I24 : List W := [wZ34,wZ35,wZ36,wZ30,wZ37,wZ38,wZ33]
abbrev f24 (k : ℕ) (s : St) : Bool := !noptF 889195893 335546436 553649457 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r24 : List St := (I24.sublists.filter (okRoot 0x7ffffffff 545392672 579479584 6)).map (fun l => ⟨0, Nat.sub 579479584 (sumC l), l⟩)
abbrev L29 : List (ℕ × ℕ) := [(889195893,8),(352322901,7),(872418612,7),(889412928,7),(822287424,6),(153957,6),(620910912,6),(620759360,4),(822086720,4)]
def I29 : List W := [wZ39,wZ40,wZ41,wZ42,wZ43,wZ44,wZ45]
abbrev f29 (k : ℕ) (s : St) : Bool := !noptF 889412981 335550532 553862449 0xfffffffffffffff 9150170671482912 k s.ls s.pz s.ws
def r29 : List St := [⟨0,9721986528184416,[wZ39,wZ40,wZ41,wZ42,wZ43,wZ44]⟩,⟨0,9726454367914016,[wZ39,wZ40,wZ41,wZ42,wZ43,wZ45]⟩,⟨0,10003461521672224,[wZ39,wZ40,wZ41,wZ42,wZ44,wZ45]⟩,⟨0,9721986528188448,[wZ39,wZ40,wZ41,wZ43,wZ44,wZ45]⟩,⟨0,9721986528184352,[wZ39,wZ40,wZ41,wZ42,wZ43,wZ44,wZ45]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq29 : (I29.sublists.filter (okRoot 0xfffffffffffffff 9150170671482912 10579745218111649 9)).map (fun l => ⟨0, Nat.sub 10579745218111649 (sumC l), l⟩) = r29 := by decide +kernel
abbrev L32 : List (ℕ × ℕ) := [(954207744,6)]
def I32 : List W := [wZ46,wZ47,wZ48,wZ49,wZ50,wZ51,wZ52]
abbrev f32 (k : ℕ) (s : St) : Bool := !noptF 988286650 304613504 683673146 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev r32 : List St := (I32.sublists.filter (okRoot 0xfffffffffffffff 32 34 8)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L37 : List (ℕ × ℕ) := [(9701733,6),(153957,6),(3461133,6),(3408717,6)]
def I37 : List W := [wZ53,wZ54,wZ55,wZ56,wZ57,wZ58,wZ59,wZ60]
abbrev f37 (k : ℕ) (s : St) : Bool := !noptF 11983725 2365508 9618217 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r37 : List St := (I37.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
abbrev L39 : List (ℕ × ℕ) := [(1863687,6),(29127,6),(3461133,6),(3408717,6)]
def I39 : List W := [wZ61,wZ62,wZ63,wZ64,wZ65,wZ66,wZ67,wZ68]
abbrev f39 (k : ℕ) (s : St) : Bool := !noptF 3994575 2887876 1106699 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r39 : List St := (I39.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
abbrev L41 : List (ℕ × ℕ) := [(9701733,6),(3408717,6)]
def I41 : List W := [wZ69,wZ22,wZ70,wZ71,wZ25,wZ72,wZ27]
abbrev f41 (k : ℕ) (s : St) : Bool := !noptF 11799405 2361412 9437993 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r41 : List St := (I41.sublists.filter (okRoot 0x7ffffffff 2080 2080 6)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev L48 : List (ℕ × ℕ) := []
def I48 : List W := [wZ73,wZ74,wZ75,wZ76,wZ77,wZ78]
abbrev f48 (k : ℕ) (s : St) : Bool := !noptF 698616384 2361408 696254976 0xfffff 0 k s.ls s.pz s.ws
abbrev r48 : List St := (I48.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L54 : List (ℕ × ℕ) := [(11012778,5)]
def I54 : List W := [wZ79,wZ80,wZ81,wZ82,wZ83,wZ84,wZ85,wZ86]
abbrev f54 (k : ℕ) (s : St) : Bool := !noptF 715827882 36178048 679649834 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev r54 : List St := (I54.sublists.filter (okRoot 0x3ffffffffffff 32 33 6)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L56 : List (ℕ × ℕ) := [(40802191782,6),(15036055566,6),(3670926,6),(9963942,6),(45108341418,7),(11184768,5)]
def I56 : List W := [wZ87,wZ88,wZ89,wZ90,wZ91,wZ92,wZ93,wZ94,wZ95]
abbrev f56 (k : ℕ) (s : St) : Bool := !noptF 49404373934 2150107268 47254266666 0xfffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r56 : List St := (I56.sublists.filter (okRoot 0xfffffffffffffffffffff 34905131040 38143666338 8)).map (fun l => ⟨0, Nat.sub 38143666338 (sumC l), l⟩)
abbrev L58 : List (ℕ × ℕ) := [(11799405,7),(3670926,6),(1835015,4),(455,4)]
def I58 : List W := [wZ96,wZ97,wZ98,wZ99,wZ100,wZ101,wZ102,wZ103]
abbrev f58 (k : ℕ) (s : St) : Bool := !noptF 12323823 2885828 9437995 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r58 : List St := (I58.sublists.filter (okRoot 0xffffffffffffff 8521760 9320544 7)).map (fun l => ⟨0, Nat.sub 9320544 (sumC l), l⟩)
abbrev L59 : List (ℕ × ℕ) := [(12323823,8),(39728449893,6),(13962051597,6)]
def I59 : List W := [wZ104,wZ105,wZ106,wZ107,wZ108,wZ109,wZ110,wZ111,wZ112]
abbrev f59 (k : ℕ) (s : St) : Bool := !noptF 50478189551 3224111300 47254078251 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r59 : List St := (I59.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 133152 141472 8)).map (fun l => ⟨0, Nat.sub 141472 (sumC l), l⟩)
abbrev L60 : List (ℕ × ℕ) := [(153957,6),(40802191782,6),(7516221447,6)]
def I60 : List W := [wZ113,wZ114,wZ115,wZ116,wZ117,wZ118,wZ119,wZ120,wZ121]
abbrev f60 (k : ℕ) (s : St) : Bool := !noptF 50466061295 3221231812 47244829483 0x7ffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r60 : List St := (I60.sublists.filter (okRoot 0x7ffffffffffffffffffffff 133152 141474 8)).map (fun l => ⟨0, Nat.sub 141474 (sumC l), l⟩)
abbrev L63 : List (ℕ × ℕ) := []
def I63 : List W := [wZ122,wZ123,wZ124,wZ125,wZ126,wZ127,wZ128,wZ129]
abbrev f63 (k : ℕ) (s : St) : Bool := !noptF 46182349504 3224115392 42958234112 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev r63 : List St := (I63.sublists.filter (okRoot 0x7fffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L64 : List (ℕ × ℕ) := [(11983725,8),(10385895,8),(3994575,8),(12061614,7),(39728449893,6),(13962051597,6),(40802191782,6),(7516221447,6),(15036055566,6),(11012778,5),(49404373934,9),(50478189551,9),(50466061295,9),(50478379055,9),(46182349504,7)]
def I64 : List W := [wZ130,wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]
abbrev f64 (k : ℕ) (s : St) : Bool := !noptF 50478382063 3224115396 47254266667 0x3fffffffffffffffffffffffffffffffffffff packedValue0 k s.ls s.pz s.ws
def r64 : List St := [⟨0,packedValue1,[wZ130,wZ131,wZ132,wZ133,wZ135,wZ136,wZ137,wZ138]⟩,⟨0,packedValue2,[wZ130,wZ131,wZ132,wZ134,wZ135,wZ136,wZ137,wZ138]⟩,⟨0,packedValue3,[wZ130,wZ131,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138]⟩,⟨0,packedValue4,[wZ130,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138]⟩,⟨0,packedValue5,[wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138]⟩,⟨0,packedValue6,[wZ130,wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138]⟩,⟨0,packedValue7,[wZ130,wZ131,wZ132,wZ133,wZ135,wZ136,wZ137,wZ139]⟩,⟨0,packedValue8,[wZ130,wZ131,wZ132,wZ134,wZ135,wZ136,wZ137,wZ139]⟩,⟨0,packedValue9,[wZ130,wZ131,wZ133,wZ134,wZ135,wZ136,wZ137,wZ139]⟩,⟨0,packedValue10,[wZ130,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ139]⟩,⟨0,packedValue11,[wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ139]⟩,⟨0,packedValue12,[wZ130,wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ139]⟩,⟨0,packedValue13,[wZ130,wZ131,wZ132,wZ133,wZ135,wZ136,wZ138,wZ139]⟩,⟨0,packedValue14,[wZ130,wZ131,wZ132,wZ134,wZ135,wZ136,wZ138,wZ139]⟩,⟨0,packedValue15,[wZ130,wZ131,wZ133,wZ134,wZ135,wZ136,wZ138,wZ139]⟩,⟨0,packedValue16,[wZ130,wZ132,wZ133,wZ134,wZ135,wZ136,wZ138,wZ139]⟩,⟨0,packedValue17,[wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ138,wZ139]⟩,⟨0,packedValue18,[wZ130,wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ138,wZ139]⟩,⟨0,packedValue19,[wZ130,wZ131,wZ132,wZ133,wZ135,wZ137,wZ138,wZ139]⟩,⟨0,packedValue20,[wZ130,wZ131,wZ132,wZ134,wZ135,wZ137,wZ138,wZ139]⟩,⟨0,packedValue21,[wZ130,wZ131,wZ133,wZ134,wZ135,wZ137,wZ138,wZ139]⟩,⟨0,packedValue22,[wZ130,wZ132,wZ133,wZ134,wZ135,wZ137,wZ138,wZ139]⟩,⟨0,packedValue23,[wZ131,wZ132,wZ133,wZ134,wZ135,wZ137,wZ138,wZ139]⟩,⟨0,packedValue24,[wZ130,wZ131,wZ132,wZ133,wZ134,wZ135,wZ137,wZ138,wZ139]⟩,⟨0,packedValue25,[wZ130,wZ131,wZ132,wZ133,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue26,[wZ130,wZ131,wZ132,wZ134,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue27,[wZ130,wZ131,wZ133,wZ134,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue28,[wZ130,wZ132,wZ133,wZ134,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue29,[wZ131,wZ132,wZ133,wZ134,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue30,[wZ130,wZ131,wZ132,wZ133,wZ134,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue31,[wZ130,wZ131,wZ132,wZ133,wZ135,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue32,[wZ130,wZ131,wZ132,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue33,[wZ130,wZ131,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue34,[wZ130,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue35,[wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]⟩,⟨0,packedValue36,[wZ130,wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq64 : (I64.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff packedValue0 packedValue37 10)).map (fun l => ⟨0, Nat.sub packedValue37 (sumC l), l⟩) = r64 := by decide +kernel
abbrev L65 : List (ℕ × ℕ) := [(455,4)]
def I65 : List W := [wZ140,wZ141,wZ142,wZ143,wZ144,wZ145]
abbrev f65 (k : ℕ) (s : St) : Bool := !noptF 117440967 100663492 16777475 0xfffff 32 k s.ls s.pz s.ws
abbrev r65 : List St := (I65.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L69 : List (ℕ × ℕ) := [(620759360,4),(352322880,4)]
def I69 : List W := [wZ146,wZ147,wZ148,wZ149,wZ150,wZ151]
abbrev f69 (k : ℕ) (s : St) : Bool := !noptF 889195840 335546432 553649408 0xffff 2080 k s.ls s.pz s.ws
abbrev r69 : List St := (I69.sublists.filter (okRoot 0xffff 2080 2080 4)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev L71 : List (ℕ × ℕ) := [(117469632,6),(29127,6),(117440967,6),(117469191,6),(83906885,5)]
def I71 : List W := [wZ152,wZ153,wZ154,wZ155,wZ156,wZ157,wZ158]
abbrev f71 (k : ℕ) (s : St) : Bool := !noptF 117469639 100667588 16802051 0xfffffffff 545392672 k s.ls s.pz s.ws
abbrev r71 : List St := (I71.sublists.filter (okRoot 0xfffffffff 545392672 579213409 7)).map (fun l => ⟨0, Nat.sub 579213409 (sumC l), l⟩)
abbrev L72 : List (ℕ × ℕ) := [(117440967,6)]
def I72 : List W := [wZ159,wZ160,wZ161,wZ162,wZ163,wZ164,wZ165]
abbrev f72 (k : ℕ) (s : St) : Bool := !noptF 385877463 369098948 16778515 0xfffffffff 32 k s.ls s.pz s.ws
abbrev r72 : List St := (I72.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L76 : List (ℕ × ℕ) := [(85197120,4)]
def I76 : List W := [wZ166,wZ167,wZ168,wZ169,wZ170,wZ171]
abbrev f76 (k : ℕ) (s : St) : Bool := !noptF 119275968 101449920 17826048 0x3ffff 32 k s.ls s.pz s.ws
abbrev r76 : List St := (I76.sublists.filter (okRoot 0x3ffff 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L79 : List (ℕ × ℕ) := [(119275527,6),(117440967,6),(119275968,5),(1311045,4),(1573254,4)]
def I79 : List W := [wZ172,wZ173,wZ174,wZ175,wZ176,wZ177,wZ178]
abbrev f79 (k : ℕ) (s : St) : Bool := !noptF 119275975 101449924 17826051 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r79 : List St := (I79.sublists.filter (okRoot 0x7ffffffff 545392672 579475488 6)).map (fun l => ⟨0, Nat.sub 579475488 (sumC l), l⟩)
abbrev L82 : List (ℕ × ℕ) := [(221512512,6)]
def I82 : List W := [wZ179,wZ180,wZ181,wZ182,wZ183,wZ184,wZ185]
abbrev f82 (k : ℕ) (s : St) : Bool := !noptF 255591360 103547072 152044288 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r82 : List St := (I82.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L84 : List (ℕ × ℕ) := [(117440967,6),(234881934,5)]
def I84 : List W := [wZ186,wZ187,wZ188,wZ30,wZ189,wZ190,wZ191]
abbrev f84 (k : ℕ) (s : St) : Bool := !noptF 251659215 100663492 150995723 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r84 : List St := (I84.sublists.filter (okRoot 0x7ffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L86 : List (ℕ × ℕ) := [(119275975,7),(221512525,7),(255591360,7),(251659215,7),(3670926,6),(119275527,6),(3408717,6),(238551054,6),(221512512,6)]
def I86 : List W := [wZ192,wZ193,wZ194,wZ195,wZ196,wZ197,wZ198,wZ199]
abbrev f86 (k : ℕ) (s : St) : Bool := !noptF 255591375 103547076 152044299 0xffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev r86 : List St := (I86.sublists.filter (okRoot 0xffffffffffffffff 9150170671482912 9722056338184289 8)).map (fun l => ⟨0, Nat.sub 9722056338184289 (sumC l), l⟩)
abbrev L88 : List (ℕ × ℕ) := [(117469639,8),(255651840,7),(3461133,6),(255591375,9),(238608398,7)]
def I88 : List W := [wZ200,wZ201,wZ202,wZ203,wZ204,wZ205,wZ206,wZ207,wZ208]
abbrev f88 (k : ℕ) (s : St) : Bool := !noptF 255652815 103551172 152101643 0x7ffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r88 : List St := (I88.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 545392672 578959521 9)).map (fun l => ⟨0, Nat.sub 578959521 (sumC l), l⟩)
abbrev L92 : List (ℕ × ℕ) := [(7633633735,7),(16357785615,7),(251659215,7)]
def I92 : List W := [wZ61,wZ209,wZ210,wZ211,wZ212,wZ213,wZ214,wZ215]
abbrev f92 (k : ℕ) (s : St) : Bool := !noptF 16357786575 3321888964 13035897611 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r92 : List St := (I92.sublists.filter (okRoot 0x7fffffffffffffff 133152 133152 7)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)
abbrev L97 : List (ℕ × ℕ) := [(42530404839,10),(16357786575,8),(40349206885,7),(16357785615,7),(251720640,7),(251659215,7),(16357847040,7),(771754926,7),(620910912,6),(40802191782,6),(29127,6),(50466061295,9)]
def I97 : List W := [wZ216,wZ217,wZ218,wZ219,wZ220,wZ221,wZ222,wZ223,wZ224,wZ225]
abbrev f97 (k : ℕ) (s : St) : Bool := !noptF 51254590447 3321895108 47932695339 0xffffffffffffffffffffffffffffffffffff packedValue38 k s.ls s.pz s.ws
def r97 : List St := [⟨0,packedValue39,[wZ216,wZ217,wZ218,wZ219,wZ221,wZ222,wZ223,wZ225]⟩,⟨0,packedValue40,[wZ216,wZ217,wZ218,wZ220,wZ221,wZ222,wZ223,wZ225]⟩,⟨0,packedValue41,[wZ216,wZ217,wZ219,wZ220,wZ221,wZ222,wZ223,wZ225]⟩,⟨0,packedValue42,[wZ216,wZ218,wZ219,wZ220,wZ221,wZ222,wZ223,wZ225]⟩,⟨0,packedValue43,[wZ217,wZ218,wZ219,wZ220,wZ221,wZ222,wZ223,wZ225]⟩,⟨0,packedValue44,[wZ216,wZ217,wZ218,wZ219,wZ220,wZ221,wZ222,wZ223,wZ225]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq97 : (I97.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff packedValue38 packedValue45 10)).map (fun l => ⟨0, Nat.sub packedValue45 (sumC l), l⟩) = r97 := by decide +kernel
abbrev L102 : List (ℕ × ℕ) := [(53435436096,7),(27269529600,7)]
def I102 : List W := [wZ226,wZ227,wZ228,wZ229,wZ230,wZ231]
abbrev f102 (k : ℕ) (s : St) : Bool := !noptF 62174531136 1344538688 60829992448 0xfffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r102 : List St := (I102.sublists.filter (okRoot 0xfffffffffffffff 2080 2210 9)).map (fun l => ⟨0, Nat.sub 2210 (sumC l), l⟩)
abbrev L106 : List (ℕ × ℕ) := [(9701733,7),(3408717,7),(11537196,6)]
def I106 : List W := [wZ69,wZ22,wZ70,wZ24,wZ72,wZ27]
abbrev f106 (k : ℕ) (s : St) : Bool := !noptF 11799405 2361412 9437993 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r106 : List St := (I106.sublists.filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l => ⟨0, Nat.sub 141409 (sumC l), l⟩)
abbrev L117 : List (ℕ × ℕ) := [(455,4)]
def I117 : List W := [wZ140,wZ142,wZ143,wZ144,wZ145]
abbrev f117 (k : ℕ) (s : St) : Bool := !noptF 117440967 100663492 16777475 0xfffff 32 k s.ls s.pz s.ws
abbrev r117 : List St := (I117.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L119 : List (ℕ × ℕ) := []
def I119 : List W := [wZ232,wZ233,wZ234,wZ235,wZ236]
abbrev f119 (k : ℕ) (s : St) : Bool := !noptF 10750528 2361408 8389120 0xff 0 k s.ls s.pz s.ws
abbrev r119 : List St := (I119.sublists.filter (okRoot 0xff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L120 : List (ℕ × ℕ) := [(10750528,4)]
def I120 : List W := [wZ237,wZ238,wZ239,wZ240,wZ241]
abbrev f120 (k : ℕ) (s : St) : Bool := !noptF 10750569 2361408 8389161 0xfffff 32 k s.ls s.pz s.ws
abbrev r120 : List St := (I120.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L122 : List (ℕ × ℕ) := [(7633633287,7),(20719861779,6)]
def I122 : List W := [wZ159,wZ242,wZ243,wZ244,wZ245]
abbrev f122 (k : ℕ) (s : St) : Bool := !noptF 25081937943 3590324228 21491613715 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev r122 : List St := (I122.sublists.filter (okRoot 0xfffffffff 2080 2209 8)).map (fun l => ⟨0, Nat.sub 2209 (sumC l), l⟩)
abbrev L127 : List (ℕ × ℕ) := [(771754926,7),(783810606,7),(238551054,6),(637536678,6),(3670926,6),(9963942,6),(11012778,5)]
def I127 : List W := [wZ246,wZ247,wZ248,wZ249,wZ250,wZ251,wZ252,wZ253]
abbrev f127 (k : ℕ) (s : St) : Bool := !noptF 783813550 103286916 680526634 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r127 : List St := (I127.sublists.filter (okRoot 0x7fffffffffffffff 2233928386592 2442268387425 8)).map (fun l => ⟨0, Nat.sub 2442268387425 (sumC l), l⟩)
abbrev L130 : List (ℕ × ℕ) := [(838864050,5),(11012778,5),(443023386,5)]
def I130 : List W := [wZ254,wZ255,wZ256,wZ257,wZ258,wZ259,wZ260,wZ261]
abbrev f130 (k : ℕ) (s : St) : Bool := !noptF 988286650 304613504 683673146 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r130 : List St := (I130.sublists.filter (okRoot 0xfffffffffffffff 133152 141474 7)).map (fun l => ⟨0, Nat.sub 141474 (sumC l), l⟩)
abbrev L133 : List (ℕ × ℕ) := [(783813550,9),(784001920,8),(637692326,7),(238608398,7),(3670926,6),(9963942,6),(11012778,5),(715827882,7)]
def I133 : List W := [wZ262,wZ263,wZ264,wZ265,wZ266,wZ267,wZ268,wZ269,wZ270]
abbrev f133 (k : ℕ) (s : St) : Bool := !noptF 784001966 103286916 680715050 0x7ffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
def r133 : List St := [⟨0,147508009764896,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ268,wZ269]⟩,⟨0,147509066471456,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ268,wZ270]⟩,⟨0,151974758713376,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ269,wZ270]⟩,⟨0,147507992725536,[wZ262,wZ263,wZ265,wZ266,wZ268,wZ269,wZ270]⟩,⟨0,147507992725536,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ268,wZ269,wZ270]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq133 : (I133.sublists.filter (okRoot 0x7ffffffffffffffffffffff 142971416741920 152045659760736 9)).map (fun l => ⟨0, Nat.sub 152045659760736 (sumC l), l⟩) = r133 := by decide +kernel
abbrev L135 : List (ℕ × ℕ) := [(119304192,6),(221564928,6),(117469632,6)]
def I135 : List W := [wZ271,wZ272,wZ273,wZ274,wZ275,wZ276,wZ277]
abbrev f135 (k : ℕ) (s : St) : Bool := !noptF 255652800 103551168 152101632 0xffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r135 : List St := (I135.sublists.filter (okRoot 0xffffffffffffffff 133152 141474 8)).map (fun l => ⟨0, Nat.sub 141474 (sumC l), l⟩)
abbrev L138 : List (ℕ × ℕ) := [(698616384,5)]
def I138 : List W := [wZ278,wZ279,wZ280,wZ281,wZ282,wZ283,wZ284,wZ285]
abbrev f138 (k : ℕ) (s : St) : Bool := !noptF 732871360 36444352 696427008 0xffffffffffffffff 32 k s.ls s.pz s.ws
def r138 : List St := [⟨0,33,[wZ278,wZ279,wZ280,wZ282,wZ283,wZ284]⟩,⟨0,33,[wZ278,wZ279,wZ281,wZ282,wZ283,wZ284]⟩,⟨0,34,[wZ278,wZ280,wZ281,wZ282,wZ283,wZ284]⟩,⟨0,33,[wZ279,wZ280,wZ281,wZ282,wZ283,wZ284]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ281,wZ282,wZ283,wZ284]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ282,wZ283,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ281,wZ282,wZ283,wZ285]⟩,⟨0,34,[wZ278,wZ280,wZ281,wZ282,wZ283,wZ285]⟩,⟨0,33,[wZ279,wZ280,wZ281,wZ282,wZ283,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ281,wZ282,wZ283,wZ285]⟩,⟨0,34,[wZ278,wZ279,wZ280,wZ282,wZ284,wZ285]⟩,⟨0,34,[wZ278,wZ279,wZ281,wZ282,wZ284,wZ285]⟩,⟨0,35,[wZ278,wZ280,wZ281,wZ282,wZ284,wZ285]⟩,⟨0,34,[wZ279,wZ280,wZ281,wZ282,wZ284,wZ285]⟩,⟨0,34,[wZ278,wZ279,wZ280,wZ281,wZ282,wZ284,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ281,wZ283,wZ284,wZ285]⟩,⟨0,34,[wZ278,wZ280,wZ281,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ279,wZ280,wZ281,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ281,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ282,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ281,wZ282,wZ283,wZ284,wZ285]⟩,⟨0,34,[wZ278,wZ280,wZ281,wZ282,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ279,wZ280,wZ281,wZ282,wZ283,wZ284,wZ285]⟩,⟨0,33,[wZ278,wZ279,wZ280,wZ281,wZ282,wZ283,wZ284,wZ285]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq138 : (I138.sublists.filter (okRoot 0xffffffffffffffff 32 35 8)).map (fun l => ⟨0, Nat.sub 35 (sumC l), l⟩) = r138 := by decide +kernel
abbrev L142 : List (ℕ × ℕ) := [(664537536,7),(255591360,7)]
def I142 : List W := [wZ286,wZ287,wZ288,wZ289,wZ290,wZ291,wZ292]
abbrev f142 (k : ℕ) (s : St) : Bool := !noptF 800852928 103549120 697303808 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r142 : List St := (I142.sublists.filter (okRoot 0xffffffffffffff 2080 2145 8)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
abbrev L145 : List (ℕ × ℕ) := [(255591360,7),(119304192,6),(184595136,6),(117469632,6)]
def I145 : List W := [wZ293,wZ294,wZ295,wZ273,wZ274,wZ296,wZ297]
abbrev f145 (k : ℕ) (s : St) : Bool := !noptF 255652800 103551168 152101632 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r145 : List St := (I145.sublists.filter (okRoot 0xffffffffffffffff 8521760 9054369 8)).map (fun l => ⟨0, Nat.sub 9054369 (sumC l), l⟩)
abbrev L155 : List (ℕ × ℕ) := [(42530245056,7),(42530402304,7),(7633661952,6),(40349206848,6)]
def I155 : List W := [wZ298,wZ299,wZ300,wZ301,wZ302,wZ303,wZ304]
abbrev f155 (k : ℕ) (s : St) : Bool := !noptF 42530404800 3321895104 39208509696 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r155 : List St := (I155.sublists.filter (okRoot 0xffffffffffffffff 8521760 9054305 8)).map (fun l => ⟨0, Nat.sub 9054305 (sumC l), l⟩)
abbrev L157 : List (ℕ × ℕ) := [(117440967,7)]
def I157 : List W := [wZ186,wZ188,wZ305,wZ189,wZ190,wZ191]
abbrev f157 (k : ℕ) (s : St) : Bool := !noptF 251659215 100663492 150995723 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r157 : List St := (I157.sublists.filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L159 : List (ℕ × ℕ) := [(251659215,8)]
def I159 : List W := [wZ306,wZ307,wZ308,wZ309,wZ310,wZ311,wZ312]
abbrev f159 (k : ℕ) (s : St) : Bool := !noptF 251720655 100667588 151053067 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev r159 : List St := (I159.sublists.filter (okRoot 0xfffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L167 : List (ℕ × ℕ) := [(153957,6),(352407573,6),(352322901,6),(620910912,6)]
def I167 : List W := [wZ313,wZ314,wZ315,wZ316,wZ309,wZ317,wZ318,wZ319]
abbrev f167 (k : ℕ) (s : St) : Bool := !noptF 889412981 335550532 553862449 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r167 : List St := (I167.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
abbrev L172 : List (ℕ × ℕ) := [(477102108,6),(872418612,6)]
def I172 : List W := [wZ320,wZ321,wZ322,wZ323,wZ324,wZ325,wZ326,wZ327]
abbrev f172 (k : ℕ) (s : St) : Bool := !noptF 1022365500 337643524 684721976 0x7fffffffffffff 2080 k s.ls s.pz s.ws
abbrev r172 : List St := (I172.sublists.filter (okRoot 0x7fffffffffffff 2080 2145 7)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
abbrev L178 : List (ℕ × ℕ) := [(766958400,8),(903089525,8),(971480640,8),(494143325,8),(1022365500,8),(971247168,7),(11799405,7),(357912597,7),(352408917,7),(620910949,7),(494260224,7),(822287424,6),(3461133,6),(153957,6)]
def I178 : List W := [wZ328,wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336,wZ337]
abbrev f178 (k : ℕ) (s : St) : Bool := !noptF 1039654781 337909828 701744953 0xffffffffffffffffffffffffffffffffff packedValue46 k s.ls s.pz s.ws
def r178 : List St := [⟨0,packedValue47,[wZ328,wZ329,wZ330,wZ331,wZ333,wZ334,wZ335,wZ336]⟩,⟨0,packedValue48,[wZ328,wZ329,wZ330,wZ332,wZ333,wZ334,wZ335,wZ336]⟩,⟨0,packedValue49,[wZ328,wZ329,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336]⟩,⟨0,packedValue50,[wZ328,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336]⟩,⟨0,packedValue51,[wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336]⟩,⟨0,packedValue52,[wZ328,wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336]⟩,⟨0,packedValue53,[wZ328,wZ329,wZ330,wZ331,wZ333,wZ334,wZ335,wZ337]⟩,⟨0,packedValue54,[wZ328,wZ329,wZ330,wZ332,wZ333,wZ334,wZ335,wZ337]⟩,⟨0,packedValue55,[wZ328,wZ329,wZ331,wZ332,wZ333,wZ334,wZ335,wZ337]⟩,⟨0,packedValue56,[wZ328,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ337]⟩,⟨0,packedValue57,[wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ337]⟩,⟨0,packedValue58,[wZ328,wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ337]⟩,⟨0,packedValue59,[wZ328,wZ329,wZ330,wZ331,wZ333,wZ334,wZ336,wZ337]⟩,⟨0,packedValue60,[wZ328,wZ329,wZ330,wZ332,wZ333,wZ334,wZ336,wZ337]⟩,⟨0,packedValue61,[wZ328,wZ329,wZ331,wZ332,wZ333,wZ334,wZ336,wZ337]⟩,⟨0,packedValue62,[wZ328,wZ330,wZ331,wZ332,wZ333,wZ334,wZ336,wZ337]⟩,⟨0,packedValue63,[wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ336,wZ337]⟩,⟨0,packedValue64,[wZ328,wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ336,wZ337]⟩,⟨0,packedValue65,[wZ328,wZ329,wZ330,wZ331,wZ333,wZ335,wZ336,wZ337]⟩,⟨0,packedValue66,[wZ328,wZ329,wZ330,wZ332,wZ333,wZ335,wZ336,wZ337]⟩,⟨0,packedValue67,[wZ328,wZ329,wZ331,wZ332,wZ333,wZ335,wZ336,wZ337]⟩,⟨0,packedValue68,[wZ328,wZ330,wZ331,wZ332,wZ333,wZ335,wZ336,wZ337]⟩,⟨0,packedValue69,[wZ329,wZ330,wZ331,wZ332,wZ333,wZ335,wZ336,wZ337]⟩,⟨0,packedValue70,[wZ328,wZ329,wZ330,wZ331,wZ332,wZ333,wZ335,wZ336,wZ337]⟩,⟨0,packedValue71,[wZ328,wZ329,wZ330,wZ331,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue72,[wZ328,wZ329,wZ330,wZ332,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue73,[wZ328,wZ329,wZ331,wZ332,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue74,[wZ328,wZ330,wZ331,wZ332,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue75,[wZ329,wZ330,wZ331,wZ332,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue76,[wZ328,wZ329,wZ330,wZ331,wZ332,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue77,[wZ328,wZ329,wZ330,wZ331,wZ333,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue78,[wZ328,wZ329,wZ330,wZ332,wZ333,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue79,[wZ328,wZ329,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue80,[wZ328,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue81,[wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336,wZ337]⟩,⟨0,packedValue46,[wZ328,wZ329,wZ330,wZ331,wZ332,wZ333,wZ334,wZ335,wZ336,wZ337]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq178 : (I178.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff packedValue46 packedValue82 10)).map (fun l => ⟨0, Nat.sub packedValue82 (sumC l), l⟩) = r178 := by decide +kernel
abbrev LM2015 : List (ℕ × ℕ) := [(57797512565,10)]
abbrev LM2031 : List (ℕ × ℕ) := [(766774080,9)]
abbrev LM2039 : List (ℕ × ℕ) := [(903089525,10)]
abbrev LM2043 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM2045 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM2046 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM2047 : List (ℕ × ℕ) := [(872418612,7),(988286650,9),(784001920,9),(50478382063,11),(51266908207,11),(664537575,9),(42530404839,10),(12061614,7)]
def IM2047 : List W := [wZ355,wZ356,wZ357,wZ358,wZ359,wZ360,wZ361,wZ344,wZ362,wZ363,wZ364]
abbrev LM3039 : List (ℕ × ℕ) := [(62174531136,10)]
abbrev LM3055 : List (ℕ × ℕ) := [(971247168,9)]
abbrev LM3063 : List (ℕ × ℕ) := [(971247168,9)]
abbrev LM3067 : List (ℕ × ℕ) := [(971480640,10)]
abbrev LM3069 : List (ℕ × ℕ) := [(971247168,9)]
abbrev LM3070 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM3071 : List (ℕ × ℕ) := [(971247168,9)]
abbrev LM3551 : List (ℕ × ℕ) := [(31632654365,10)]
abbrev LM3567 : List (ℕ × ℕ) := [(766774080,9)]
abbrev LM3575 : List (ℕ × ℕ) := [(494143325,10)]
abbrev LM3579 : List (ℕ × ℕ) := [(494260253,10)]
abbrev LM3581 : List (ℕ × ℕ) := [(494143325,10)]
abbrev LM3582 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM3583 : List (ℕ × ℕ) := [(477102108,7),(988286650,9),(784001920,9),(50478382063,11),(51254590447,11),(255591375,9),(16361779215,10),(12061614,7)]
def IM3583 : List W := [wZ355,wZ369,wZ357,wZ370,wZ359,wZ360,wZ361,wZ344,wZ362,wZ364,wZ371]
abbrev LM3807 : List (ℕ × ℕ) := [(48330181485,10)]
abbrev LM3823 : List (ℕ × ℕ) := [(766774080,9)]
abbrev LM3831 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM3835 : List (ℕ × ℕ) := [(11983725,10)]
abbrev LM3837 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM3838 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM3839 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM3935 : List (ℕ × ℕ) := [(25081937943,9)]
abbrev LM3951 : List (ℕ × ℕ) := [(654473664,9)]
abbrev LM3959 : List (ℕ × ℕ) := [(391905303,9)]
abbrev LM3963 : List (ℕ × ℕ) := [(50478382063,11),(784001966,10),(29451202560,9),(55616683200,9),(732871360,9)]
def IM3963 : List W := [wZ372,wZ373,wZ374,wZ354,wZ375,wZ376,wZ377,wZ378,wZ379,wZ380]
abbrev LM3965 : List (ℕ × ℕ) := [(385877463,9)]
abbrev LM3966 : List (ℕ × ℕ) := [(12061614,9)]
abbrev LM3967 : List (ℕ × ℕ) := [(1005326016,9),(664537575,9),(255591375,9),(50478382063,11),(783813550,9),(255652800,9),(664697280,9),(117469639,8),(119304199,8)]
def IM3967 : List W := [wZ382,wZ383,wZ384,wZ385,wZ386,wZ387,wZ388,wZ365,wZ389,wZ390,wZ391]
abbrev LM3999 : List (ℕ × ℕ) := [(57797512565,10)]
abbrev LM4015 : List (ℕ × ℕ) := [(766774080,9)]
abbrev LM4023 : List (ℕ × ℕ) := [(494143325,10)]
abbrev LM4027 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM4029 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM4030 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM4031 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM4063 : List (ℕ × ℕ) := [(22900899861,7),(29451202560,9),(50478382063,11),(16357785615,8),(42530402343,9),(55616683200,9),(42530404800,9),(16110120975,8)]
def IM4063 : List W := [wZ392,wZ393,wZ394,wZ395,wZ396,wZ343,wZ344,wZ397,wZ398,wZ399,wZ400]
abbrev KM4063 : List St := kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 ⟨0, Nat.sub 165240890599718 (sumC IM4063), IM4063⟩
abbrev LM4079 : List (ℕ × ℕ) := [(766774080,9)]
abbrev LM4087 : List (ℕ × ℕ) := [(494143325,10)]
abbrev LM4091 : List (ℕ × ℕ) := [(352407573,7),(117469191,7),(255652800,9),(460175040,9),(784001966,10),(50478382063,11),(29451202560,9),(55616683200,9)]
def IM4091 : List W := [wZ401,wZ402,wZ403,wZ404,wZ405,wZ388,wZ344,wZ406,wZ407,wZ408,wZ409]
abbrev LM4093 : List (ℕ × ℕ) := [(889412981,10)]
abbrev LM4094 : List (ℕ × ℕ) := [(11799405,9)]
abbrev LM4095 : List (ℕ × ℕ) := [(119304199,8),(255591375,9),(783813550,9),(732871360,9),(66537656189,11),(50478382063,11),(117469639,8),(664537575,9),(453097152,7),(12061614,7),(494260224,7),(971247168,7),(889412928,7),(3994575,8)]
def IM4095 : List W := [wZ410,wZ411,wZ412,wZ413,wZ414,wZ415,wZ416,wZ417,wZ418,wZ419,wZ420,wZ421]
abbrev KM4095 : List St := kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 ⟨0, Nat.sub packedValue83 (sumC IM4095), IM4095⟩
abbrev K2_M4095_3 : List St := ((KM4095.drop 25).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : checkNodeA 455 196 259 0x1ff 0 0 3 L0 I0 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1 : checkNodeA 29127 4292 24835 0xfffff 32 34 6 L1 I1 (inpA 4094) = true := wireListValid (by decide +kernel) (Eq.trans (show I1 = cachedBank 29127 (inpA 4094) L1 pairMap29127 from by decide +kernel) (cachedBank_eq pairMapEq29127))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4 : checkNodeA 29127 4292 24835 0xfffff 32 33 5 L4 I4 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I4 = cachedBank 29127 INP_ALL L4 pairMap29127 from by decide +kernel) (cachedBank_eq pairMapEq29127))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7 : checkNodeA 494260253 337907716 156352537 0xfffffffffffffff 8521760 9320610 9 L7 I7 (inpA 3579) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11 : checkNodeA 11537196 2099204 9437992 0x3ffff 0 0 5 L11 I11 (inpA 4094) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : checkNodeA 11799405 2361412 9437993 0x7ffffffff 8521760 9578593 8 L13 I13 (inpA 4094) = true := wireListValid (by decide +kernel) (Eq.trans (show I13 = cachedBank 11799405 (inpA 4094) L13 pairMap11799405 from by decide +kernel) (cachedBank_eq pairMapEq11799405))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20 : checkNodeA 889195893 335546436 553649457 0x7ffffffff 8521760 9320480 7 L20 I20 (inpA 4093) = true := wireListValid (by decide +kernel) (Eq.trans (show I20 = cachedBank 889195893 (inpA 4093) L20 pairMap889195893 from by decide +kernel) (cachedBank_eq pairMapEq889195893))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24 : checkNodeA 889195893 335546436 553649457 0x7ffffffff 545392672 579479584 6 L24 I24 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I24 = cachedBank 889195893 INP_ALL L24 pairMap889195893 from by decide +kernel) (cachedBank_eq pairMapEq889195893))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29 : checkNodeA 889412981 335550532 553862449 0xfffffffffffffff 9150170671482912 10579745218111649 9 L29 I29 (inpA 4093) = true := wireListValid (by decide +kernel) (Eq.trans (show I29 = cachedBank 889412981 (inpA 4093) L29 pairMap889412981 from by decide +kernel) (cachedBank_eq pairMapEq889412981))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32 : checkNodeA 988286650 304613504 683673146 0xfffffffffffffff 32 34 8 L32 I32 (inpA 3583) = true := wireListValid (by decide +kernel) (Eq.trans (show I32 = cachedBank 988286650 (inpA 3583) L32 pairMap988286650 from by decide +kernel) (cachedBank_eq pairMapEq988286650))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c37 : checkNodeA 11983725 2365508 9618217 0xfffffffffffffff 8521760 8788065 7 L37 I37 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c39 : checkNodeA 3994575 2887876 1106699 0x7fffffffffffffff 8521760 8788065 7 L39 I39 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c41 : checkNodeA 11799405 2361412 9437993 0x7ffffffff 2080 2080 6 L41 I41 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I41 = cachedBank 11799405 INP_ALL L41 pairMap11799405 from by decide +kernel) (cachedBank_eq pairMapEq11799405))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c48 : checkNodeA 698616384 2361408 696254976 0xfffff 0 0 4 L48 I48 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c54 : checkNodeA 715827882 36178048 679649834 0x3ffffffffffff 32 33 6 L54 I54 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c56 : checkNodeA 49404373934 2150107268 47254266666 0xfffffffffffffffffffff 34905131040 38143666338 8 L56 I56 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c58 : checkNodeA 12323823 2885828 9437995 0xffffffffffffff 8521760 9320544 7 L58 I58 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : checkNodeA 50478189551 3224111300 47254078251 0x7ffffffffffffffffffffffff 133152 141472 8 L59 I59 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c60 : checkNodeA 50466061295 3221231812 47244829483 0x7ffffffffffffffffffffff 133152 141474 8 L60 I60 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c63 : checkNodeA 46182349504 3224115392 42958234112 0x7fffffffffffffff 0 0 6 L63 I63 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c64 : checkNodeA 50478382063 3224115396 47254266667 0x3fffffffffffffffffffffffffffffffffffff packedValue0 packedValue37 10 L64 I64 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c65 : checkNodeA 117440967 100663492 16777475 0xfffff 32 33 5 L65 I65 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I65 = cachedBank 117440967 INP_ALL L65 pairMap117440967 from by decide +kernel) (cachedBank_eq pairMapEq117440967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69 : checkNodeA 889195840 335546432 553649408 0xffff 2080 2080 4 L69 I69 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c71 : checkNodeA 117469639 100667588 16802051 0xfffffffff 545392672 579213409 7 L71 I71 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c72 : checkNodeA 385877463 369098948 16778515 0xfffffffff 32 32 6 L72 I72 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c76 : checkNodeA 119275968 101449920 17826048 0x3ffff 32 32 4 L76 I76 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c79 : checkNodeA 119275975 101449924 17826051 0x7ffffffff 545392672 579475488 6 L79 I79 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c82 : checkNodeA 255591360 103547072 152044288 0x7ffffffff 32 32 6 L82 I82 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c84 : checkNodeA 251659215 100663492 150995723 0x7ffffffff 2080 2144 6 L84 I84 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I84 = cachedBank 251659215 INP_ALL L84 pairMap251659215 from by decide +kernel) (cachedBank_eq pairMapEq251659215))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c86 : checkNodeA 255591375 103547076 152044299 0xffffffffffffffff 9150170671482912 9722056338184289 8 L86 I86 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c88 : checkNodeA 255652815 103551172 152101643 0x7ffffffffffffffffffffffff 545392672 578959521 9 L88 I88 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c92 : checkNodeA 16357786575 3321888964 13035897611 0x7fffffffffffffff 133152 133152 7 L92 I92 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c97 : checkNodeA 51254590447 3321895108 47932695339 0xffffffffffffffffffffffffffffffffffff packedValue38 packedValue45 10 L97 I97 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c102 : checkNodeA 62174531136 1344538688 60829992448 0xfffffffffffffff 2080 2210 9 L102 I102 (inpA 3039) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c106 : checkNodeA 11799405 2361412 9437993 0x7ffffffff 133152 141409 8 L106 I106 (inpA 3839) = true := wireListValid (by decide +kernel) (Eq.trans (show I106 = cachedBank 11799405 (inpA 3839) L106 pairMap11799405 from by decide +kernel) (cachedBank_eq pairMapEq11799405))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c117 : checkNodeA 117440967 100663492 16777475 0xfffff 32 34 6 L117 I117 (inpA 4093) = true := wireListValid (by decide +kernel) (Eq.trans (show I117 = cachedBank 117440967 (inpA 4093) L117 pairMap117440967 from by decide +kernel) (cachedBank_eq pairMapEq117440967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c119 : checkNodeA 10750528 2361408 8389120 0xff 0 0 3 L119 I119 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c120 : checkNodeA 10750569 2361408 8389161 0xfffff 32 33 5 L120 I120 (inpA 4093) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c122 : checkNodeA 25081937943 3590324228 21491613715 0xfffffffff 2080 2209 8 L122 I122 (inpA 3935) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c127 : checkNodeA 783813550 103286916 680526634 0x7fffffffffffffff 2233928386592 2442268387425 8 L127 I127 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : checkNodeA 988286650 304613504 683673146 0xfffffffffffffff 133152 141474 7 L130 I130 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I130 = cachedBank 988286650 INP_ALL L130 pairMap988286650 from by decide +kernel) (cachedBank_eq pairMapEq988286650))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c133 : checkNodeA 784001966 103286916 680715050 0x7ffffffffffffffffffffff 142971416741920 152045659760736 9 L133 I133 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c135 : checkNodeA 255652800 103551168 152101632 0xffffffffffffffff 133152 141474 8 L135 I135 (inpA 4091) = true := wireListValid (by decide +kernel) (Eq.trans (show I135 = cachedBank 255652800 (inpA 4091) L135 pairMap255652800 from by decide +kernel) (cachedBank_eq pairMapEq255652800))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c138 : checkNodeA 732871360 36444352 696427008 0xffffffffffffffff 32 35 8 L138 I138 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c142 : checkNodeA 800852928 103549120 697303808 0xffffffffffffff 2080 2145 8 L142 I142 (inpA 3967) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c145 : checkNodeA 255652800 103551168 152101632 0xffffffffffffffff 8521760 9054369 8 L145 I145 (inpA 3967) = true := wireListValid (by decide +kernel) (Eq.trans (show I145 = cachedBank 255652800 (inpA 3967) L145 pairMap255652800 from by decide +kernel) (cachedBank_eq pairMapEq255652800))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c155 : checkNodeA 42530404800 3321895104 39208509696 0xffffffffffffffff 8521760 9054305 8 L155 I155 (inpA 4063) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c157 : checkNodeA 251659215 100663492 150995723 0x7ffffffff 32 32 7 L157 I157 (inpA 4093) = true := wireListValid (by decide +kernel) (Eq.trans (show I157 = cachedBank 251659215 (inpA 4093) L157 pairMap251659215 from by decide +kernel) (cachedBank_eq pairMapEq251659215))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c159 : checkNodeA 251720655 100667588 151053067 0xfffffffffffffff 32 32 8 L159 I159 (inpA 4093) = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c167 : checkNodeA 889412981 335550532 553862449 0xfffffffffffffff 8521760 8788065 7 L167 I167 INP_ALL = true := wireListValid (by decide +kernel) (Eq.trans (show I167 = cachedBank 889412981 INP_ALL L167 pairMap889412981 from by decide +kernel) (cachedBank_eq pairMapEq889412981))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : checkNodeA 1022365500 337643524 684721976 0x7fffffffffffff 2080 2145 7 L172 I172 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c178 : checkNodeA 1039654781 337909828 701744953 0xffffffffffffffffffffffffffffffffff packedValue46 packedValue82 10 L178 I178 INP_ALL = true := wireListValid (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2047 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 169570183301414 13 LM2047 IM2047 (inpA 2047) = true := wireListValid (by decide +kernel) (Eq.trans (show IM2047 = cachedBank 68719476735 (inpA 2047) LM2047 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3583 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 169570183301414 13 LM3583 IM3583 (inpA 3583) = true := wireListValid (by decide +kernel) (Eq.trans (show IM3583 = cachedBank 68719476735 (inpA 3583) LM3583 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3963 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566690 13 LM3963 IM3963 (inpA 3963) = true := wireListValid (by decide +kernel) (Eq.trans (show IM3963 = cachedBank 68719476735 (inpA 3963) LM3963 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3967 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10579815028115748 13 LM3967 IM3967 (inpA 3967) = true := wireListValid (by decide +kernel) (Eq.trans (show IM3967 = cachedBank 68719476735 (inpA 3967) LM3967 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4063 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 165240890599718 13 LM4063 IM4063 (inpA 4063) = true := wireListValid (by decide +kernel) (Eq.trans (show IM4063 = cachedBank 68719476735 (inpA 4063) LM4063 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4091 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160840679573926 13 LM4091 IM4091 (inpA 4091) = true := wireListValid (by decide +kernel) (Eq.trans (show IM4091 = cachedBank 68719476735 (inpA 4091) LM4091 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4095 : checkNodeA 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 packedValue83 13 LM4095 IM4095 (inpA 4095) = true := wireListValid (by decide +kernel) (Eq.trans (show IM4095 = cachedBank 68719476735 (inpA 4095) LM4095 pairMap68719476735 from by decide +kernel) (cachedBank_eq pairMapEq68719476735))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch0 : (((transportFits [(7,6),(7,8),(6,1),(1,28),(8,26),(7,24),(6,16),(1,13),(2,12),(1,4),(0,14)] 352407573 29127 (inpA 4091) (inpA 4094) && transportFits [(12,6),(6,14),(6,8),(14,28),(0,27),(12,26),(8,22),(2,21),(6,20),(0,13),(0,1),(2,7),(1,4),(0,3)] 477102108 29127 (inpA 3583) (inpA 4094)) && (transportFits [(7,6),(6,13),(13,21),(8,20),(7,18),(6,15),(1,3)] 3461133 29127 INP_ALL INP_ALL && transportFits [(1,0),(1,7),(2,8),(1,6),(0,13),(13,27),(8,26),(7,24),(6,21),(2,20),(1,18),(0,15)] 221564928 29127 INP_ALL INP_ALL)) && ((((inpA 3579)).all (fun a => ((inpA 4091)).contains a) && ((inpA 3579)).all (fun a => ((inpA 3583)).contains a)) && (transportFits [(3,5),(6,18),(8,20),(10,22),(11,21),(12,30),(14,32),(15,35),(16,34),(27,29)] 57797512565 494260253 (inpA 2015) (inpA 3579) && transportFits [(13,14),(14,23),(13,20),(12,18),(7,11),(1,5)] 9701733 29127 (inpA 4094) (inpA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch1 : (((transportFits [(7,8),(8,21),(7,20),(6,18),(7,13),(8,14),(7,9),(6,12),(1,3)] 3408717 29127 (inpA 4094) (inpA 4094) && transportFits [(7,11),(1,5)] 2405 455 INP_ALL INP_ALL) && (transportFits [(5,29),(3,27),(2,26),(0,24)] 766774080 11799405 (inpA 4079) (inpA 4094) && transportFits [(3,5),(6,12),(6,18),(8,14),(8,20),(10,16),(10,22),(11,21),(15,23),(27,29)] 903089525 494260253 (inpA 2039) (inpA 3579))) && ((transportFits [(27,29),(17,10),(17,8),(17,15),(15,6),(11,21),(10,22),(8,20),(6,18),(3,5)] 889412981 494260253 (inpA 2043) (inpA 3579) && transportFits [(7,6),(6,8),(8,28),(7,26),(6,24),(7,1),(8,0),(7,10),(6,2),(1,13),(2,12),(1,4),(0,14)] 352322901 29127 (inpA 4093) (inpA 4094)) && (transportFits [(8,7),(7,6),(6,29),(8,28),(7,26),(7,2),(6,1),(8,0),(7,11),(6,10),(1,14),(0,13),(2,12),(1,5),(0,4)] 872418612 29127 (inpA 4093) (inpA 4094) && transportFits [(1,2),(2,0),(1,7),(0,8),(8,29),(7,28),(2,24),(1,11),(0,10)] 822086720 455 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch2 : (((transportFits [(7,6),(6,8),(8,28),(7,26),(6,24),(7,1),(8,0),(7,10),(6,2),(1,13),(2,12),(1,4),(0,14)] 352322901 29127 INP_ALL INP_ALL && transportFits [(8,7),(7,6),(6,29),(8,28),(7,26),(7,2),(6,1),(8,0),(7,11),(6,10),(1,14),(0,13),(2,12),(1,5),(0,4)] 872418612 29127 INP_ALL INP_ALL) && (transportFits [(1,0),(0,7),(7,29),(2,26),(1,24),(0,11)] 620759360 455 INP_ALL INP_ALL && transportFits [(4,5),(0,2),(11,28),(10,29),(8,24),(6,26),(5,17),(4,16),(2,14),(0,12)] 889412928 889195893 INP_ALL INP_ALL)) && ((transportFits [(1,2),(1,13),(2,14),(14,29),(13,28),(1,7),(0,8),(8,24),(7,17),(2,16),(1,11),(0,10)] 822287424 29127 INP_ALL INP_ALL && transportFits [(13,17),(7,11),(1,5)] 153957 29127 INP_ALL INP_ALL) && (transportFits [(2,0),(1,13),(13,29),(0,7),(7,26),(2,24),(1,17),(0,11)] 620910912 29127 INP_ALL INP_ALL && transportFits [(0,12),(12,6),(6,29),(0,28),(12,26),(6,14),(2,11),(6,10),(0,13),(2,7),(1,5),(0,4)] 872418612 29127 (inpA 2047) (inpA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch3 : (((transportFits [(23,20),(11,8),(11,2),(20,29),(11,21),(2,9),(9,3),(8,28),(5,27),(3,22),(2,10)] 954207744 11537196 (inpA 3583) (inpA 4094) && transportFits [(27,29),(11,21),(10,22),(9,23),(7,19),(3,5)] 988286650 988286650 (inpA 2047) (inpA 3583)) && (transportFits [(27,29),(26,28),(20,10),(10,3),(3,1),(11,21),(10,17),(9,23),(1,22),(7,19),(5,15),(4,14),(3,13),(1,8)] 784001920 988286650 (inpA 2047) (inpA 3583) && transportFits [(13,14),(14,23),(13,20),(12,18),(7,11),(1,5)] 9701733 29127 INP_ALL INP_ALL)) && ((transportFits [(7,8),(8,21),(7,20),(6,18),(7,13),(8,14),(7,9),(6,12),(1,3)] 3408717 29127 INP_ALL INP_ALL && transportFits [(8,20),(7,19),(6,18)] 1863687 29127 INP_ALL INP_ALL) && (transportFits [(9,23),(15,17),(9,21),(9,11),(8,20),(7,19),(6,18),(3,5)] 10385895 3994575 INP_ALL INP_ALL && transportFits [(18,19),(6,7),(0,1)] 12061614 11799405 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch4 : (((transportFits [(13,14),(14,35),(13,32),(12,30),(7,11),(1,5)] 39728449893 29127 INP_ALL INP_ALL && transportFits [(13,14),(7,8),(14,33),(13,32),(12,30),(8,21),(7,20),(6,18),(1,3)] 13962051597 29127 INP_ALL INP_ALL) && (transportFits [(13,14),(14,35),(13,32),(12,31),(7,6),(6,11),(1,0),(0,5)] 40802191782 29127 INP_ALL INP_ALL && transportFits [(8,32),(7,31),(6,30)] 7516221447 29127 INP_ALL INP_ALL)) && ((transportFits [(13,14),(7,8),(14,33),(13,32),(12,31),(8,21),(7,20),(6,19),(1,0),(0,3)] 15036055566 29127 INP_ALL INP_ALL && transportFits [(6,7),(13,24),(15,27),(17,29),(18,19)] 11184768 698616384 INP_ALL INP_ALL) && (transportFits [(0,13),(3,15),(5,17),(6,7),(18,19)] 10750569 11184768 INP_ALL INP_ALL && transportFits [(18,19),(6,7),(0,1)] 11012778 10750569 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch5 : (((transportFits [(7,8),(7,6),(8,21),(6,20),(7,19),(6,13),(8,14),(7,12),(6,9),(1,0),(0,3)] 3670926 29127 INP_ALL INP_ALL && transportFits [(13,14),(14,23),(13,20),(12,19),(7,6),(6,11),(1,0),(0,5)] 9963942 29127 INP_ALL INP_ALL) && (transportFits [(25,31),(27,33),(29,35)] 45108341418 715827882 INP_ALL INP_ALL && transportFits [(8,20),(7,19),(6,18)] 1835015 455 INP_ALL INP_ALL)) && ((transportFits [(3,4),(3,5),(6,18),(6,30),(7,19),(7,31),(8,20),(8,32),(9,22),(9,35),(10,33),(11,21),(15,16),(15,17)] 8255455 50466061295 INP_ALL INP_ALL && transportFits [(4,5),(6,30),(7,31),(8,32),(9,33),(10,35),(16,17),(22,23)] 50478379055 8255455 INP_ALL INP_ALL) && (transportFits [(0,2),(8,24),(7,25),(6,26),(2,14),(1,13),(0,12)] 117469632 117440967 INP_ALL INP_ALL && transportFits [(6,8),(8,26),(7,25),(6,24),(2,12),(1,13),(0,14)] 117469191 29127 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch6 : (((transportFits [(8,1),(8,0),(7,28),(6,2),(2,26),(1,24),(0,10)] 352322880 455 INP_ALL INP_ALL && transportFits [(12,28),(14,29),(12,11),(11,2),(10,0),(0,24),(2,26),(0,8)] 83906885 889195840 INP_ALL INP_ALL) && (transportFits [(27,10),(10,28),(8,24),(7,25),(6,26),(0,2),(10,21),(8,20),(7,19),(6,18),(4,15),(2,14),(1,13),(0,12)] 255651840 385877463 INP_ALL INP_ALL && transportFits [(8,20),(7,19),(6,18)] 119275527 117440967 INP_ALL INP_ALL)) && ((transportFits [(2,8),(8,7),(8,0),(7,26),(2,24),(1,20),(0,18)] 85197120 455 INP_ALL INP_ALL && transportFits [(1,7),(7,20),(1,18),(0,8)] 1311045 455 INP_ALL INP_ALL) && (transportFits [(1,7),(1,0),(7,6),(6,20),(1,8),(0,19)] 1573254 455 INP_ALL INP_ALL && transportFits [(27,5),(5,29),(21,2),(11,8),(8,26),(11,20),(8,18),(5,4),(8,10),(2,28),(5,9),(4,3),(3,0),(2,6),(0,24)] 221512525 889195893 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch7 : (((transportFits [(1,2),(1,0),(2,8),(1,6),(8,27),(0,26),(6,24),(0,13),(8,14),(7,21),(6,12),(2,20),(1,18),(0,9)] 221512512 29127 INP_ALL INP_ALL && transportFits [(0,18),(18,6),(6,27),(0,26),(18,25),(6,8),(0,5),(8,23),(6,11),(6,7),(5,2),(2,21),(0,9),(0,1)] 234881934 10750569 INP_ALL INP_ALL) && (transportFits [(24,27),(6,8),(6,7),(8,21),(7,20),(6,19),(0,3)] 238551054 117440967 INP_ALL INP_ALL && transportFits [(1,7),(1,21),(21,2),(2,8),(8,26),(7,3),(2,9),(3,27),(9,20),(8,19),(7,15),(2,14),(3,0),(2,6),(1,24),(0,13)] 238608398 251659215 INP_ALL INP_ALL)) && ((transportFits [(9,8),(8,7),(7,6),(6,27),(27,35),(9,32),(8,31),(7,30),(6,29),(15,17),(9,21),(9,11),(8,20),(7,19),(6,18),(3,5)] 42530404839 255652815 INP_ALL INP_ALL && transportFits [(20,32),(19,31),(18,30)] 7633633735 119275975 INP_ALL INP_ALL) && (transportFits [(9,33),(8,32),(7,31),(6,30)] 16357785615 251659215 INP_ALL INP_ALL && transportFits [(4,28),(28,35),(5,29),(11,2),(10,32),(2,26),(5,0),(4,30),(2,6),(0,24)] 40349206885 889195893 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch8 : (((transportFits [(0,2),(9,27),(8,24),(7,25),(6,26),(3,15),(2,14),(1,13),(0,12)] 251720640 251659215 INP_ALL INP_ALL && transportFits [(27,9),(26,6),(25,7),(24,8),(0,2),(9,33),(8,32),(7,31),(6,30),(3,15),(2,14),(1,13),(0,12)] 16357847040 251659215 INP_ALL INP_ALL) && (transportFits [(24,29),(6,11),(0,5)] 771754926 251659215 INP_ALL INP_ALL && transportFits [(33,35),(27,29),(9,11),(15,17),(11,23),(9,21),(8,20),(7,19),(6,18),(3,5)] 51266908207 51254590447 INP_ALL INP_ALL)) && ((transportFits [(27,29),(9,23),(9,21),(9,11),(8,20),(7,19),(6,18),(3,5)] 664537575 255591375 INP_ALL INP_ALL && transportFits [(13,1),(1,7),(7,14),(7,2),(2,8),(14,35),(13,34),(1,30),(1,12),(8,29),(7,28),(2,24),(1,11),(0,10)] 53435436096 29127 (inpA 3071) (inpA 4094)) && (transportFits [(1,7),(7,14),(2,8),(2,0),(1,12),(0,6),(14,34),(13,33),(12,30),(8,28),(7,27),(6,24),(2,22),(1,21),(0,18)] 27269529600 29127 (inpA 3071) (inpA 4094) && ((inpA 3039)).all (fun a => ((inpA 3071)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch9 : (((((inpA 3039)).all (fun a => ((inpA 3071)).contains a) && transportFits [(13,1),(1,23),(13,20),(7,18),(7,12),(7,11),(1,14),(1,5),(0,8)] 9701733 29127 (inpA 3839) (inpA 4094)) && (transportFits [(12,0),(12,6),(0,21),(6,20),(12,18),(6,13),(0,1),(6,9),(6,7),(1,14),(1,3),(0,8)] 3408717 29127 (inpA 3839) (inpA 4094) && transportFits [(11,21),(5,20),(3,8)] 11537196 11537196 (inpA 3839) (inpA 4094))) && ((transportFits [(5,2),(5,3),(3,0),(2,20),(20,29),(0,8),(8,28),(5,27),(3,24),(2,22),(0,10)] 971247168 11799405 (inpA 3071) (inpA 3839) && transportFits [(12,30),(15,33),(16,34),(17,35)] 971480640 62174531136 (inpA 3067) (inpA 3039)) && (transportFits [(22,29),(22,18),(18,20),(22,17),(21,11),(20,10),(18,8),(17,4),(4,6),(11,28),(10,27),(8,24),(6,26),(3,16),(4,15),(3,5),(2,12),(0,14)] 889412981 494260253 (inpA 3070) (inpA 3579) && transportFits [(12,30),(14,32),(15,33),(16,34)] 31632654365 494260253 (inpA 3551) (inpA 3579)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch10 : (((transportFits [(27,29),(10,11),(11,22),(10,21),(8,20),(6,18),(11,9),(10,16),(9,17),(8,14),(6,12),(3,5)] 494143325 889412981 (inpA 4087) (inpA 4093) && transportFits [(6,12),(8,14),(9,15),(10,16)] 494143325 494260253 (inpA 3581) (inpA 3579)) && (transportFits [(26,28),(20,22),(5,3),(3,1),(1,17),(1,10),(5,15),(4,14),(3,13),(1,8)] 784001920 988286650 (inpA 3583) (inpA 3583) && transportFits [(9,33),(8,32),(7,31),(6,30)] 16361779215 255652815 INP_ALL INP_ALL)) && ((transportFits [(0,24),(2,28),(3,27),(5,29),(8,10),(20,22),(32,34)] 48330181485 62174531136 (inpA 3807) (inpA 3039) && transportFits [(0,24),(2,28),(3,27),(5,29),(8,10),(12,30),(14,34),(15,33),(17,35),(20,22)] 11983725 62174531136 (inpA 3835) (inpA 3039)) && (transportFits [(8,32),(7,31),(6,30)] 7633633287 117440967 (inpA 4063) (inpA 4093) && transportFits [(9,6),(9,11),(11,21),(9,18),(6,23),(23,34),(21,31),(18,30),(11,28),(9,25),(6,24),(4,3),(3,1),(1,0),(0,5)] 20719861779 10750569 (inpA 4063) (inpA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch11 : (((((inpA 3935)).all (fun a => ((inpA 4063)).contains a) && ((inpA 3935)).all (fun a => ((inpA 4063)).contains a)) && (transportFits [(0,14),(1,13),(2,12),(4,17),(6,30),(6,26),(7,31),(7,25),(8,32),(8,24),(11,28),(29,34)] 654473664 25081937943 (inpA 3951) (inpA 3935) && transportFits [(18,30),(19,31),(20,32),(22,34)] 391905303 25081937943 (inpA 3959) (inpA 3935))) && ((transportFits [(27,24),(24,29),(6,8),(6,7),(9,23),(8,21),(7,20),(6,19),(3,0),(0,5)] 783810606 251659215 INP_ALL INP_ALL && transportFits [(24,29),(6,11),(0,5)] 637536678 117440967 INP_ALL INP_ALL) && (transportFits [(23,29),(21,28),(18,25),(9,10),(6,7),(3,4),(0,1)] 838864050 10750569 INP_ALL INP_ALL && transportFits [(21,23),(21,18),(23,28),(21,11),(18,27),(11,25),(9,22),(6,19),(4,3),(3,5),(0,1)] 443023386 10750569 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch12 : (((transportFits [(26,28),(20,22),(5,3),(3,1),(1,17),(1,10),(5,15),(4,14),(3,13),(1,8)] 784001920 988286650 INP_ALL INP_ALL && transportFits [(1,29),(1,17),(17,3),(3,27),(3,2),(9,14),(7,26),(2,13),(3,11),(2,6),(1,24),(0,5)] 637692326 251659215 INP_ALL INP_ALL) && (transportFits [(8,24),(7,25),(6,26),(0,2),(8,20),(7,19),(6,18),(2,14),(1,13),(0,12)] 119304192 117440967 INP_ALL INP_ALL && transportFits [(9,7),(9,6),(8,26),(26,34),(7,20),(20,33),(6,14),(14,31),(9,30),(8,28),(7,22),(6,16)] 29451202560 255652800 (inpA 4091) (inpA 4091))) && ((transportFits [(9,7),(8,6),(7,27),(6,26),(27,35),(26,34),(9,31),(8,30),(7,29),(6,28),(15,17),(14,16),(9,21),(8,20),(9,11),(8,10),(7,19),(6,18)] 55616683200 255652800 (inpA 4091) (inpA 4091) && transportFits [(6,30),(7,31),(8,32),(10,34)] 385877463 25081937943 (inpA 3965) (inpA 3935)) && (transportFits [(0,1),(6,7),(18,19)] 12061614 11799405 (inpA 3966) (inpA 4094) && transportFits [(27,29),(9,23),(9,21),(9,11),(8,20),(7,19),(6,18)] 664537536 255591360 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch13 : (((transportFits [(26,28),(20,22),(8,10)] 1005326016 800852928 (inpA 3967) (inpA 3967) && transportFits [(5,23),(23,27),(11,25),(5,24),(11,3),(5,9),(3,21),(11,15),(9,0),(0,6),(6,18),(5,13),(3,12),(0,7)] 184595136 10750569 (inpA 3967) (inpA 4093)) && (transportFits [(27,29),(9,23),(15,17),(9,21),(9,11),(8,20),(7,19),(6,18)] 664697280 255652800 (inpA 3967) (inpA 3967) && transportFits [(8,20),(7,19),(6,18)] 119304199 117469639 INP_ALL INP_ALL)) && ((transportFits [(0,10),(2,28),(5,34),(5,16),(8,24),(11,30),(11,12),(14,29),(14,32),(17,35)] 57797512565 889412981 (inpA 3999) (inpA 4093) && transportFits [(0,10),(2,28),(5,16),(8,24),(11,12),(14,29)] 889412981 889412981 (inpA 4031) (inpA 4093)) && (transportFits [(1,0),(7,6),(6,8),(0,34),(1,32),(2,30),(8,28),(7,26),(6,24),(1,13),(2,12),(1,4),(0,14)] 22900899861 29127 (inpA 4063) (inpA 4094) && transportFits [(9,8),(8,7),(7,6),(6,27),(27,35),(9,32),(8,31),(7,30),(6,29),(9,21),(9,11),(8,20),(7,19),(6,18)] 42530245056 255591360 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch14 : (((transportFits [(24,25),(25,26),(26,9),(27,35),(26,6),(25,7),(24,8),(0,2),(9,32),(8,31),(7,30),(6,29),(3,17),(2,14),(1,13),(0,12)] 42530402304 251659215 INP_ALL INP_ALL && transportFits [(26,6),(25,7),(24,8),(0,2),(8,32),(7,31),(6,30),(2,14),(1,13),(0,12)] 7633661952 117440967 INP_ALL INP_ALL) && (transportFits [(13,14),(1,0),(14,35),(13,32),(12,30),(0,7),(7,29),(2,26),(1,24),(0,11)] 40349206848 29127 INP_ALL INP_ALL && transportFits [(34,32),(32,35),(32,33),(28,26),(26,29),(26,27),(11,7),(8,6),(6,22),(7,14),(6,17),(14,21),(11,19),(8,18),(7,16),(6,15)] 29451202560 42530404800 (inpA 4063) (inpA 4063))) && ((transportFits [(9,33),(8,32),(7,31),(6,30)] 16357785615 251659215 (inpA 4063) (inpA 4093) && transportFits [(9,7),(8,6),(7,27),(27,35),(6,15),(15,32),(9,31),(8,30),(7,29),(6,17),(3,5)] 42530402343 251720655 (inpA 4063) (inpA 4093)) && (transportFits [(32,34),(26,28),(14,16),(8,10)] 55616683200 42530404800 (inpA 4063) (inpA 4063) && transportFits [(9,33),(8,32),(7,31),(6,30)] 16110120975 3994575 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch15 : (((transportFits [(6,8),(8,26),(7,25),(6,24),(2,12),(1,13),(0,14)] 117469191 29127 (inpA 4091) (inpA 4094) && transportFits [(26,28),(20,22),(14,16),(8,10)] 460175040 255652800 (inpA 4091) (inpA 4091)) && (transportFits [(5,29),(3,27),(2,26),(0,24)] 766958400 11983725 INP_ALL INP_ALL && transportFits [(7,6),(7,8),(6,1),(1,28),(8,26),(7,24),(6,16),(1,13),(2,12),(1,4),(0,14)] 352407573 29127 INP_ALL INP_ALL)) && ((transportFits [(17,23),(16,22),(14,20),(12,18)] 903089525 889412981 INP_ALL INP_ALL && transportFits [(5,3),(5,0),(3,20),(20,29),(2,14),(14,28),(0,8),(8,27),(5,24),(3,22),(2,16),(0,10)] 971480640 11983725 INP_ALL INP_ALL) && (transportFits [(27,29),(10,11),(11,22),(10,21),(8,20),(6,18),(11,9),(10,16),(9,17),(8,14),(6,12),(3,5)] 494143325 889412981 INP_ALL INP_ALL && transportFits [(7,6),(8,1),(7,2),(6,0),(0,28),(1,27),(2,26),(8,22),(7,21),(6,20),(1,13),(0,14),(2,12),(1,4),(0,3)] 477102108 29127 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch16 : (((transportFits [(5,2),(5,3),(3,0),(2,20),(20,29),(0,8),(8,28),(5,27),(3,24),(2,22),(0,10)] 971247168 11799405 INP_ALL INP_ALL && transportFits [(22,8),(22,5),(8,29),(8,11),(8,0),(5,24),(5,6),(11,20),(0,18),(8,16),(6,14),(5,12),(2,28),(0,10)] 357912597 889195893 INP_ALL INP_ALL) && (transportFits [(16,5),(5,29),(5,11),(11,14),(8,24),(5,12),(2,28),(0,10)] 352408917 889195893 INP_ALL INP_ALL && transportFits [(5,29),(17,4),(4,28),(11,2),(10,14),(2,26),(5,0),(4,12),(2,6),(0,24)] 620910949 889195893 INP_ALL INP_ALL)) && ((transportFits [(27,11),(27,10),(11,29),(10,28),(8,24),(6,26),(0,2),(11,22),(10,21),(8,20),(6,18),(5,16),(4,15),(2,14),(0,12)] 494260224 889195893 INP_ALL INP_ALL && transportFits [(17,35),(16,34),(15,33),(14,32),(12,30)] 66537656189 1039654781 INP_ALL INP_ALL) && (transportFits [(6,28),(8,0),(1,2),(0,24),(9,27),(8,16),(7,25),(6,26),(3,15),(2,13),(1,12),(0,10)] 453097152 251659215 INP_ALL INP_ALL && ((inpA 2031)).all (fun a => ((inpA 4079)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch17 : (((((inpA 2045)).all (fun a => ((inpA 4093)).contains a) && ((inpA 2046)).all (fun a => ((inpA 4094)).contains a)) && (((inpA 3055)).all (fun a => ((inpA 3071)).contains a) && ((inpA 3063)).all (fun a => ((inpA 3071)).contains a))) && ((((inpA 3069)).all (fun a => ((inpA 3071)).contains a) && ((inpA 3567)).all (fun a => ((inpA 4079)).contains a)) && (((inpA 3575)).all (fun a => ((inpA 4087)).contains a) && ((inpA 3582)).all (fun a => ((inpA 4094)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch18 : (((((inpA 3823)).all (fun a => ((inpA 4079)).contains a) && ((inpA 3831)).all (fun a => ((inpA 3839)).contains a)) && (((inpA 3837)).all (fun a => ((inpA 3839)).contains a) && ((inpA 3838)).all (fun a => ((inpA 4094)).contains a))) && ((((inpA 3963)).all (fun a => ((inpA 4091)).contains a) && ((inpA 3963)).all (fun a => ((inpA 4091)).contains a)) && (((inpA 4015)).all (fun a => ((inpA 4079)).contains a) && ((inpA 4023)).all (fun a => ((inpA 4087)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch19 : ((((inpA 4027)).all (fun a => ((inpA 4031)).contains a) && ((inpA 4029)).all (fun a => ((inpA 4093)).contains a)) && (((inpA 4030)).all (fun a => ((inpA 4094)).contains a) && (!isGoalW 3593214148 IM4063 && !isGoalW 3593214148 IM4095))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : r0.all (f0 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1 : r1.all (f1 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4 : r4.all (f4 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7 : r7.all (f7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o11 : r11.all (f11 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o13 : r13.all (f13 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o20 : r20.all (f20 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o24 : r24.all (f24 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o29 : r29.all (f29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o32 : r32.all (f32 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o37 : r37.all (f37 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o39 : r39.all (f39 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41 : r41.all (f41 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o48 : r48.all (f48 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o54 : r54.all (f54 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o56 : r56.all (f56 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o58 : r58.all (f58 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o59 : r59.all (f59 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o60 : r60.all (f60 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o63 : r63.all (f63 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j64_0 : (r64.take 18).all (f64 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j64_1 : (r64.drop 18).all (f64 10) = true := by decide +kernel
lemma o64 : r64.all (f64 10) = true := all_first r64 (f64 10) 18 j64_0 j64_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o65 : r65.all (f65 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o69 : r69.all (f69 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o71 : r71.all (f71 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o72 : r72.all (f72 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o76 : r76.all (f76 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o79 : r79.all (f79 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o82 : r82.all (f82 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o84 : r84.all (f84 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o86 : r86.all (f86 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o88 : r88.all (f88 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o92 : r92.all (f92 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o97 : r97.all (f97 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o102 : r102.all (f102 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o106 : r106.all (f106 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o117 : r117.all (f117 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o119 : r119.all (f119 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120 : r120.all (f120 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o122 : r122.all (f122 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o127 : r127.all (f127 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130 : r130.all (f130 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o133 : r133.all (f133 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o135 : r135.all (f135 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j138_0 : (r138.take 13).all (f138 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j138_1 : (r138.drop 13).all (f138 8) = true := by decide +kernel
lemma o138 : r138.all (f138 8) = true := all_first r138 (f138 8) 13 j138_0 j138_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o142 : r142.all (f142 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o145 : r145.all (f145 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o155 : r155.all (f155 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o157 : r157.all (f157 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o159 : r159.all (f159 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o167 : r167.all (f167 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172 : r172.all (f172 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o178 : r178.all (f178 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2047 : (let inpw := IM2047; if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 169570183301414 13 inpw then !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 13 0 (Nat.sub 169570183301414 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3583 : (let inpw := IM3583; if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 169570183301414 13 inpw then !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 13 0 (Nat.sub 169570183301414 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3963 : (let inpw := IM3963; if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566690 13 inpw then !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 613566690 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3967 : (let inpw := IM3967; if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10579815028115748 13 inpw then !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 13 0 (Nat.sub 10579815028115748 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_0 : (KM4063.take 12).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_1 : ((KM4063.drop 12).take 12).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_2 : (KM4063.drop 24).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) = true := by decide +kernel
lemma oM4063 : KM4063.all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) = true := all_first KM4063 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 12 jM4063_0 (all_next KM4063 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 12 12 jM4063_1 jM4063_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4091 : (let inpw := IM4091; if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160840679573926 13 inpw then !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 13 0 (Nat.sub 160840679573926 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_0 : (KM4095.take 9).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_1 : ((KM4095.drop 9).take 1).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_2 : ((KM4095.drop 10).take 15).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g2_M4095_3 : ((KM4095.drop 25).take 1).all (fun s => !isGoalW 3593214148 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_0 : (K2_M4095_3.take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_1 : ((K2_M4095_3.drop 8).take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_2 : ((K2_M4095_3.drop 16).take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_3 : ((K2_M4095_3.drop 24).take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_4 : ((K2_M4095_3.drop 32).take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_5 : ((K2_M4095_3.drop 40).take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_6 : ((K2_M4095_3.drop 48).take 8).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2_M4095_3_7 : (K2_M4095_3.drop 56).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) = true := by decide +kernel
lemma jM4095_3 : ((KM4095.drop 25).take 1).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) = true := expand_refute 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 9 ((KM4095.drop 25).take 1) g2_M4095_3 (all_first K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 8 j2_M4095_3_0 (all_next K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 8 8 j2_M4095_3_1 (all_next K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 16 8 j2_M4095_3_2 (all_next K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 24 8 j2_M4095_3_3 (all_next K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 32 8 j2_M4095_3_4 (all_next K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 40 8 j2_M4095_3_5 (all_next K2_M4095_3 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 11 s.ls s.pz s.ws) 48 8 j2_M4095_3_6 j2_M4095_3_7)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_4 : (KM4095.drop 26).all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) = true := by decide +kernel
lemma oM4095 : KM4095.all (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) = true := all_first KM4095 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) 9 jM4095_0 (all_next KM4095 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) 9 1 jM4095_1 (all_next KM4095 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) 10 15 jM4095_2 (all_next KM4095 (fun s => !noptF 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue46 12 s.ls s.pz s.ws) 25 1 jM4095_3 jM4095_4)))

lemma s0 : SubRefuteFrom 455 INP_ALL 3 := prove_submatA c0 ball_nil o0
lemma s1 : SubRefuteFrom 29127 (inpA 4094) 6 := prove_submatA c1 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s0)) ball_nil) o1
lemma s2 : SubRefuteFrom 352407573 (inpA 4091) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(7,6),(7,8),(6,1),(1,28),(8,26),(7,24),(6,16),(1,13),(2,12),(1,4),(0,14)] (boolAndL (boolAnd40 mBatch0)) (by decide) s1
lemma s3 : SubRefuteFrom 477102108 (inpA 3583) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(12,6),(6,14),(6,8),(14,28),(0,27),(12,26),(8,22),(2,21),(6,20),(0,13),(0,1),(2,7),(1,4),(0,3)] (boolAndR (boolAnd40 mBatch0)) (by decide) s1
lemma s4 : SubRefuteFrom 29127 INP_ALL 5 := prove_submatA c4 (bc s0 ball_nil) o4
lemma s5 : SubRefuteFrom 3461133 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(7,6),(6,13),(13,21),(8,20),(7,18),(6,15),(1,3)] (boolAndL (boolAnd41 mBatch0)) (by decide) s4
lemma s6 : SubRefuteFrom 221564928 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(1,0),(1,7),(2,8),(1,6),(0,13),(13,27),(8,26),(7,24),(6,21),(2,20),(1,18),(0,15)] (boolAndR (boolAnd41 mBatch0)) (by decide) s4
lemma s7 : SubRefuteFrom 494260253 (inpA 3579) 9 := prove_submatA c7 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch0)) s2) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch0)) s3) (bc (subRefuteFrom_of_full 3579 (subRefute_of_all s5)) (bc (subRefuteFrom_of_full 3579 (subRefute_of_all s6)) ball_nil)))) o7
lemma s8 : SubRefuteFrom 57797512565 (inpA 2015) 9 := mapBound (k := 9) (k' := 9) (M' := 494260253) (A' := (inpA 3579)) [(3,5),(6,18),(8,20),(10,22),(11,21),(12,30),(14,32),(15,35),(16,34),(27,29)] (boolAndL (boolAnd43 mBatch0)) (by decide) s7
lemma s9 : SubRefuteFrom 9701733 (inpA 4094) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(13,14),(14,23),(13,20),(12,18),(7,11),(1,5)] (boolAndR (boolAnd43 mBatch0)) (by decide) s1
lemma s10 : SubRefuteFrom 3408717 (inpA 4094) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(7,8),(8,21),(7,20),(6,18),(7,13),(8,14),(7,9),(6,12),(1,3)] (boolAndL (boolAnd40 mBatch1)) (by decide) s1
lemma s11 : SubRefuteFrom 11537196 (inpA 4094) 5 := prove_submatA c11 ball_nil o11
lemma s12 : SubRefuteFrom 2405 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(7,11),(1,5)] (boolAndR (boolAnd40 mBatch1)) (by decide) s0
lemma s13 : SubRefuteFrom 11799405 (inpA 4094) 8 := prove_submatA c13 (bc s9 (bc s10 (bc s11 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s12)) ball_nil)))) o13
lemma s14 : SubRefuteFrom 766774080 (inpA 4079) 8 := mapBound (k := 8) (k' := 8) (M' := 11799405) (A' := (inpA 4094)) [(5,29),(3,27),(2,26),(0,24)] (boolAndL (boolAnd41 mBatch1)) (by decide) s13
lemma s15 : SubRefuteFrom 903089525 (inpA 2039) 9 := mapBound (k := 9) (k' := 9) (M' := 494260253) (A' := (inpA 3579)) [(3,5),(6,12),(6,18),(8,14),(8,20),(10,16),(10,22),(11,21),(15,23),(27,29)] (boolAndR (boolAnd41 mBatch1)) (by decide) s7
lemma s16 : SubRefuteFrom 889412981 (inpA 2043) 9 := mapBound (k := 9) (k' := 9) (M' := 494260253) (A' := (inpA 3579)) [(27,29),(17,10),(17,8),(17,15),(15,6),(11,21),(10,22),(8,20),(6,18),(3,5)] (boolAndL (boolAnd42 mBatch1)) (by decide) s7
lemma s17 : SubRefuteFrom 352322901 (inpA 4093) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(7,6),(6,8),(8,28),(7,26),(6,24),(7,1),(8,0),(7,10),(6,2),(1,13),(2,12),(1,4),(0,14)] (boolAndR (boolAnd42 mBatch1)) (by decide) s1
lemma s18 : SubRefuteFrom 872418612 (inpA 4093) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(8,7),(7,6),(6,29),(8,28),(7,26),(7,2),(6,1),(8,0),(7,11),(6,10),(1,14),(0,13),(2,12),(1,5),(0,4)] (boolAndL (boolAnd43 mBatch1)) (by decide) s1
lemma s19 : SubRefuteFrom 822086720 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(1,2),(2,0),(1,7),(0,8),(8,29),(7,28),(2,24),(1,11),(0,10)] (boolAndR (boolAnd43 mBatch1)) (by decide) s0
lemma s20 : SubRefuteFrom 889195893 (inpA 4093) 7 := prove_submatA c20 (bc s17 (bc s18 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s12)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s19)) ball_nil)))) o20
lemma s21 : SubRefuteFrom 352322901 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(7,6),(6,8),(8,28),(7,26),(6,24),(7,1),(8,0),(7,10),(6,2),(1,13),(2,12),(1,4),(0,14)] (boolAndL (boolAnd40 mBatch2)) (by decide) s4
lemma s22 : SubRefuteFrom 872418612 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(8,7),(7,6),(6,29),(8,28),(7,26),(7,2),(6,1),(8,0),(7,11),(6,10),(1,14),(0,13),(2,12),(1,5),(0,4)] (boolAndR (boolAnd40 mBatch2)) (by decide) s4
lemma s23 : SubRefuteFrom 620759360 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(1,0),(0,7),(7,29),(2,26),(1,24),(0,11)] (boolAndL (boolAnd41 mBatch2)) (by decide) s0
lemma s24 : SubRefuteFrom 889195893 INP_ALL 6 := prove_submatA c24 (bc s21 (bc s22 (bc s19 (bc s12 (bc s23 ball_nil))))) o24
lemma s25 : SubRefuteFrom 889412928 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(4,5),(0,2),(11,28),(10,29),(8,24),(6,26),(5,17),(4,16),(2,14),(0,12)] (boolAndR (boolAnd41 mBatch2)) (by decide) s24
lemma s26 : SubRefuteFrom 822287424 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(1,2),(1,13),(2,14),(14,29),(13,28),(1,7),(0,8),(8,24),(7,17),(2,16),(1,11),(0,10)] (boolAndL (boolAnd42 mBatch2)) (by decide) s4
lemma s27 : SubRefuteFrom 153957 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,17),(7,11),(1,5)] (boolAndR (boolAnd42 mBatch2)) (by decide) s4
lemma s28 : SubRefuteFrom 620910912 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(2,0),(1,13),(13,29),(0,7),(7,26),(2,24),(1,17),(0,11)] (boolAndL (boolAnd43 mBatch2)) (by decide) s4
lemma s29 : SubRefuteFrom 889412981 (inpA 4093) 9 := by
  apply prove_submatA c29 (bc s20 (bc s17 (bc s18 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s25)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s26)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s27)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s28)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s23)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s19)) ball_nil)))))))))
  rw [rEq29]
  exact o29
lemma s30 : SubRefuteFrom 872418612 (inpA 2047) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(0,12),(12,6),(6,29),(0,28),(12,26),(6,14),(2,11),(6,10),(0,13),(2,7),(1,5),(0,4)] (boolAndR (boolAnd43 mBatch2)) (by decide) s1
lemma s31 : SubRefuteFrom 954207744 (inpA 3583) 5 := mapBound (k := 5) (k' := 5) (M' := 11537196) (A' := (inpA 4094)) [(23,20),(11,8),(11,2),(20,29),(11,21),(2,9),(9,3),(8,28),(5,27),(3,22),(2,10)] (boolAndL (boolAnd40 mBatch3)) (by decide) s11
lemma s32 : SubRefuteFrom 988286650 (inpA 3583) 8 := prove_submatA c32 (bc s31 ball_nil) o32
lemma s33 : SubRefuteFrom 988286650 (inpA 2047) 8 := mapBound (k := 8) (k' := 8) (M' := 988286650) (A' := (inpA 3583)) [(27,29),(11,21),(10,22),(9,23),(7,19),(3,5)] (boolAndR (boolAnd40 mBatch3)) (by decide) s32
lemma s34 : SubRefuteFrom 784001920 (inpA 2047) 8 := mapBound (k := 8) (k' := 8) (M' := 988286650) (A' := (inpA 3583)) [(27,29),(26,28),(20,10),(10,3),(3,1),(11,21),(10,17),(9,23),(1,22),(7,19),(5,15),(4,14),(3,13),(1,8)] (boolAndL (boolAnd41 mBatch3)) (by decide) s32
lemma s35 : SubRefuteFrom 9701733 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(14,23),(13,20),(12,18),(7,11),(1,5)] (boolAndR (boolAnd41 mBatch3)) (by decide) s4
lemma s36 : SubRefuteFrom 3408717 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(7,8),(8,21),(7,20),(6,18),(7,13),(8,14),(7,9),(6,12),(1,3)] (boolAndL (boolAnd42 mBatch3)) (by decide) s4
lemma s37 : SubRefuteFrom 11983725 INP_ALL 7 := prove_submatA c37 (bc s35 (bc s27 (bc s5 (bc s36 ball_nil)))) o37
lemma s38 : SubRefuteFrom 1863687 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(8,20),(7,19),(6,18)] (boolAndR (boolAnd42 mBatch3)) (by decide) s4
lemma s39 : SubRefuteFrom 3994575 INP_ALL 7 := prove_submatA c39 (bc s38 (bc s4 (bc s5 (bc s36 ball_nil)))) o39
lemma s40 : SubRefuteFrom 10385895 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 3994575) (A' := INP_ALL) [(9,23),(15,17),(9,21),(9,11),(8,20),(7,19),(6,18),(3,5)] (boolAndL (boolAnd43 mBatch3)) (by decide) s39
lemma s41 : SubRefuteFrom 11799405 INP_ALL 6 := prove_submatA c41 (bc s35 (bc s36 ball_nil)) o41
lemma s42 : SubRefuteFrom 12061614 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 11799405) (A' := INP_ALL) [(18,19),(6,7),(0,1)] (boolAndR (boolAnd43 mBatch3)) (by decide) s41
lemma s43 : SubRefuteFrom 39728449893 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(14,35),(13,32),(12,30),(7,11),(1,5)] (boolAndL (boolAnd40 mBatch4)) (by decide) s4
lemma s44 : SubRefuteFrom 13962051597 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(7,8),(14,33),(13,32),(12,30),(8,21),(7,20),(6,18),(1,3)] (boolAndR (boolAnd40 mBatch4)) (by decide) s4
lemma s45 : SubRefuteFrom 40802191782 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(14,35),(13,32),(12,31),(7,6),(6,11),(1,0),(0,5)] (boolAndL (boolAnd41 mBatch4)) (by decide) s4
lemma s46 : SubRefuteFrom 7516221447 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(8,32),(7,31),(6,30)] (boolAndR (boolAnd41 mBatch4)) (by decide) s4
lemma s47 : SubRefuteFrom 15036055566 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(7,8),(14,33),(13,32),(12,31),(8,21),(7,20),(6,19),(1,0),(0,3)] (boolAndL (boolAnd42 mBatch4)) (by decide) s4
lemma s48 : SubRefuteFrom 698616384 INP_ALL 4 := prove_submatA c48 ball_nil o48
lemma s49 : SubRefuteFrom 11184768 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 698616384) (A' := INP_ALL) [(6,7),(13,24),(15,27),(17,29),(18,19)] (boolAndR (boolAnd42 mBatch4)) (by decide) s48
lemma s50 : SubRefuteFrom 10750569 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 11184768) (A' := INP_ALL) [(0,13),(3,15),(5,17),(6,7),(18,19)] (boolAndL (boolAnd43 mBatch4)) (by decide) s49
lemma s51 : SubRefuteFrom 11012778 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 10750569) (A' := INP_ALL) [(18,19),(6,7),(0,1)] (boolAndR (boolAnd43 mBatch4)) (by decide) s50
lemma s52 : SubRefuteFrom 3670926 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(7,8),(7,6),(8,21),(6,20),(7,19),(6,13),(8,14),(7,12),(6,9),(1,0),(0,3)] (boolAndL (boolAnd40 mBatch5)) (by decide) s4
lemma s53 : SubRefuteFrom 9963942 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(14,23),(13,20),(12,19),(7,6),(6,11),(1,0),(0,5)] (boolAndR (boolAnd40 mBatch5)) (by decide) s4
lemma s54 : SubRefuteFrom 715827882 INP_ALL 6 := prove_submatA c54 (bc s51 ball_nil) o54
lemma s55 : SubRefuteFrom 45108341418 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 715827882) (A' := INP_ALL) [(25,31),(27,33),(29,35)] (boolAndL (boolAnd41 mBatch5)) (by decide) s54
lemma s56 : SubRefuteFrom 49404373934 INP_ALL 8 := prove_submatA c56 (bc s45 (bc s47 (bc s52 (bc s53 (bc s55 (bc s49 ball_nil)))))) o56
lemma s57 : SubRefuteFrom 1835015 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(8,20),(7,19),(6,18)] (boolAndR (boolAnd41 mBatch5)) (by decide) s0
lemma s58 : SubRefuteFrom 12323823 INP_ALL 7 := prove_submatA c58 (bc s41 (bc s52 (bc s57 (bc s0 ball_nil)))) o58
lemma s59 : SubRefuteFrom 50478189551 INP_ALL 8 := prove_submatA c59 (bc s58 (bc s43 (bc s44 ball_nil))) o59
lemma s60 : SubRefuteFrom 50466061295 INP_ALL 8 := prove_submatA c60 (bc s27 (bc s45 (bc s46 ball_nil))) o60
lemma s61 : SubRefuteFrom 8255455 INP_ALL 8 := mapBound (k := 8) (k' := 8) (M' := 50466061295) (A' := INP_ALL) [(3,4),(3,5),(6,18),(6,30),(7,19),(7,31),(8,20),(8,32),(9,22),(9,35),(10,33),(11,21),(15,16),(15,17)] (boolAndL (boolAnd42 mBatch5)) (by decide) s60
lemma s62 : SubRefuteFrom 50478379055 INP_ALL 8 := mapBound (k := 8) (k' := 8) (M' := 8255455) (A' := INP_ALL) [(4,5),(6,30),(7,31),(8,32),(9,33),(10,35),(16,17),(22,23)] (boolAndR (boolAnd42 mBatch5)) (by decide) s61
lemma s63 : SubRefuteFrom 46182349504 INP_ALL 6 := prove_submatA c63 ball_nil o63
lemma s64 : SubRefuteFrom 50478382063 INP_ALL 10 := by
  apply prove_submatA c64 (bc s37 (bc s40 (bc s39 (bc s42 (bc s43 (bc s44 (bc s45 (bc s46 (bc s47 (bc s51 (bc s56 (bc s59 (bc s60 (bc s62 (bc s63 ball_nil)))))))))))))))
  rw [rEq64]
  exact o64
lemma s65 : SubRefuteFrom 117440967 INP_ALL 5 := prove_submatA c65 (bc s0 ball_nil) o65
lemma s66 : SubRefuteFrom 117469632 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 117440967) (A' := INP_ALL) [(0,2),(8,24),(7,25),(6,26),(2,14),(1,13),(0,12)] (boolAndL (boolAnd43 mBatch5)) (by decide) s65
lemma s67 : SubRefuteFrom 117469191 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(6,8),(8,26),(7,25),(6,24),(2,12),(1,13),(0,14)] (boolAndR (boolAnd43 mBatch5)) (by decide) s4
lemma s68 : SubRefuteFrom 352322880 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(8,1),(8,0),(7,28),(6,2),(2,26),(1,24),(0,10)] (boolAndL (boolAnd40 mBatch6)) (by decide) s0
lemma s69 : SubRefuteFrom 889195840 INP_ALL 4 := prove_submatA c69 (bc s23 (bc s68 ball_nil)) o69
lemma s70 : SubRefuteFrom 83906885 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 889195840) (A' := INP_ALL) [(12,28),(14,29),(12,11),(11,2),(10,0),(0,24),(2,26),(0,8)] (boolAndR (boolAnd40 mBatch6)) (by decide) s69
lemma s71 : SubRefuteFrom 117469639 INP_ALL 7 := prove_submatA c71 (bc s66 (bc s4 (bc s65 (bc s67 (bc s70 ball_nil))))) o71
lemma s72 : SubRefuteFrom 385877463 INP_ALL 6 := prove_submatA c72 (bc s65 ball_nil) o72
lemma s73 : SubRefuteFrom 255651840 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 385877463) (A' := INP_ALL) [(27,10),(10,28),(8,24),(7,25),(6,26),(0,2),(10,21),(8,20),(7,19),(6,18),(4,15),(2,14),(1,13),(0,12)] (boolAndL (boolAnd41 mBatch6)) (by decide) s72
lemma s74 : SubRefuteFrom 119275527 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 117440967) (A' := INP_ALL) [(8,20),(7,19),(6,18)] (boolAndR (boolAnd41 mBatch6)) (by decide) s65
lemma s75 : SubRefuteFrom 85197120 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(2,8),(8,7),(8,0),(7,26),(2,24),(1,20),(0,18)] (boolAndL (boolAnd42 mBatch6)) (by decide) s0
lemma s76 : SubRefuteFrom 119275968 INP_ALL 4 := prove_submatA c76 (bc s75 ball_nil) o76
lemma s77 : SubRefuteFrom 1311045 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(1,7),(7,20),(1,18),(0,8)] (boolAndR (boolAnd42 mBatch6)) (by decide) s0
lemma s78 : SubRefuteFrom 1573254 INP_ALL 3 := mapBound (k := 3) (k' := 3) (M' := 455) (A' := INP_ALL) [(1,7),(1,0),(7,6),(6,20),(1,8),(0,19)] (boolAndL (boolAnd43 mBatch6)) (by decide) s0
lemma s79 : SubRefuteFrom 119275975 INP_ALL 6 := prove_submatA c79 (bc s74 (bc s65 (bc s76 (bc s77 (bc s78 ball_nil))))) o79
lemma s80 : SubRefuteFrom 221512525 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(27,5),(5,29),(21,2),(11,8),(8,26),(11,20),(8,18),(5,4),(8,10),(2,28),(5,9),(4,3),(3,0),(2,6),(0,24)] (boolAndR (boolAnd43 mBatch6)) (by decide) s24
lemma s81 : SubRefuteFrom 221512512 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(1,2),(1,0),(2,8),(1,6),(8,27),(0,26),(6,24),(0,13),(8,14),(7,21),(6,12),(2,20),(1,18),(0,9)] (boolAndL (boolAnd40 mBatch7)) (by decide) s4
lemma s82 : SubRefuteFrom 255591360 INP_ALL 6 := prove_submatA c82 (bc s81 ball_nil) o82
lemma s83 : SubRefuteFrom 234881934 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 10750569) (A' := INP_ALL) [(0,18),(18,6),(6,27),(0,26),(18,25),(6,8),(0,5),(8,23),(6,11),(6,7),(5,2),(2,21),(0,9),(0,1)] (boolAndR (boolAnd40 mBatch7)) (by decide) s50
lemma s84 : SubRefuteFrom 251659215 INP_ALL 6 := prove_submatA c84 (bc s65 (bc s83 ball_nil)) o84
lemma s85 : SubRefuteFrom 238551054 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 117440967) (A' := INP_ALL) [(24,27),(6,8),(6,7),(8,21),(7,20),(6,19),(0,3)] (boolAndL (boolAnd41 mBatch7)) (by decide) s65
lemma s86 : SubRefuteFrom 255591375 INP_ALL 8 := prove_submatA c86 (bc s79 (bc s80 (bc s82 (bc s84 (bc s52 (bc s74 (bc s36 (bc s85 (bc s81 ball_nil))))))))) o86
lemma s87 : SubRefuteFrom 238608398 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(1,7),(1,21),(21,2),(2,8),(8,26),(7,3),(2,9),(3,27),(9,20),(8,19),(7,15),(2,14),(3,0),(2,6),(1,24),(0,13)] (boolAndR (boolAnd41 mBatch7)) (by decide) s84
lemma s88 : SubRefuteFrom 255652815 INP_ALL 9 := prove_submatA c88 (bc s71 (bc s73 (bc s5 (bc s86 (bc s87 ball_nil))))) o88
lemma s89 : SubRefuteFrom 42530404839 INP_ALL 9 := mapBound (k := 9) (k' := 9) (M' := 255652815) (A' := INP_ALL) [(9,8),(8,7),(7,6),(6,27),(27,35),(9,32),(8,31),(7,30),(6,29),(15,17),(9,21),(9,11),(8,20),(7,19),(6,18),(3,5)] (boolAndL (boolAnd42 mBatch7)) (by decide) s88
lemma s90 : SubRefuteFrom 7633633735 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 119275975) (A' := INP_ALL) [(20,32),(19,31),(18,30)] (boolAndR (boolAnd42 mBatch7)) (by decide) s79
lemma s91 : SubRefuteFrom 16357785615 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(9,33),(8,32),(7,31),(6,30)] (boolAndL (boolAnd43 mBatch7)) (by decide) s84
lemma s92 : SubRefuteFrom 16357786575 INP_ALL 7 := prove_submatA c92 (bc s90 (bc s91 (bc s84 ball_nil))) o92
lemma s93 : SubRefuteFrom 40349206885 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(4,28),(28,35),(5,29),(11,2),(10,32),(2,26),(5,0),(4,30),(2,6),(0,24)] (boolAndR (boolAnd43 mBatch7)) (by decide) s24
lemma s94 : SubRefuteFrom 251720640 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(0,2),(9,27),(8,24),(7,25),(6,26),(3,15),(2,14),(1,13),(0,12)] (boolAndL (boolAnd40 mBatch8)) (by decide) s84
lemma s95 : SubRefuteFrom 16357847040 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(27,9),(26,6),(25,7),(24,8),(0,2),(9,33),(8,32),(7,31),(6,30),(3,15),(2,14),(1,13),(0,12)] (boolAndR (boolAnd40 mBatch8)) (by decide) s84
lemma s96 : SubRefuteFrom 771754926 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(24,29),(6,11),(0,5)] (boolAndL (boolAnd41 mBatch8)) (by decide) s84
lemma s97 : SubRefuteFrom 51254590447 INP_ALL 10 := by
  apply prove_submatA c97 (bc s89 (bc s92 (bc s93 (bc s91 (bc s94 (bc s84 (bc s95 (bc s96 (bc s28 (bc s45 (bc s4 (bc s60 ball_nil))))))))))))
  rw [rEq97]
  exact o97
lemma s98 : SubRefuteFrom 51266908207 INP_ALL 10 := mapBound (k := 10) (k' := 10) (M' := 51254590447) (A' := INP_ALL) [(33,35),(27,29),(9,11),(15,17),(11,23),(9,21),(8,20),(7,19),(6,18),(3,5)] (boolAndR (boolAnd41 mBatch8)) (by decide) s97
lemma s99 : SubRefuteFrom 664537575 INP_ALL 8 := mapBound (k := 8) (k' := 8) (M' := 255591375) (A' := INP_ALL) [(27,29),(9,23),(9,21),(9,11),(8,20),(7,19),(6,18),(3,5)] (boolAndL (boolAnd42 mBatch8)) (by decide) s86
lemma s100 : SubRefuteFrom 53435436096 (inpA 3071) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(13,1),(1,7),(7,14),(7,2),(2,8),(14,35),(13,34),(1,30),(1,12),(8,29),(7,28),(2,24),(1,11),(0,10)] (boolAndR (boolAnd42 mBatch8)) (by decide) s1
lemma s101 : SubRefuteFrom 27269529600 (inpA 3071) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(1,7),(7,14),(2,8),(2,0),(1,12),(0,6),(14,34),(13,33),(12,30),(8,28),(7,27),(6,24),(2,22),(1,21),(0,18)] (boolAndL (boolAnd43 mBatch8)) (by decide) s1
lemma s102 : SubRefuteFrom 62174531136 (inpA 3039) 9 := prove_submatA c102 (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch8)) s100) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch9)) s101) ball_nil)) o102
lemma s103 : SubRefuteFrom 9701733 (inpA 3839) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(13,1),(1,23),(13,20),(7,18),(7,12),(7,11),(1,14),(1,5),(0,8)] (boolAndR (boolAnd40 mBatch9)) (by decide) s1
lemma s104 : SubRefuteFrom 3408717 (inpA 3839) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(12,0),(12,6),(0,21),(6,20),(12,18),(6,13),(0,1),(6,9),(6,7),(1,14),(1,3),(0,8)] (boolAndL (boolAnd41 mBatch9)) (by decide) s1
lemma s105 : SubRefuteFrom 11537196 (inpA 3839) 5 := mapBound (k := 5) (k' := 5) (M' := 11537196) (A' := (inpA 4094)) [(11,21),(5,20),(3,8)] (boolAndR (boolAnd41 mBatch9)) (by decide) s11
lemma s106 : SubRefuteFrom 11799405 (inpA 3839) 8 := prove_submatA c106 (bc s103 (bc s104 (bc s105 ball_nil))) o106
lemma s107 : SubRefuteFrom 971247168 (inpA 3071) 8 := mapBound (k := 8) (k' := 8) (M' := 11799405) (A' := (inpA 3839)) [(5,2),(5,3),(3,0),(2,20),(20,29),(0,8),(8,28),(5,27),(3,24),(2,22),(0,10)] (boolAndL (boolAnd42 mBatch9)) (by decide) s106
lemma s108 : SubRefuteFrom 971480640 (inpA 3067) 9 := mapBound (k := 9) (k' := 9) (M' := 62174531136) (A' := (inpA 3039)) [(12,30),(15,33),(16,34),(17,35)] (boolAndR (boolAnd42 mBatch9)) (by decide) s102
lemma s109 : SubRefuteFrom 889412981 (inpA 3070) 9 := mapBound (k := 9) (k' := 9) (M' := 494260253) (A' := (inpA 3579)) [(22,29),(22,18),(18,20),(22,17),(21,11),(20,10),(18,8),(17,4),(4,6),(11,28),(10,27),(8,24),(6,26),(3,16),(4,15),(3,5),(2,12),(0,14)] (boolAndL (boolAnd43 mBatch9)) (by decide) s7
lemma s110 : SubRefuteFrom 31632654365 (inpA 3551) 9 := mapBound (k := 9) (k' := 9) (M' := 494260253) (A' := (inpA 3579)) [(12,30),(14,32),(15,33),(16,34)] (boolAndR (boolAnd43 mBatch9)) (by decide) s7
lemma s111 : SubRefuteFrom 494143325 (inpA 4087) 9 := mapBound (k := 9) (k' := 9) (M' := 889412981) (A' := (inpA 4093)) [(27,29),(10,11),(11,22),(10,21),(8,20),(6,18),(11,9),(10,16),(9,17),(8,14),(6,12),(3,5)] (boolAndL (boolAnd40 mBatch10)) (by decide) s29
lemma s112 : SubRefuteFrom 494143325 (inpA 3581) 9 := mapBound (k := 9) (k' := 9) (M' := 494260253) (A' := (inpA 3579)) [(6,12),(8,14),(9,15),(10,16)] (boolAndR (boolAnd40 mBatch10)) (by decide) s7
lemma s113 : SubRefuteFrom 784001920 (inpA 3583) 8 := mapBound (k := 8) (k' := 8) (M' := 988286650) (A' := (inpA 3583)) [(26,28),(20,22),(5,3),(3,1),(1,17),(1,10),(5,15),(4,14),(3,13),(1,8)] (boolAndL (boolAnd41 mBatch10)) (by decide) s32
lemma s114 : SubRefuteFrom 16361779215 INP_ALL 9 := mapBound (k := 9) (k' := 9) (M' := 255652815) (A' := INP_ALL) [(9,33),(8,32),(7,31),(6,30)] (boolAndR (boolAnd41 mBatch10)) (by decide) s88
lemma s115 : SubRefuteFrom 48330181485 (inpA 3807) 9 := mapBound (k := 9) (k' := 9) (M' := 62174531136) (A' := (inpA 3039)) [(0,24),(2,28),(3,27),(5,29),(8,10),(20,22),(32,34)] (boolAndL (boolAnd42 mBatch10)) (by decide) s102
lemma s116 : SubRefuteFrom 11983725 (inpA 3835) 9 := mapBound (k := 9) (k' := 9) (M' := 62174531136) (A' := (inpA 3039)) [(0,24),(2,28),(3,27),(5,29),(8,10),(12,30),(14,34),(15,33),(17,35),(20,22)] (boolAndR (boolAnd42 mBatch10)) (by decide) s102
lemma s117 : SubRefuteFrom 117440967 (inpA 4093) 6 := prove_submatA c117 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s0)) ball_nil) o117
lemma s118 : SubRefuteFrom 7633633287 (inpA 4063) 6 := mapBound (k := 6) (k' := 6) (M' := 117440967) (A' := (inpA 4093)) [(8,32),(7,31),(6,30)] (boolAndL (boolAnd43 mBatch10)) (by decide) s117
lemma s119 : SubRefuteFrom 10750528 INP_ALL 3 := prove_submatA c119 ball_nil o119
lemma s120 : SubRefuteFrom 10750569 (inpA 4093) 5 := prove_submatA c120 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s119)) ball_nil) o120
lemma s121 : SubRefuteFrom 20719861779 (inpA 4063) 5 := mapBound (k := 5) (k' := 5) (M' := 10750569) (A' := (inpA 4093)) [(9,6),(9,11),(11,21),(9,18),(6,23),(23,34),(21,31),(18,30),(11,28),(9,25),(6,24),(4,3),(3,1),(1,0),(0,5)] (boolAndR (boolAnd43 mBatch10)) (by decide) s120
lemma s122 : SubRefuteFrom 25081937943 (inpA 3935) 8 := prove_submatA c122 (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch11)) s118) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch11)) s121) ball_nil)) o122
lemma s123 : SubRefuteFrom 654473664 (inpA 3951) 8 := mapBound (k := 8) (k' := 8) (M' := 25081937943) (A' := (inpA 3935)) [(0,14),(1,13),(2,12),(4,17),(6,30),(6,26),(7,31),(7,25),(8,32),(8,24),(11,28),(29,34)] (boolAndL (boolAnd41 mBatch11)) (by decide) s122
lemma s124 : SubRefuteFrom 391905303 (inpA 3959) 8 := mapBound (k := 8) (k' := 8) (M' := 25081937943) (A' := (inpA 3935)) [(18,30),(19,31),(20,32),(22,34)] (boolAndR (boolAnd41 mBatch11)) (by decide) s122
lemma s125 : SubRefuteFrom 783810606 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(27,24),(24,29),(6,8),(6,7),(9,23),(8,21),(7,20),(6,19),(3,0),(0,5)] (boolAndL (boolAnd42 mBatch11)) (by decide) s84
lemma s126 : SubRefuteFrom 637536678 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 117440967) (A' := INP_ALL) [(24,29),(6,11),(0,5)] (boolAndR (boolAnd42 mBatch11)) (by decide) s65
lemma s127 : SubRefuteFrom 783813550 INP_ALL 8 := prove_submatA c127 (bc s96 (bc s125 (bc s85 (bc s126 (bc s52 (bc s53 (bc s51 ball_nil))))))) o127
lemma s128 : SubRefuteFrom 838864050 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 10750569) (A' := INP_ALL) [(23,29),(21,28),(18,25),(9,10),(6,7),(3,4),(0,1)] (boolAndL (boolAnd43 mBatch11)) (by decide) s50
lemma s129 : SubRefuteFrom 443023386 INP_ALL 4 := mapBound (k := 4) (k' := 4) (M' := 10750569) (A' := INP_ALL) [(21,23),(21,18),(23,28),(21,11),(18,27),(11,25),(9,22),(6,19),(4,3),(3,5),(0,1)] (boolAndR (boolAnd43 mBatch11)) (by decide) s50
lemma s130 : SubRefuteFrom 988286650 INP_ALL 7 := prove_submatA c130 (bc s128 (bc s51 (bc s129 ball_nil))) o130
lemma s131 : SubRefuteFrom 784001920 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 988286650) (A' := INP_ALL) [(26,28),(20,22),(5,3),(3,1),(1,17),(1,10),(5,15),(4,14),(3,13),(1,8)] (boolAndL (boolAnd40 mBatch12)) (by decide) s130
lemma s132 : SubRefuteFrom 637692326 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(1,29),(1,17),(17,3),(3,27),(3,2),(9,14),(7,26),(2,13),(3,11),(2,6),(1,24),(0,5)] (boolAndR (boolAnd40 mBatch12)) (by decide) s84
lemma s133 : SubRefuteFrom 784001966 INP_ALL 9 := by
  apply prove_submatA c133 (bc s127 (bc s131 (bc s132 (bc s87 (bc s52 (bc s53 (bc s51 (bc s54 ball_nil))))))))
  rw [rEq133]
  exact o133
lemma s134 : SubRefuteFrom 119304192 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 117440967) (A' := INP_ALL) [(8,24),(7,25),(6,26),(0,2),(8,20),(7,19),(6,18),(2,14),(1,13),(0,12)] (boolAndL (boolAnd41 mBatch12)) (by decide) s65
lemma s135 : SubRefuteFrom 255652800 (inpA 4091) 8 := prove_submatA c135 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s134)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s6)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s66)) ball_nil))) o135
lemma s136 : SubRefuteFrom 29451202560 (inpA 4091) 8 := mapBound (k := 8) (k' := 8) (M' := 255652800) (A' := (inpA 4091)) [(9,7),(9,6),(8,26),(26,34),(7,20),(20,33),(6,14),(14,31),(9,30),(8,28),(7,22),(6,16)] (boolAndR (boolAnd41 mBatch12)) (by decide) s135
lemma s137 : SubRefuteFrom 55616683200 (inpA 4091) 8 := mapBound (k := 8) (k' := 8) (M' := 255652800) (A' := (inpA 4091)) [(9,7),(8,6),(7,27),(6,26),(27,35),(26,34),(9,31),(8,30),(7,29),(6,28),(15,17),(14,16),(9,21),(8,20),(9,11),(8,10),(7,19),(6,18)] (boolAndL (boolAnd42 mBatch12)) (by decide) s135
lemma s138 : SubRefuteFrom 732871360 INP_ALL 8 := by
  apply prove_submatA c138 (bc s48 ball_nil)
  rw [rEq138]
  exact o138
lemma s139 : SubRefuteFrom 385877463 (inpA 3965) 8 := mapBound (k := 8) (k' := 8) (M' := 25081937943) (A' := (inpA 3935)) [(6,30),(7,31),(8,32),(10,34)] (boolAndR (boolAnd42 mBatch12)) (by decide) s122
lemma s140 : SubRefuteFrom 12061614 (inpA 3966) 8 := mapBound (k := 8) (k' := 8) (M' := 11799405) (A' := (inpA 4094)) [(0,1),(6,7),(18,19)] (boolAndL (boolAnd43 mBatch12)) (by decide) s13
lemma s141 : SubRefuteFrom 664537536 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 255591360) (A' := INP_ALL) [(27,29),(9,23),(9,21),(9,11),(8,20),(7,19),(6,18)] (boolAndR (boolAnd43 mBatch12)) (by decide) s82
lemma s142 : SubRefuteFrom 800852928 (inpA 3967) 8 := prove_submatA c142 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s141)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s82)) ball_nil)) o142
lemma s143 : SubRefuteFrom 1005326016 (inpA 3967) 8 := mapBound (k := 8) (k' := 8) (M' := 800852928) (A' := (inpA 3967)) [(26,28),(20,22),(8,10)] (boolAndL (boolAnd40 mBatch13)) (by decide) s142
lemma s144 : SubRefuteFrom 184595136 (inpA 3967) 5 := mapBound (k := 5) (k' := 5) (M' := 10750569) (A' := (inpA 4093)) [(5,23),(23,27),(11,25),(5,24),(11,3),(5,9),(3,21),(11,15),(9,0),(0,6),(6,18),(5,13),(3,12),(0,7)] (boolAndR (boolAnd40 mBatch13)) (by decide) s120
lemma s145 : SubRefuteFrom 255652800 (inpA 3967) 8 := prove_submatA c145 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s82)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s134)) (bc s144 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s66)) ball_nil)))) o145
lemma s146 : SubRefuteFrom 664697280 (inpA 3967) 8 := mapBound (k := 8) (k' := 8) (M' := 255652800) (A' := (inpA 3967)) [(27,29),(9,23),(15,17),(9,21),(9,11),(8,20),(7,19),(6,18)] (boolAndL (boolAnd41 mBatch13)) (by decide) s145
lemma s147 : SubRefuteFrom 119304199 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 117469639) (A' := INP_ALL) [(8,20),(7,19),(6,18)] (boolAndR (boolAnd41 mBatch13)) (by decide) s71
lemma s148 : SubRefuteFrom 57797512565 (inpA 3999) 9 := mapBound (k := 9) (k' := 9) (M' := 889412981) (A' := (inpA 4093)) [(0,10),(2,28),(5,34),(5,16),(8,24),(11,30),(11,12),(14,29),(14,32),(17,35)] (boolAndL (boolAnd42 mBatch13)) (by decide) s29
lemma s149 : SubRefuteFrom 889412981 (inpA 4031) 9 := mapBound (k := 9) (k' := 9) (M' := 889412981) (A' := (inpA 4093)) [(0,10),(2,28),(5,16),(8,24),(11,12),(14,29)] (boolAndR (boolAnd42 mBatch13)) (by decide) s29
lemma s150 : SubRefuteFrom 22900899861 (inpA 4063) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(1,0),(7,6),(6,8),(0,34),(1,32),(2,30),(8,28),(7,26),(6,24),(1,13),(2,12),(1,4),(0,14)] (boolAndL (boolAnd43 mBatch13)) (by decide) s1
lemma s151 : SubRefuteFrom 42530245056 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 255591360) (A' := INP_ALL) [(9,8),(8,7),(7,6),(6,27),(27,35),(9,32),(8,31),(7,30),(6,29),(9,21),(9,11),(8,20),(7,19),(6,18)] (boolAndR (boolAnd43 mBatch13)) (by decide) s82
lemma s152 : SubRefuteFrom 42530402304 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(24,25),(25,26),(26,9),(27,35),(26,6),(25,7),(24,8),(0,2),(9,32),(8,31),(7,30),(6,29),(3,17),(2,14),(1,13),(0,12)] (boolAndL (boolAnd40 mBatch14)) (by decide) s84
lemma s153 : SubRefuteFrom 7633661952 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 117440967) (A' := INP_ALL) [(26,6),(25,7),(24,8),(0,2),(8,32),(7,31),(6,30),(2,14),(1,13),(0,12)] (boolAndR (boolAnd40 mBatch14)) (by decide) s65
lemma s154 : SubRefuteFrom 40349206848 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(13,14),(1,0),(14,35),(13,32),(12,30),(0,7),(7,29),(2,26),(1,24),(0,11)] (boolAndL (boolAnd41 mBatch14)) (by decide) s4
lemma s155 : SubRefuteFrom 42530404800 (inpA 4063) 8 := prove_submatA c155 (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s151)) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s152)) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s153)) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s154)) ball_nil)))) o155
lemma s156 : SubRefuteFrom 29451202560 (inpA 4063) 8 := mapBound (k := 8) (k' := 8) (M' := 42530404800) (A' := (inpA 4063)) [(34,32),(32,35),(32,33),(28,26),(26,29),(26,27),(11,7),(8,6),(6,22),(7,14),(6,17),(14,21),(11,19),(8,18),(7,16),(6,15)] (boolAndR (boolAnd41 mBatch14)) (by decide) s155
lemma s157 : SubRefuteFrom 251659215 (inpA 4093) 7 := prove_submatA c157 (bc s117 ball_nil) o157
lemma s158 : SubRefuteFrom 16357785615 (inpA 4063) 7 := mapBound (k := 7) (k' := 7) (M' := 251659215) (A' := (inpA 4093)) [(9,33),(8,32),(7,31),(6,30)] (boolAndL (boolAnd42 mBatch14)) (by decide) s157
lemma s159 : SubRefuteFrom 251720655 (inpA 4093) 8 := prove_submatA c159 (bc s157 ball_nil) o159
lemma s160 : SubRefuteFrom 42530402343 (inpA 4063) 8 := mapBound (k := 8) (k' := 8) (M' := 251720655) (A' := (inpA 4093)) [(9,7),(8,6),(7,27),(27,35),(6,15),(15,32),(9,31),(8,30),(7,29),(6,17),(3,5)] (boolAndR (boolAnd42 mBatch14)) (by decide) s159
lemma s161 : SubRefuteFrom 55616683200 (inpA 4063) 8 := mapBound (k := 8) (k' := 8) (M' := 42530404800) (A' := (inpA 4063)) [(32,34),(26,28),(14,16),(8,10)] (boolAndL (boolAnd43 mBatch14)) (by decide) s155
lemma s162 : SubRefuteFrom 16110120975 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 3994575) (A' := INP_ALL) [(9,33),(8,32),(7,31),(6,30)] (boolAndR (boolAnd43 mBatch14)) (by decide) s39
lemma s163 : SubRefuteFrom 117469191 (inpA 4091) 6 := mapBound (k := 6) (k' := 6) (M' := 29127) (A' := (inpA 4094)) [(6,8),(8,26),(7,25),(6,24),(2,12),(1,13),(0,14)] (boolAndL (boolAnd40 mBatch15)) (by decide) s1
lemma s164 : SubRefuteFrom 460175040 (inpA 4091) 8 := mapBound (k := 8) (k' := 8) (M' := 255652800) (A' := (inpA 4091)) [(26,28),(20,22),(14,16),(8,10)] (boolAndR (boolAnd40 mBatch15)) (by decide) s135
lemma s165 : SubRefuteFrom 766958400 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 11983725) (A' := INP_ALL) [(5,29),(3,27),(2,26),(0,24)] (boolAndL (boolAnd41 mBatch15)) (by decide) s37
lemma s166 : SubRefuteFrom 352407573 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(7,6),(7,8),(6,1),(1,28),(8,26),(7,24),(6,16),(1,13),(2,12),(1,4),(0,14)] (boolAndR (boolAnd41 mBatch15)) (by decide) s4
lemma s167 : SubRefuteFrom 889412981 INP_ALL 7 := prove_submatA c167 (bc s27 (bc s166 (bc s21 (bc s28 ball_nil)))) o167
lemma s168 : SubRefuteFrom 903089525 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 889412981) (A' := INP_ALL) [(17,23),(16,22),(14,20),(12,18)] (boolAndL (boolAnd42 mBatch15)) (by decide) s167
lemma s169 : SubRefuteFrom 971480640 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 11983725) (A' := INP_ALL) [(5,3),(5,0),(3,20),(20,29),(2,14),(14,28),(0,8),(8,27),(5,24),(3,22),(2,16),(0,10)] (boolAndR (boolAnd42 mBatch15)) (by decide) s37
lemma s170 : SubRefuteFrom 494143325 INP_ALL 7 := mapBound (k := 7) (k' := 7) (M' := 889412981) (A' := INP_ALL) [(27,29),(10,11),(11,22),(10,21),(8,20),(6,18),(11,9),(10,16),(9,17),(8,14),(6,12),(3,5)] (boolAndL (boolAnd43 mBatch15)) (by decide) s167
lemma s171 : SubRefuteFrom 477102108 INP_ALL 5 := mapBound (k := 5) (k' := 5) (M' := 29127) (A' := INP_ALL) [(7,6),(8,1),(7,2),(6,0),(0,28),(1,27),(2,26),(8,22),(7,21),(6,20),(1,13),(0,14),(2,12),(1,4),(0,3)] (boolAndR (boolAnd43 mBatch15)) (by decide) s4
lemma s172 : SubRefuteFrom 1022365500 INP_ALL 7 := prove_submatA c172 (bc s171 (bc s22 ball_nil)) o172
lemma s173 : SubRefuteFrom 971247168 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 11799405) (A' := INP_ALL) [(5,2),(5,3),(3,0),(2,20),(20,29),(0,8),(8,28),(5,27),(3,24),(2,22),(0,10)] (boolAndL (boolAnd40 mBatch16)) (by decide) s41
lemma s174 : SubRefuteFrom 357912597 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(22,8),(22,5),(8,29),(8,11),(8,0),(5,24),(5,6),(11,20),(0,18),(8,16),(6,14),(5,12),(2,28),(0,10)] (boolAndR (boolAnd40 mBatch16)) (by decide) s24
lemma s175 : SubRefuteFrom 352408917 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(16,5),(5,29),(5,11),(11,14),(8,24),(5,12),(2,28),(0,10)] (boolAndL (boolAnd41 mBatch16)) (by decide) s24
lemma s176 : SubRefuteFrom 620910949 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(5,29),(17,4),(4,28),(11,2),(10,14),(2,26),(5,0),(4,12),(2,6),(0,24)] (boolAndR (boolAnd41 mBatch16)) (by decide) s24
lemma s177 : SubRefuteFrom 494260224 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 889195893) (A' := INP_ALL) [(27,11),(27,10),(11,29),(10,28),(8,24),(6,26),(0,2),(11,22),(10,21),(8,20),(6,18),(5,16),(4,15),(2,14),(0,12)] (boolAndL (boolAnd42 mBatch16)) (by decide) s24
lemma s178 : SubRefuteFrom 1039654781 INP_ALL 10 := by
  apply prove_submatA c178 (bc s165 (bc s168 (bc s169 (bc s170 (bc s172 (bc s173 (bc s41 (bc s174 (bc s175 (bc s176 (bc s177 (bc s26 (bc s5 (bc s27 ball_nil))))))))))))))
  rw [rEq178]
  exact o178
lemma s179 : SubRefuteFrom 66537656189 INP_ALL 10 := mapBound (k := 10) (k' := 10) (M' := 1039654781) (A' := INP_ALL) [(17,35),(16,34),(15,33),(14,32),(12,30)] (boolAndR (boolAnd42 mBatch16)) (by decide) s178
lemma s180 : SubRefuteFrom 453097152 INP_ALL 6 := mapBound (k := 6) (k' := 6) (M' := 251659215) (A' := INP_ALL) [(6,28),(8,0),(1,2),(0,24),(9,27),(8,16),(7,25),(6,26),(3,15),(2,13),(1,12),(0,10)] (boolAndL (boolAnd43 mBatch16)) (by decide) s84
lemma tM2015 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := projectionRoot (D := 57797512565) (k := 9) (lanes := LM2015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s8 ball_nil)
lemma tM2031 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := projectionRoot (D := 766774080) (k := 8) (lanes := LM2031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch16)) s14) ball_nil)
lemma tM2039 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := projectionRoot (D := 903089525) (k := 9) (lanes := LM2039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s15 ball_nil)
lemma tM2043 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := projectionRoot (D := 889412981) (k := 9) (lanes := LM2043) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s16 ball_nil)
lemma tM2045 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := projectionRoot (D := 889412981) (k := 9) (lanes := LM2045) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch17)) s29) ball_nil)
lemma tM2046 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := projectionRoot (D := 11799405) (k := 8) (lanes := LM2046) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch17)) s13) ball_nil)
lemma tM2047 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := prove_rootFreeExact cM2047 (bc s30 (bc s33 (bc s34 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s64)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s98)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s99)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s89)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s42)) ball_nil)))))))) oM2047
lemma tM3039 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := projectionRoot (D := 62174531136) (k := 9) (lanes := LM3039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s102 ball_nil)
lemma tM3055 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := projectionRoot (D := 971247168) (k := 8) (lanes := LM3055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch17)) s107) ball_nil)
lemma tM3063 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := projectionRoot (D := 971247168) (k := 8) (lanes := LM3063) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch17)) s107) ball_nil)
lemma tM3067 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := projectionRoot (D := 971480640) (k := 9) (lanes := LM3067) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s108 ball_nil)
lemma tM3069 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := projectionRoot (D := 971247168) (k := 8) (lanes := LM3069) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch17)) s107) ball_nil)
lemma tM3070 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := projectionRoot (D := 889412981) (k := 9) (lanes := LM3070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s109 ball_nil)
lemma tM3071 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := projectionRoot (D := 971247168) (k := 8) (lanes := LM3071) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s107 ball_nil)
lemma tM3551 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := projectionRoot (D := 31632654365) (k := 9) (lanes := LM3551) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s110 ball_nil)
lemma tM3567 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := projectionRoot (D := 766774080) (k := 8) (lanes := LM3567) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch17)) s14) ball_nil)
lemma tM3575 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := projectionRoot (D := 494143325) (k := 9) (lanes := LM3575) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch17)) s111) ball_nil)
lemma tM3579 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := projectionRoot (D := 494260253) (k := 9) (lanes := LM3579) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s7 ball_nil)
lemma tM3581 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := projectionRoot (D := 494143325) (k := 9) (lanes := LM3581) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s112 ball_nil)
lemma tM3582 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := projectionRoot (D := 11799405) (k := 8) (lanes := LM3582) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch17)) s13) ball_nil)
lemma tM3583 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := prove_rootFreeExact cM3583 (bc s3 (bc s32 (bc s113 (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s64)) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s97)) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s86)) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s114)) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s42)) ball_nil)))))))) oM3583
lemma tM3807 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := projectionRoot (D := 48330181485) (k := 9) (lanes := LM3807) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s115 ball_nil)
lemma tM3823 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := projectionRoot (D := 766774080) (k := 8) (lanes := LM3823) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch18)) s14) ball_nil)
lemma tM3831 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := projectionRoot (D := 11799405) (k := 8) (lanes := LM3831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch18)) s106) ball_nil)
lemma tM3835 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := projectionRoot (D := 11983725) (k := 9) (lanes := LM3835) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s116 ball_nil)
lemma tM3837 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := projectionRoot (D := 11799405) (k := 8) (lanes := LM3837) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch18)) s106) ball_nil)
lemma tM3838 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := projectionRoot (D := 11799405) (k := 8) (lanes := LM3838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch18)) s13) ball_nil)
lemma tM3839 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := projectionRoot (D := 11799405) (k := 8) (lanes := LM3839) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s106 ball_nil)
lemma tM3935 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := projectionRoot (D := 25081937943) (k := 8) (lanes := LM3935) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s122 ball_nil)
lemma tM3951 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := projectionRoot (D := 654473664) (k := 8) (lanes := LM3951) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s123 ball_nil)
lemma tM3959 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := projectionRoot (D := 391905303) (k := 8) (lanes := LM3959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s124 ball_nil)
lemma tM3963 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := prove_rootFreeExact cM3963 (bc (subRefuteFrom_of_full 3963 (subRefute_of_all s64)) (bc (subRefuteFrom_of_full 3963 (subRefute_of_all s133)) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch18)) s136) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch18)) s137) (bc (subRefuteFrom_of_full 3963 (subRefute_of_all s138)) ball_nil))))) oM3963
lemma tM3965 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := projectionRoot (D := 385877463) (k := 8) (lanes := LM3965) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s139 ball_nil)
lemma tM3966 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := projectionRoot (D := 12061614) (k := 8) (lanes := LM3966) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s140 ball_nil)
lemma tM3967 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := prove_rootFreeExact cM3967 (bc s143 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s99)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s86)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s64)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s127)) (bc s145 (bc s146 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s71)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s147)) ball_nil))))))))) oM3967
lemma tM3999 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := projectionRoot (D := 57797512565) (k := 9) (lanes := LM3999) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s148 ball_nil)
lemma tM4015 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := projectionRoot (D := 766774080) (k := 8) (lanes := LM4015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch18)) s14) ball_nil)
lemma tM4023 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := projectionRoot (D := 494143325) (k := 9) (lanes := LM4023) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch18)) s111) ball_nil)
lemma tM4027 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := projectionRoot (D := 889412981) (k := 9) (lanes := LM4027) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAnd40 mBatch19) s149) ball_nil)
lemma tM4029 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := projectionRoot (D := 889412981) (k := 9) (lanes := LM4029) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAnd41 mBatch19) s29) ball_nil)
lemma tM4030 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := projectionRoot (D := 11799405) (k := 8) (lanes := LM4030) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAnd42 mBatch19) s13) ball_nil)
lemma tM4031 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := projectionRoot (D := 889412981) (k := 9) (lanes := LM4031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s149 ball_nil)
lemma tM4063 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := prove_rootFreeExactStep1 (k := 10) cM4063 (bc s150 (bc s156 (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s64)) (bc s158 (bc s160 (bc s161 (bc s155 (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s162)) ball_nil)))))))) (boolAndL (boolAnd43 mBatch19)) oM4063
lemma tM4079 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := projectionRoot (D := 766774080) (k := 8) (lanes := LM4079) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s14 ball_nil)
lemma tM4087 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := projectionRoot (D := 494143325) (k := 9) (lanes := LM4087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s111 ball_nil)
lemma tM4091 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := prove_rootFreeExact cM4091 (bc s2 (bc s163 (bc s135 (bc s164 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s133)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s64)) (bc s136 (bc s137 ball_nil)))))))) oM4091
lemma tM4093 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := projectionRoot (D := 889412981) (k := 9) (lanes := LM4093) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s29 ball_nil)
lemma tM4094 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := projectionRoot (D := 11799405) (k := 8) (lanes := LM4094) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s13 ball_nil)
lemma tM4095 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := prove_rootFreeExactStep1 (k := 10) cM4095 (bc s147 (bc s86 (bc s127 (bc s138 (bc s179 (bc s64 (bc s71 (bc s99 (bc s180 (bc s42 (bc s177 (bc s173 (bc s25 (bc s39 ball_nil)))))))))))))) (boolAndR (boolAnd43 mBatch19)) oM4095
abbrev allMasks : List ℕ := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev allRootW : List W := mkInpwA 68719476735 3593214148 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 3593214148 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RootFree 68719476735 (inpA m) 13 (inpA m)) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 68719476735 3593214148 65126262587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute : SubRefute 68719476735 13 := fullRefute (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2015 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2031 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2039 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2043 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2045 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2046 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2047 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3039 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3055 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3063 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3067 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3069 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3070 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3071 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3551 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3567 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3575 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3579 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3581 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3582 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3583 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3807 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3823 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3831 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3835 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3837 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3838 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3839 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3935 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3951 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3959 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3963 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3965 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3966 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3967 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3999 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4015 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4023 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4027 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4029 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4030 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4031 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4063 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4079 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4087 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4091 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4093 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4094 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3593214148 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (3593214148 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124731__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [13, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [3, 22]⟩, ⟨.or, [8, 23]⟩, ⟨.and, [19, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124731__k14_aux

namespace PEqualNP.Outside.V_meta_124731__k14

open PEqualNP.Outside.V_meta_124731__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem methodDonorExact : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3593214148 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3593214148 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel

def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [13, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [3, 22]⟩, ⟨.or, [8, 23]⟩, ⟨.and, [19, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_124731__k14

theorem PEqualNP.Outside.V_meta_124731__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3593214148 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3593214148 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124731__k14.methodWitness, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.V_meta_124731__k14.methodWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
    all_goals rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro C hf hb _ hr
    exact PEqualNP.Outside.V_meta_124731__k14.methodDonorExact.2 C hf hb hr
