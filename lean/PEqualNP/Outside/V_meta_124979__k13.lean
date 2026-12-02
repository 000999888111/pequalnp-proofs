import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124979__k13_aux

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

theorem sbn {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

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

def guardB : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * guardB L

def initB (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * initB K rest

lemma packedGuard_lt (L : ℕ) : guardB L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold guardB; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (guardB L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold guardB
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * guardB L) / 64 = guardB L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& guardB L = guardB L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [guardB]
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
    unfold guardB
    have hm : (32 + 64 * guardB L) % 64 = 32 := by omega
    have hd : (32 + 64 * guardB L) / 64 = guardB L := by omega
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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    initB K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (initB K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [initB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold initB
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * initB K rest) / 64 = initB K rest := by omega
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

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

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

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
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
  unfold bOne kidsBOne rOfW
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
    pz &&& guardB lanes.length = guardB lanes.length := by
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
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2) ⟨ls, pz, ws⟩,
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
    let gd := guardB lanes.length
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
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (guardB lanes.length) k ls pz ws = true := by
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
        change stepF M target (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (guardB lanes.length) (k + 2)) ⟨ls, pz, ws⟩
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
def tableT : ℕ := 9562382057

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubLB (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (tableT &&& M) k (avM M)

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
  Nat.beq target (Nat.land tableT M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (guardB lanes.length) &&
  Nat.beq binit (initB K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land tableT p.1) 0 && !Nat.beq (Nat.land tableT p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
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

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubLB p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubLB M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = tableT &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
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
  have hsub_bi := laneVal_sub_packed lanes.length (initB K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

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
    (ht0 : tableT ≠ 0) (ht1 : tableT ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = tableT →
      build (bopM CELL_FULL) (uopM CELL_FULL) tableT gs.length av := by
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
lemma hTARGET_proper : tableT ≠ 0 ∧ tableT ≠ CELL_FULL ∧ tableT &&& CELL_FULL = tableT := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (9562382057 : ℕ).testBit (6 * p.1.val + p.2.val))) = tableT := by decide +kernel

def runNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)

theorem prove_node {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubLB p.1 (p.2 - 1))
    (h : runNode M target ngoal m60 guard binit K lanes = true) : SubLB M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2

end CircP
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core {K : Nat} (main_refute : SubLB CELL_FULL K) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ K)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (9562382057 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hfin : beh (stepAll C.gates X_FULL) C.output = tableT := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

theorem lower {K : Nat} (h : SubLB CELL_FULL K) (C : Circuit) (hf : FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) => (9562382057 : ℕ).testBit (6 * u.val + v.val)) C) : K+1 ≤ C.size := by
  by_contra! hlt
  exact refute_core h C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux
namespace Reduced
abbrev Cfg := Nat × Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)
def cfg (m k f g b : Nat) (ls : List (Nat × Nat)) : Cfg :=
  (m,tableT &&& m,m ^^^ (tableT &&& m),f,g,b,k,ls)
def ftest (p : Cfg) (k : Nat) (s : St) : Bool :=
  let (m,t,n,f,g,_,_,_) := p
  !noptF m t n f g k s.ls s.pz s.ws
abbrev A (p : Cfg) (k : Nat) (L : List St) := L.all (ftest p k) = true
abbrev B (p : Cfg) (k : Nat) (L : List St) (i n : Nat) := A p k ((L.drop i).take n)
abbrev D (p : Cfg) (k : Nat) (L : List St) (i : Nat) := A p k (L.drop i)
def root (p : Cfg) : List St :=
  let (m,t,_,f,g,b,k,ls) := p
  ((mkInpw m t ls).sublists.filter (okRoot f g b k)).map fun ws => ⟨0,b-sumC ws,ws⟩
def nx (p : Cfg) (k : Nat) (L : List St) (i : Nat) : List St :=
  let (m,_,_,f,g,_,_,_) := p
  ((L.drop i).take 1).flatMap (kidsL m f g k)
abbrev valid (p : Cfg) : Prop :=
  let (m,t,n,f,g,b,k,ls) := p
  runNode m t n f g b k ls = true

theorem lc {m k : Nat} {xs : List (Nat × Nat)} (h : SubLB m k)
    (tail : ∀ p ∈ xs, SubLB p.1 (p.2-1)) : ∀ p ∈ (m,k+1)::xs, SubLB p.1 (p.2-1) :=
  ball_cons (by simpa using h) tail
theorem start (p : Cfg) {k : Nat} {L : List St} (h : D p k L 0) : A p k L := h

theorem jb {p : Cfg} {k : Nat} {L : List St} {i : Nat} (n : Nat)
    (a : B p k L i n) (b : D p k L (i+n)) : D p k L i := all_next _ _ _ _ a b

theorem branch {p : Cfg} {k : Nat} {L : List St} {i : Nat} (a : A p (k+2) (nx p (k+2) L i))
    (b : ((L.drop i).take 1).all (fun s => !isGoalW p.2.1 s.ws) = true) : B p (k+3) L i 1 := by
  rcases p with ⟨m,t,n,f,g,b0,K,ls⟩
  exact expand_refute m t n f g k _ b a

theorem rootOK {p : Cfg} (a : A p p.2.2.2.2.2.2.1 (root p))
    (b : (let (m,t,n,f,g,b,k,ls) := p; checkNode m t n f g b k ls (mkInpw m t ls)) = true) : valid p := by
  rcases p with ⟨m,t,n,f,g,b0,K,ls⟩
  exact Bool.and_eq_true_iff.mpr ⟨b,a⟩

theorem bound {m k f g b : Nat} {ls : List (Nat × Nat)} (h : valid (cfg m k f g b ls)) (prev : ∀ p ∈ ls, SubLB p.1 (p.2-1)) : SubLB m k :=
  prove_node (target:=tableT &&& m) (ngoal:=m ^^^ (tableT &&& m)) (m60:=f) (guard:=g) (binit:=b) prev h
end Reduced
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux.Reduced

def word (t l h a b : Nat) : W := ⟨t,l,h,l &&& (l ^^^ h),l ^^^ h,a,b,a ||| b⟩
def ww (w : W) := [w.tt,w.lo,w.hi,w.s0,w.s1,w.a,w.b,w.c]
theorem wordInj : Function.Injective ww := by
  rintro ⟨t,l,h,p,q,a,b,c⟩ ⟨u,v,w,x,y,g,z,r⟩ e
  simpa [ww] using e

def ss (s : St) := (s.ls,s.pz,s.ws.map ww)
theorem stInj : Function.Injective ss := by
  rintro ⟨i,j,l⟩ ⟨a,b,q⟩ h
  simp [ss] at h
  obtain ⟨rfl,rfl,h⟩ := h
  obtain rfl := List.map_injective_iff.mpr wordInj h
  rfl

def wires (d : List W) (n : Nat) : Nat → List W
  | 0 => []
  | k+1 => d.getD (n%64) (word 0 0 0 0 0) :: wires d (n/64) k

def state (d : List W) (ps : List Nat) (n : Nat) : St :=
  let idx := n%32
  let isRoot := (n/32)%2
  let l := wires d (n/1024) ((n/64)%16)
  ⟨if isRoot = 1 then 0 else (l.headD (word 0 0 0 0 0)).tt,ps.getD idx 0,l⟩

def children (p : Cfg) (k : Nat) (s : St) : List St :=
  let (m,_,_,f,g,_,_,_) := p
  kidsL m f g k s

theorem jx {p : Cfg} {k : Nat} {L : List St} {i : Nat} (n : Nat) (b : D p k L (i+n))
    (a : B p k L i n := by decide +kernel) : D p k L i := jb n a b

theorem jc {p : Cfg} {k : Nat} {L : List St} {i : Nat} {s : St}
    (h : A p (k+2) (children p (k+2) s))
    (hi : ((L.drop i).take 1).map ss = [ss s] := by decide +kernel)
    (hg : isGoalW p.2.1 s.ws = false := by decide +kernel) : B p (k+3) L i 1 := by
  have he : (L.drop i).take 1 = [s] := List.map_injective_iff.mpr stInj hi
  apply branch (p:=p) (k:=k)
  · rcases p with ⟨m,t,n,f,g,b,c,l⟩
    simpa [nx,he,children] using h
  · simp [he,hg]

theorem rootCached {p : Cfg} {xs : List St} (h : A p p.2.2.2.2.2.2.1 xs)
    (same : (root p).map ss = xs.map ss := by decide +kernel)
    (node : (let (m,t,n,f,g,b,k,l) := p; checkNode m t n f g b k l (mkInpw m t l)) = true := by decide +kernel) : valid p := by
  apply rootOK _ node
  rwa [List.map_injective_iff.mpr stInj same]
end PEqualNP.Outside.V_meta_124979__k13_aux.Reduced

namespace PEqualNP.Outside.V_meta_124979__k13_aux.Bank
def avM (stock : List ℕ) (M : ℕ) : Finset ℕ := (stock.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubLB (stock : List ℕ) (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (tableT &&& M) k (avM stock M)

def mkInpw (stock : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (stock.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land tableT M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (guardB lanes.length) &&
  Nat.beq binit (initB K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land tableT p.1) 0 && !Nat.beq (Nat.land tableT p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  stock.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (stock.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_submat {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubLB stock p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubLB stock M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = tableT &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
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
  have hsub_bi := laneVal_sub_packed lanes.length (initB K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def runNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw stock M target lanes
  checkNode stock M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)

theorem prove_node {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubLB stock p.1 (p.2 - 1))
    (h : runNode stock M target ngoal m60 guard binit K lanes = true) : SubLB stock M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2

end PEqualNP.Outside.V_meta_124979__k13_aux.Bank

namespace PEqualNP.Outside.V_meta_124979__k13_aux
namespace Supports

structure Claim where
  mask : Nat
  stock : List Nat
  budget : Nat
  deriving Inhabited

def Valid (c : Claim) : Prop := Bank.SubLB c.stock c.mask c.budget

def compatible (c : Claim) (w : Nat) := inAvailM c.mask (Bank.avM c.stock c.mask) (w &&& c.mask)
instance (c : Claim) (w : Nat) : Decidable (compatible c w) := by unfold compatible inAvailM; infer_instance

def fits (M T K : Nat) (ws : List Nat) (c : Claim) : Bool := decide (
  c.mask &&& M = c.mask ∧ T &&& c.mask = tableT &&& c.mask ∧
  T &&& c.mask ≠ 0 ∧ T &&& c.mask ≠ c.mask ∧
  (∀ w ∈ ws, compatible c w) ∧ K ≤ c.budget + (ws.toFinset.filter (isFlatOn c.mask · = true)).card)

theorem denied {M T K : Nat} {ws : List Nat} {c : Claim} (ok : fits M T K ws c = true)
    (valid : Valid c) {zs : List Nat} (len : zs.length ≤ K)
    (tr : liveTrace (bopM M) (uopM M) T zs ws.toFinset) : False := by
  have ⟨sm,eq,p0,p1,co,sz⟩ := of_decide_eq_true ok
  obtain ⟨n,hn,bu⟩ := liveTrace_proj_submat sm p0 p1 zs _ (Bank.avM c.stock c.mask) tr
    (fun w hw => co _ (List.mem_toFinset.mp hw))
  rw [eq] at bu
  exact valid (build_mono bu (by omega))

end Supports
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux
theorem semanticRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubLB p.1 (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List Nat,
      (l.map W.tt).Nodup → (∀ w ∈ l, WWF M (mkPairs M target (List.range NM)) lanes w) →
      LaneInv avM lanes K (binit - sumC l) l →
      livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset → zs.length ≤ K → False) :
    SubLB M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = tableT &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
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
  have hsub_bi := laneVal_sub_packed lanes.length (initB K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact hRoots l hl_root zs hl_nd hwf_l hinv_l hpor' hzs_le
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux
namespace FrontPlan
structure Chart where
  m : Nat
  mask : Nat
  guard : Nat
  init : Nat
  lanes : List (Nat × Nat)

def tgt (c : Chart) := tableT &&& c.m
def prs (c : Chart) := mkPairs c.m (tgt c) (List.range NM)
structure Good (c : Chart) : Prop where
  nonzero : tgt c ≠ 0
  nonfull : tgt c ≠ c.m
  f : c.mask = 2 ^ (prs c).length - 1
  g : c.guard = guardB c.lanes.length
  ls : ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tgt c &&& p.1) (p.2 - 1) (avM p.1)

def Alive (c : Chart) (k : Nat) (s : St) : Prop := (s.ws.map W.tt).Nodup ∧ (∀ w ∈ s.ws, WWF c.m (prs c) c.lanes w) ∧ LaneInv avM c.lanes k s.pz s.ws ∧ ∃ zs : List Nat, livePor (bopM c.m) (uopM c.m) (tgt c) s.ls zs (s.ws.map W.tt).toFinset ∧ zs.length ≤ k

def common (m k : Nat) (ws : List Nat) : Bool :=
  let t := tableT &&& m
  let f := 2 ^ (mkPairs m t (List.range NM)).length - 1
  Bank.runNode ws m t (m ^^^ t) f 0 0 k []

def probe (c : Chart) (k m : Nat) (ws : List Nat) :=
  let leaves := (ws.filter (isFlatOn m)).length
  Nat.beq (Nat.land m c.m) m && !(Nat.beq (Nat.land (tgt c) m) 0) && !(Nat.beq (Nat.land (tgt c) m) m) && common m (k-leaves) ws

theorem probe_sound {c : Chart} {k m : Nat} {s : St} (h : probe c k m (s.ws.map W.tt) = true) : ¬ Alive c k s := by
  rintro ⟨nd,_,_,zs,tr,le⟩
  simp only [probe,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq] at h
  obtain ⟨⟨⟨sub,z⟩,u⟩,hc⟩ := h
  have np : tgt c &&& m ≠ 0 := fun q => by simp [q] at z
  have nf : tgt c &&& m ≠ m := fun q => by simp [q] at u
  let ws := s.ws.map W.tt
  have av : ∀ w ∈ ws.toFinset, inAvailM m (Bank.avM ws m) (w &&& m) := by
    intro w hw
    by_cases a : w &&& m = 0
    · exact Or.inl a
    by_cases b : w &&& m = m
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩),a,b⟩))
  obtain ⟨j,sz,b⟩ := liveTrace_proj_submat sub np nf zs _ _ (livePor_to_trace tr) av
  have ef : (ws.toFinset.filter (fun w => isFlatOn m w = true)) = (ws.filter (isFlatOn m)).toFinset := by ext; simp
  rw [ef,List.toFinset_card_of_nodup (nd.filter _)] at sz
  have te : tgt c &&& m = tableT &&& m := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m m,sub]
  rw [te] at b
  exact Bank.prove_node sbn hc (build_mono b (by omega))

inductive Plan where
  | endp
  | cut (m : Nat)
  | known (p : Supports.Claim) (proof : Supports.Valid p)
  | split (ls : List Plan)

def fact (m k : Nat) (ws : List Nat) (h : common m k ws = true := by decide +kernel) : Plan :=
  .known ⟨m,ws,k⟩ (Bank.prove_node sbn h)

def both {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => f x y && both f xs ys
  | _, _ => false

theorem both_ok {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β} (h : both f xs ys = true) : ∀ y ∈ ys, ∃ x ∈ xs, f x y = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [both]
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨a,by simp,ab⟩
      · obtain ⟨x,hx,v⟩ := ih tail y mem; exact ⟨x,List.mem_cons_of_mem _ hx,v⟩

def leaf (c : Chart) (k : Nat) (s : St) := !noptF c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard k s.ls s.pz s.ws
def eval (c : Chart) : Nat → Plan → St → Bool
  | k, .endp, s => leaf c k s
  | k, .cut m, s => probe c k m (s.ws.map W.tt)
  | k, .known p _, s => Supports.fits c.m (tgt c) k (s.ws.map W.tt) p
  | n+3, .split xs, s => !isGoalW (tgt c) s.ws && both (eval c (n+2)) xs (kidsL c.m c.mask c.guard (n+2) s)
  | _, .split _, _ => false

theorem sound {c : Chart} (g : Good c) : ∀ (k : Nat) (x : Plan) (s : St), eval c k x s = true → ¬ Alive c k s := by
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x s h al
    obtain ⟨nd,wf,inv,zs,tr,le⟩ := al
    cases x with
    | endp =>
      simp only [eval,leaf] at h
      rw [g.f,g.g,noptF_complete g.nonzero g.nonfull hp g.ls k s.ls s.pz zs s.ws nd wf inv tr le] at h
      contradiction
    | cut m =>
      simp only [eval] at h
      exact probe_sound (s:=s) h ⟨nd,wf,inv,zs,tr,le⟩
    | known p hP =>
      simp only [eval] at h
      exact Supports.denied h hP le (livePor_to_trace tr)
    | split xs =>
      cases k with
      | zero => contradiction
      | succ k => cases k with
        | zero => contradiction
        | succ k => cases k with
          | zero => contradiction
          | succ n =>
            obtain ⟨ng,ok⟩ := Bool.and_eq_true_iff.mp h
            have notg : s.ws.map W.tt ≠ [tgt c] := by
              intro one; simp [isGoalW_eq,one] at ng
            obtain ⟨child,hch,zs',le',nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
            rw [←g.g,←g.f] at hch
            obtain ⟨p,_,cert⟩ := both_ok ok child hch
            exact ih (n+2) (by omega) p child cert ⟨nd',wf',inv',zs',tr',le'⟩

def initial (c : Chart) (k : Nat) := ((mkInpw c.m (tgt c) c.lanes).sublists.filter (okRoot c.mask c.guard c.init k)).map fun l => (⟨0,c.init - sumC l,l⟩ : St)

theorem closeNode {c : Chart} {k : Nat} (prev : ∀ p ∈ c.lanes, SubLB p.1 (p.2-1))
    (hc : checkNode c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (mkInpw c.m (tgt c) c.lanes) = true)
    (ds : ∀ s ∈ initial c k, ¬ Alive c k s) : SubLB c.m k := by
  apply semanticRoots hc prev
  intro l mem zs nd wf inv tr le
  exact ds ⟨0,c.init - sumC l,l⟩ (List.mem_map.mpr ⟨l,mem,rfl⟩) ⟨nd,wf,inv,zs,tr,le⟩

theorem good {c : Chart} (prev : ∀ p ∈ c.lanes, SubLB p.1 (p.2-1))
    (a : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = guardB c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true) : Good c := by
  obtain ⟨z,u,m,g,ps⟩ := of_decide_eq_true a
  refine ⟨z,u,m,g,?_⟩
  intro p hp
  obtain ⟨sub,zn,un,le⟩ := ps p hp
  have eq : tgt c &&& p.1 = tableT &&& p.1 := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m p.1,sub]
  exact ⟨sub,zn,un,le,eq ▸ prev _ hp⟩
end FrontPlan
end PEqualNP.Outside.V_meta_124979__k13_aux

namespace PEqualNP.Outside.V_meta_124979__k13_aux.FrontPlan
abbrev Safe (c : Chart) (k : Nat) (s : St) := Good c → ¬ Alive c k s
abbrev SafeList (c : Chart) (k : Nat) (l : List St) := ∀ s ∈ l, Safe c k s

theorem chain {c : Chart} {k : Nat} {l : List St} {i : Nat} (n : Nat)
    (a : SafeList c k ((l.drop i).take n)) (b : SafeList c k (l.drop (i+n))) : SafeList c k (l.drop i) := by
  intro s hs; rw [← List.take_append_drop n (l.drop i),List.mem_append] at hs
  rcases hs with h | h
  · exact a s h
  · exact b s (by simpa [List.drop_drop] using h)

theorem group {c : Chart} {k : Nat} {l : List St} {i : Nat} (xs : List Plan) (b : SafeList c k (l.drop (i+xs.length)))
    (ok : both (eval c k) xs ((l.drop i).take xs.length) = true := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain xs.length _ b
  intro s hs g
  obtain ⟨p,_,h⟩ := both_ok ok s hs
  exact sound g k p s h

theorem one {c : Chart} {k : Nat} {l : List St} {i : Nat} {s : St} (h : Safe c k s) (b : SafeList c k (l.drop (i+1)))
    (eq : ((l.drop i).take 1).map Reduced.ss = [Reduced.ss s] := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain 1 _ b
  have eql : (l.drop i).take 1 = [s] := List.map_injective_iff.mpr Reduced.stInj eq
  simpa [SafeList,eql] using h

theorem done {c : Chart} {k : Nat} {l : List St} {i : Nat}
    (e : (l.drop i).isEmpty = true := by decide +kernel) : SafeList c k (l.drop i) := by
  simpa [SafeList,List.isEmpty_iff.mp e]

def childList (c : Chart) (n : Nat) (s : St) := kidsL c.m c.mask c.guard n s

theorem childSafe {c : Chart} {n : Nat} {s : St} (a : SafeList c (n+2) (childList c (n+2) s))
    (ng : isGoalW (tgt c) s.ws = false := by decide +kernel) : Safe c (n+3) s := by
  rintro g ⟨nd,wf,inv,zs,tr,le⟩
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  have notg : s.ws.map W.tt ≠ [tgt c] := by intro one; simp [isGoalW_eq,one] at ng
  obtain ⟨child,hch,zz,cz,nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
  rw [←g.g,←g.f] at hch
  exact a child hch g ⟨nd',wf',inv',zz,tr',cz⟩

theorem rootsBound {c : Chart} {k : Nat} {rr : List St}
    (a : SafeList c k rr) (prev : ∀ p ∈ c.lanes, SubLB p.1 (p.2-1))
    (eq : (initial c k).map Reduced.ss = rr.map Reduced.ss := by decide +kernel)
    (hc : checkNode c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (mkInpw c.m (tgt c) c.lanes) = true := by decide +kernel)
    (gg : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = guardB c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true := by decide +kernel) : SubLB c.m k := by
  apply closeNode prev hc
  intro s hs
  rw [List.map_injective_iff.mpr Reduced.stInj eq] at hs
  exact a s hs (good prev gg)
end PEqualNP.Outside.V_meta_124979__k13_aux.FrontPlan

namespace PEqualNP.Outside.V_meta_124979__k13_aux.FrontMap

def route (n : Nat) : List (Nat × Nat) := (List.range 36).map fun i => ((n >>> (6*i)) % 64,0)
def pull (m n x : Nat) := loOf (route n) x &&& m
lemma sub (m n x : Nat) : pull m n x &&& m = pull m n x := by simp [pull]
lemma andMap (m n a b : Nat) : pull m n (a &&& b) = pull m n a &&& pull m n b := by unfold pull; rw [loOf_and]; apply restrict_and
lemma orMap (m n a b : Nat) : pull m n (a ||| b) = pull m n a ||| pull m n b := by unfold pull; rw [loOf_or]; apply restrict_or
lemma xorMap (m n a b : Nat) : pull m n (a ^^^ b) = pull m n a ^^^ pull m n b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [pull,Nat.testBit_land,Nat.testBit_xor,testBit_loOf]
  split_ifs <;> cases m.testBit i <;> simp [Nat.testBit_xor]

theorem carry {m M n t k : Nat} {bank av : Finset Nat} (hm : pull m n M = m)
    (t0 : pull m n t ≠ 0) (t1 : pull m n t ≠ m) (run : build (bopM M) (uopM M) t k bank)
    (ini : ∀ w ∈ bank, inAvailM m av (pull m n w)) : build (bopM m) (uopM m) (pull m n t) k av := by
  induction k generalizing bank av with
  | zero => rcases ini t run with z | u | mem; exact (t0 z).elim; exact (t1 u).elim; exact mem
  | succ k ih =>
    rcases run with run | ⟨a,ha,b,hb,_,z,hz,run⟩ | ⟨a,ha,z,hz,run⟩
    · exact Or.inl (ih run ini)
    · let f := pull m n
      have next : inAvailM m av (f z) ∨ ∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ f z ∈ bopM m a' b' := by
        by_cases z0 : f z = 0
        · exact Or.inl (Or.inl z0)
        by_cases z1 : f z = m
        · exact Or.inl (Or.inr (Or.inl z1))
        have image : f z ∈ bopM m (f a) (f b) := by
          apply Finset.mem_filter.mpr; refine ⟨?_,z0,z1⟩
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | h
          · exact Finset.mem_insert.mpr (Or.inl (andMap m n a b))
          · obtain rfl := Finset.mem_singleton.mp h; simp [f,orMap]
        have aug := restrict_step_bop (M:=m) (M':=m) (a:=pull m n a) (b:=pull m n b) (z:=pull m n z) av (by simpa only [sub] using ini a ha) (by simpa only [sub] using ini b hb) image
        simpa only [f,sub] using aug
      rcases next with got | ⟨a',ha',b',hb',ne,op⟩
      · apply Or.inl (ih run ?_); intro w hw; rcases Finset.mem_insert.mp hw with rfl | h; exact got; exact ini w h
      · refine Or.inr (Or.inl ⟨a',ha',b',hb',ne,f z,op,ih run ?_⟩)
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rcases ini w h with z | m | mem; exact Or.inl z; exact Or.inr (Or.inl m); exact Or.inr (Or.inr (Finset.mem_insert_of_mem mem))
    · let f := pull m n
      obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      have eq : f (M ^^^ a) = m ^^^ f a := by rw [show f (M ^^^ a) = _ from xorMap m n M a,hm]
      have next : inAvailM m av (f (M ^^^ a)) ∨ ∃ a' ∈ av, f (M ^^^ a) ∈ uopM m a' := by
        rw [eq]; rcases ini a ha with z | u | mem
        · exact Or.inl (Or.inr (Or.inl (by simp [f,z])))
        · exact Or.inl (Or.inl (by simp [f,u]))
        · by_cases z : m ^^^ f a = 0
          · exact Or.inl (Or.inl z)
          by_cases u : m ^^^ f a = m
          · exact Or.inl (Or.inr (Or.inl u))
          exact Or.inr ⟨f a,mem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,z,u⟩⟩
      rcases next with got | ⟨a',ha',op⟩
      · apply Or.inl (ih run ?_); intro w hw; rcases Finset.mem_insert.mp hw with rfl | h; exact got; exact ini w h
      · refine Or.inr (Or.inr ⟨a',ha',f (M ^^^ a),op,ih run ?_⟩)
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rcases ini w h with z | m | mem; exact Or.inl z; exact Or.inr (Or.inl m); exact Or.inr (Or.inr (Finset.mem_insert_of_mem mem))

def relates (m M n : Nat) (ws xs : List Nat) : Bool :=
  let t := tableT &&& m
  Nat.beq (pull m n M) m && Nat.beq (pull m n (tableT &&& M)) t && !Nat.beq t 0 && !Nat.beq t m &&
    ws.all fun w => let u := pull m n (w &&& M); Nat.beq u 0 || Nat.beq u m || ((xs.map (· &&& m)).contains u)

theorem transport {m M n k : Nat} {ws xs : List Nat} (h : relates m M n ws xs = true) : Bank.SubLB xs m k → Bank.SubLB ws M k := by
  intro v b
  simp only [relates,Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hm,ht⟩,nz⟩,nf⟩,ok⟩ := h
  have z : tableT &&& m ≠ 0 := by intro e; simp [e] at nz
  have u : tableT &&& m ≠ m := by intro e; simp [e] at nf
  apply v; rw [←ht]
  apply carry hm (ht ▸ z) (ht ▸ u) b
  intro w hw; obtain ⟨mem,_⟩ := Finset.mem_filter.mp hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  rcases ok _ ha with (zz | uu) | vv
  · exact Or.inl zz
  · exact Or.inr (Or.inl uu)
  · by_cases zz : pull m n (a &&& M) = 0
    · exact Or.inl zz
    by_cases uu : pull m n (a &&& M) = m
    · exact Or.inr (Or.inl uu)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr vv,zz,uu⟩))

theorem move {m M k : Nat} (n : Nat) (b : SubLB m k) (h : relates m M n INP_ALL INP_ALL = true := by decide +kernel) : SubLB M k := transport h b

theorem atom (m k : Nat) (xs : List Nat) (h : FrontPlan.common m k xs = true := by decide +kernel) : Bank.SubLB xs m k := Bank.prove_node sbn h
def home {m k : Nat} {xs : List Nat} (v : Bank.SubLB xs m k) : FrontPlan.Plan := .known ⟨m,xs,k⟩ v
def reuse {m k : Nat} {xs : List Nat} (M n : Nat) (ws : List Nat) (v : Bank.SubLB xs m k)
    (h : relates m M n ws xs = true := by decide +kernel) : FrontPlan.Plan := .known ⟨M,ws,k⟩ (transport h v)
end PEqualNP.Outside.V_meta_124979__k13_aux.FrontMap

namespace PEqualNP.Outside.V_meta_124979__k13_aux
open Reduced FrontPlan
abbrev Z := Plan.endp
abbrev Br := Plan.split
theorem fM0 : Bank.SubLB [217088,67125248,268500992] 889409536 4 := FrontMap.atom 889409536 4 [217088,67125248,268500992]
theorem fM1 : Bank.SubLB [2496,1048832,1573248] 10226112 5 := FrontMap.atom 10226112 5 [2496,1048832,1573248]
theorem fM2 : Bank.SubLB [12,49152,524288,1064964] 12369932 5 := FrontMap.atom 12369932 5 [12,49152,524288,1064964]
theorem fM3 : Bank.SubLB [184320,8589967368,44023414784,44023582760] 44023599148 6 := FrontMap.atom 44023599148 6 [184320,8589967368,44023414784,44023582760]
theorem fM4 : Bank.SubLB [16640,180224,8589967872,42949672960] 42949856000 6 := FrontMap.atom 42949856000 6 [16640,180224,8589967872,42949672960]
theorem fM5 : Bank.SubLB [21,67194884,268501008,352321536] 352407573 5 := FrontMap.atom 352407573 5 [21,67194884,268501008,352321536]
theorem fM6 : Bank.SubLB [184320,8724185088,14025768960,14160019456] 14697025536 5 := FrontMap.atom 14697025536 5 [184320,8724185088,14025768960,14160019456]
theorem fM7 : Bank.SubLB [44,16388,8589967368,42949672960] 42949853228 6 := FrontMap.atom 42949853228 6 [44,16388,8589967368,42949672960]
theorem fM8 : Bank.SubLB [143360,532608,1048832,10223616] 10369472 5 := FrontMap.atom 10369472 5 [143360,532608,1048832,10223616]
theorem fM9 : Bank.SubLB [176128,2147491840,37581107200] 46171077184 5 := FrontMap.atom 46171077184 5 [176128,2147491840,37581107200]
theorem fM10 : Bank.SubLB [55,1048580,4194320,4718610] 5767223 5 := FrontMap.atom 5767223 5 [55,1048580,4194320,4718610]
theorem fM11 : Bank.SubLB [384,532608,1106176,2129920] 3727744 5 := FrontMap.atom 3727744 5 [384,532608,1106176,2129920]
theorem fM12 : Bank.SubLB [233472,134250504,134250553,956366864] 956534841 5 := FrontMap.atom 956534841 5 [233472,134250504,134250553,956366864]
theorem fM13 : Bank.SubLB [39,256,8322,16644,159744] 162279 5 := FrontMap.atom 162279 5 [39,256,8322,16644,159744]
theorem fM14 : Bank.SubLB [8192,65536,258048,4295225344,8589967360] 12885159936 5 := FrontMap.atom 12885159936 5 [8192,65536,258048,4295225344,8589967360]
theorem fM15 : Bank.SubLB [67125248,8724185088,46204461056,46204645376] 46959620096 6 := FrontMap.atom 46959620096 6 [67125248,8724185088,46204461056,46204645376]
theorem fM16 : Bank.SubLB [33554434,268435472,855638016] 855638067 3 := FrontMap.atom 855638067 3 [33554434,268435472,855638016]
theorem fM17 : Bank.SubLB [1408,90112,532610,1065222,5767168] 5858694 6 := FrontMap.atom 5858694 6 [1408,90112,532610,1065222,5767168]
theorem fM18 : Bank.SubLB [217088,67125252,268501008,889409536] 889409589 6 := FrontMap.atom 889409589 6 [217088,67125252,268501008,889409536]
theorem fM19 : Bank.SubLB [249856,8589967368,61203349520,61203365908] 61203533885 6 := FrontMap.atom 61203533885 6 [249856,8589967368,61203349520,61203365908]
theorem fM20 : Bank.SubLB [180224,4294983724,8589967368,34359869472,47244640256] 47244820524 5 := FrontMap.atom 47244820524 5 [180224,4294983724,8589967368,34359869472,47244640256]
theorem fM21 : Bank.SubLB [43,176128,2147491970,8589968072] 46171075307 6 := FrontMap.atom 46171075307 6 [43,176128,2147491970,8589968072]
theorem fM22 : Bank.SubLB [1280,32776,66576,114688] 115996 6 := FrontMap.atom 115996 6 [1280,32776,66576,114688]
theorem fM23 : Bank.SubLB [167936,8589969984] 44023585344 3 := FrontMap.atom 44023585344 3 [167936,8589969984]
theorem fM24 : Bank.SubLB [184320,4362092544,13639925760] 49073541120 5 := FrontMap.atom 49073541120 5 [184320,4362092544,13639925760]
theorem fM25 : Bank.SubLB [28,16384,114688,134250504,268501008] 469876764 5 := FrontMap.atom 469876764 5 [28,16384,114688,134250504,268501008]
theorem fM26 : Bank.SubLB [130,260,1040,32768,36812] 36863 5 := FrontMap.atom 36863 5 [130,260,1040,32768,36812]
theorem fM27 : Bank.SubLB [53,268501008,822083633,889192448] 889409589 5 := FrontMap.atom 889409589 5 [53,268501008,822083633,889192448]
theorem fM28 : Bank.SubLB [118784,8589967872,65498267904,65498334464] 65498373888 6 := FrontMap.atom 65498373888 6 [118784,8589967872,65498267904,65498334464]
theorem fM29 : Bank.SubLB [532608,1065216,10223616,10226112] 10381760 6 := FrontMap.atom 10381760 6 [532608,1065216,10223616,10226112]
theorem fM30 : Bank.SubLB [233472,268501008,8724185145,9546268729] 44979949625 6 := FrontMap.atom 44979949625 6 [233472,268501008,8724185145,9546268729]
theorem fM31 : Bank.SubLB [184320,4362092544,8724185088,13086277632,48318382080] 49056763904 6 := FrontMap.atom 49056763904 6 [184320,4362092544,8724185088,13086277632,48318382080]
theorem fM32 : Bank.SubLB [118784,4294983684,8589967368,65498333204] 65498370109 6 := FrontMap.atom 65498370109 6 [118784,4294983684,8589967368,65498333204]
theorem fM33 : Bank.SubLB [53,4259856,12845105] 14110773 5 := FrontMap.atom 14110773 5 [53,4259856,12845105]
theorem fM34 : Bank.SubLB [10,130,896,33288] 50058 6 := FrontMap.atom 50058 6 [10,130,896,33288]
theorem fM35 : Bank.SubLB [43,176128,2147491970,8589967880,46170898432] 46171077291 7 := FrontMap.atom 46171077291 7 [43,176128,2147491970,8589967880,46170898432]
theorem fM36 : Bank.SubLB [10,896,8322,33288,57344] 58250 6 := FrontMap.atom 58250 6 [10,896,8322,33288,57344]
theorem fM37 : Bank.SubLB [45,184320,11812868,11845644] 11980845 5 := FrontMap.atom 11980845 5 [45,184320,11812868,11845644]
theorem fM38 : Bank.SubLB [233472,9546268680,9546268729,17448370192] 62159818809 6 := FrontMap.atom 62159818809 6 [233472,9546268680,9546268729,17448370192]
theorem fM39 : Bank.SubLB [39,2496,16644,159744,2147491970] 37581126119 6 := FrontMap.atom 37581126119 6 [39,2496,16644,159744,2147491970]
theorem fM40 : Bank.SubLB [176128,8592067264,46173563584] 46182349504 3 := FrontMap.atom 46182349504 3 [176128,8592067264,46173563584]
theorem fM41 : Bank.SubLB [60,16644,36616,66576,118784] 122684 6 := FrontMap.atom 122684 6 [60,16644,36616,66576,118784]
theorem fM42 : Bank.SubLB [184320,4295151620,4295151661,8589967368] 48318566445 5 := FrontMap.atom 48318566445 5 [184320,4295151620,4295151661,8589967368]
theorem fM43 : Bank.SubLB [16640,36672,83200,249856] 253760 5 := FrontMap.atom 253760 5 [16640,36672,83200,249856]
theorem fM44 : Bank.SubLB [3008,16644,24966,33288,192512] 195567 7 := FrontMap.atom 195567 7 [3008,16644,24966,33288,192512]
theorem fM45 : Bank.SubLB [28,16644,33288,67344,114688] 116508 5 := FrontMap.atom 116508 5 [28,16644,33288,67344,114688]
theorem fM46 : Bank.SubLB [217088,1064964,4259856,14110720] 14110773 5 := FrontMap.atom 14110773 5 [217088,1064964,4259856,14110720]
theorem fM47 : Bank.SubLB [32768,524416,1048832,12354048] 12356544 5 := FrontMap.atom 12356544 5 [32768,524416,1048832,12354048]
theorem fM48 : Bank.SubLB [8724185088,17448370176,65565376512,66504884224] 66505134080 6 := FrontMap.atom 66505134080 6 [8724185088,17448370176,65565376512,66504884224]
theorem fM49 : Bank.SubLB [56,233472,8604909576,8605110280,17184129040] 61218459704 6 := FrontMap.atom 61218459704 6 [56,233472,8604909576,8605110280,17184129040]
theorem fM50 : Bank.SubLB [233472,8592064512,17194876928,61203283968] 61218459648 5 := FrontMap.atom 61218459648 5 [233472,8592064512,17194876928,61203283968]
theorem fM51 : Bank.SubLB [16388,16429,184320,8589967368,9663676416] 9663860781 6 := FrontMap.atom 9663860781 6 [16388,16429,184320,8589967368,9663676416]
theorem fM52 : Bank.SubLB [2496,12288,654311424,2181046400,4362088704] 42530257344 6 := FrontMap.atom 42530257344 6 [2496,12288,654311424,2181046400,4362088704]
theorem fM53 : Bank.SubLB [1408,90112,1065220,4260886,5767168] 5858710 6 := FrontMap.atom 5858710 6 [1408,90112,1065220,4260886,5767168]
theorem fM54 : Bank.SubLB [38,159744,2147491970,4294983940,4294986180] 41876093414 6 := FrontMap.atom 41876093414 6 [38,159744,2147491970,4294983940,4294986180]
theorem fM55 : Bank.SubLB [184320,4294983684,4294983725,8589967368] 48318566445 6 := FrontMap.atom 48318566445 6 [184320,4294983684,4294983725,8589967368]
theorem fM56 : Bank.SubLB [167936,4362076416,8724185600,48318550016] 49073527616 6 := FrontMap.atom 49073527616 6 [167936,4362076416,8724185600,48318550016]
theorem fM57 : Bank.SubLB [60,249856,67125252,402751512,1023442952] 1023660092 6 := FrontMap.atom 1023660092 6 [60,249856,67125252,402751512,1023442952]
theorem fM58 : Bank.SubLB [384,5767168,4296016128,6444024192] 23628087680 5 := FrontMap.atom 23628087680 5 [384,5767168,4296016128,6444024192]
theorem fM59 : Bank.SubLB [4,10,12,16] 63 4 := FrontMap.atom 63 4 [4,10,12,16]
theorem fM60 : Bank.SubLB [128,8589967360,17179934720,63350775936] 63351009408 5 := FrontMap.atom 63351009408 5 [128,8589967360,17179934720,63350775936]
theorem fM61 : Bank.SubLB [53,1265668,4259856] 14110773 4 := FrontMap.atom 14110773 4 [53,1265668,4259856]
theorem fM62 : Bank.SubLB [55,524418,1048836,14418960] 14421495 7 := FrontMap.atom 14421495 7 [55,524418,1048836,14418960]
theorem fM63 : Bank.SubLB [192512,33562752,67125504,134251008,788545792] 788724672 7 := FrontMap.atom 788724672 7 [192512,33562752,67125504,134251008,788545792]
theorem fM64 : Bank.SubLB [49152,67125248] 201375744 3 := FrontMap.atom 201375744 3 [49152,67125248]
theorem fM65 : Bank.SubLB [151589,184320,4294983684,8589967368] 48318566445 5 := FrontMap.atom 48318566445 5 [151589,184320,4294983684,8589967368]
theorem fM66 : Bank.SubLB [10223616,10226112,2148008064,4296016128] 41886157248 5 := FrontMap.atom 41886157248 5 [10223616,10226112,2148008064,4296016128]
theorem fM67 : Bank.SubLB [16388,32776,32792,184320] 184381 5 := FrontMap.atom 184381 5 [16388,32776,32792,184320]
theorem fM68 : Bank.SubLB [130,260,32768,36808,36824] 36863 5 := FrontMap.atom 36863 5 [130,260,32768,36808,36824]
theorem fM69 : Bank.SubLB [1408,614528,1065216,5767168] 5858688 5 := FrontMap.atom 5858688 5 [1408,614528,1065216,5767168]
theorem fM70 : Bank.SubLB [245760,67125252,134250557,268501008,1023442952] 1023655997 6 := FrontMap.atom 1023655997 6 [245760,67125252,134250557,268501008,1023442952]
theorem fM71 : Bank.SubLB [8194,16388,32776,192512,192520] 192559 5 := FrontMap.atom 192559 5 [8194,16388,32776,192512,192520]
theorem fM72 : Bank.SubLB [47,1048836,2100168,2624458] 3935215 5 := FrontMap.atom 3935215 5 [47,1048836,2100168,2624458]
theorem fM73 : Bank.SubLB [47,35528,43722,192516] 195311 5 := FrontMap.atom 195311 5 [47,35528,43722,192516]
theorem fM74 : Bank.SubLB [43,167936,2147483650,8589934592,8589967368] 46171066411 5 := FrontMap.atom 46171066411 5 [43,167936,2147483650,8589934592,8589967368]
theorem fM75 : Bank.SubLB [184320,1048576,1064964,11829256] 11980845 5 := FrontMap.atom 11980845 5 [184320,1048576,1064964,11829256]
theorem fM76 : Bank.SubLB [114688,4294983936,4294985472,8589967872] 30064887552 5 := FrontMap.atom 30064887552 5 [114688,4294983936,4294985472,8589967872]
theorem fM77 : Bank.SubLB [4,2496,8322,160004] 162279 5 := FrontMap.atom 162279 5 [4,2496,8322,160004]
theorem fM78 : Bank.SubLB [4294983936,8589970240,48318382080,48318384960] 48318569280 5 := FrontMap.atom 48318569280 5 [4294983936,8589970240,48318382080,48318384960]
theorem fM79 : Bank.SubLB [60,249856,67125252,1023442952,1023508504] 1023660092 6 := FrontMap.atom 1023660092 6 [60,249856,67125252,1023442952,1023508504]
theorem fM80 : Bank.SubLB [47,8322,35528,192516,195276] 195311 5 := FrontMap.atom 195311 5 [47,8322,35528,192516,195276]
theorem fM81 : Bank.SubLB [8320,16640,52160,192512] 195520 5 := FrontMap.atom 195520 5 [8320,16640,52160,192512]
theorem fM82 : Bank.SubLB [184320,1064964,11829256] 11980845 5 := FrontMap.atom 11980845 5 [184320,1064964,11829256]
theorem fM83 : Bank.SubLB [176128,2181046272,37581107200,46170898432] 46892494848 5 := FrontMap.atom 46892494848 5 [176128,2181046272,37581107200,46170898432]
theorem fM84 : Bank.SubLB [57,233472,8604909625,17184129040] 61218459705 6 := FrontMap.atom 61218459705 6 [57,233472,8604909625,17184129040]
theorem fM85 : Bank.SubLB [13,184320,8589967368,12884951052] 13958828045 6 := FrontMap.atom 13958828045 6 [13,184320,8589967368,12884951052]
theorem fM86 : Bank.SubLB [896,8334,16644,33288,57344] 58254 5 := FrontMap.atom 58254 5 [896,8334,16644,33288,57344]
theorem fM87 : Bank.SubLB [8194,159783,192512,1064964] 11989039 6 := FrontMap.atom 11989039 6 [8194,159783,192512,1064964]
theorem fM88 : Bank.SubLB [122880,2155356160,4296032256,8592064512,17184129024] 32220241920 6 := FrontMap.atom 32220241920 6 [122880,2155356160,4296032256,8592064512,17184129024]
theorem fM89 : Bank.SubLB [14,8322,33288,57344] 58254 6 := FrontMap.atom 58254 6 [14,8322,33288,57344]
theorem fM90 : Bank.SubLB [1792,114688,4296032512,8595210752] 30070130432 6 := FrontMap.atom 30070130432 6 [1792,114688,4296032512,8595210752]
theorem fM91 : Bank.SubLB [3008,192512,8589967872,50465882368,50465890688] 50466061248 6 := FrontMap.atom 50466061248 6 [3008,192512,8589967872,50465882368,50465890688]
theorem fM92 : Bank.SubLB [43,2147491842,8589967368,11811160107] 11811336235 6 := FrontMap.atom 11811336235 6 [43,2147491842,8589967368,11811160107]
theorem fM93 : Bank.SubLB [249856,4294983684,8589967405,21474918404] 65498501165 6 := FrontMap.atom 65498501165 6 [249856,4294983684,8589967405,21474918404]
theorem fM94 : Bank.SubLB [896,57344,3670016,8592065024,10738483456] 10741146496 6 := FrontMap.atom 10741146496 6 [896,57344,3670016,8592065024,10738483456]
theorem fM95 : Bank.SubLB [39,2496,8322,16644,160004] 162279 5 := FrontMap.atom 162279 5 [39,2496,8322,16644,160004]
theorem fM96 : Bank.SubLB [55,225280,33562626,67334148,268501008,385875968] 386101303 6 := FrontMap.atom 386101303 6 [55,225280,33562626,67334148,268501008,385875968]
theorem fM97 : Bank.SubLB [57,233472,8589967880,17179938384,61203283968] 61203521145 7 := FrontMap.atom 61203521145 7 [57,233472,8589967880,17179938384,61203283968]
theorem fM98 : Bank.SubLB [61,184320,4295151620,8589967368,25769836568] 65498435645 6 := FrontMap.atom 65498435645 6 [61,184320,4295151620,8589967368,25769836568]
theorem fM99 : Bank.SubLB [53,217088,4259856,13045809] 14110773 5 := FrontMap.atom 14110773 5 [53,217088,4259856,13045809]
theorem fM100 : Bank.SubLB [245760,4294983936,4294987520,8589967872,34359871488,64424509440] 64424759040 6 := FrontMap.atom 64424759040 6 [245760,4294983936,4294987520,8589967872,34359871488,64424509440]
theorem fM101 : Bank.SubLB [3520,33554562,67109124,268436496,922746880] 922750455 6 := FrontMap.atom 922750455 6 [3520,33554562,67109124,268436496,922746880]
theorem fM102 : Bank.SubLB [39,8322,33024,35776,192772] 195559 5 := FrontMap.atom 195559 5 [39,8322,33024,35776,192772]
theorem fM103 : Bank.SubLB [1408,81920,5849088,2148008064,4296032512,17184130048] 23628170624 6 := FrontMap.atom 23628170624 6 [1408,81920,5849088,2148008064,4296032512,17184130048]
theorem fM104 : Bank.SubLB [55,225280,33562626,67125252,922812432] 922972215 6 := FrontMap.atom 922972215 6 [55,225280,33562626,67125252,922812432]
theorem fM105 : Bank.SubLB [122880,33562754,67127172,134251016,268502032,503316480] 503441310 7 := FrontMap.atom 503441310 7 [122880,33562754,67127172,134251016,268502032,503316480]
theorem fM106 : Bank.SubLB [57344,532608,1065856,2130432,3670016] 3728256 5 := FrontMap.atom 3728256 5 [57344,532608,1065856,2130432,3670016]
theorem fM107 : Bank.SubLB [25,233472,17184129040,25776193560,61203283968] 61218459673 7 := FrontMap.atom 61218459673 7 [25,233472,17184129040,25776193560,61203283968]
theorem fM108 : Bank.SubLB [52,212992,67125252,34359738368,34896740384] 35232366644 7 := FrontMap.atom 35232366644 7 [52,212992,67125252,34359738368,34896740384]
theorem fM109 : Bank.SubLB [47,16644,33288,41610,192512] 195567 7 := FrontMap.atom 195567 7 [47,16644,33288,41610,192512]
theorem fM110 : Bank.SubLB [8322,16644,35784,192512] 195567 7 := FrontMap.atom 195567 7 [8322,16644,35784,192512]
theorem fM111 : Bank.SubLB [225280,33562752,67125504,268502016,385875968] 386104768 7 := FrontMap.atom 386104768 7 [225280,33562752,67125504,268502016,385875968]
theorem fM112 : Bank.SubLB [23,1273860,4259856,4792338] 14643223 6 := FrontMap.atom 14643223 6 [23,1273860,4259856,4792338]
theorem fM113 : Bank.SubLB [45,4296200452,12888234828,48320514888] 48330365805 5 := FrontMap.atom 48330365805 5 [45,4296200452,12888234828,48320514888]
theorem fM114 : Bank.SubLB [57,233472,4259856,8604909576,8604909625] 44038590521 6 := FrontMap.atom 44038590521 6 [57,233472,4259856,8604909576,8604909625]
theorem fM115 : Bank.SubLB [46,2147672066,4294983684,8589967368,34359869472,49392123904] 49392312366 6 := FrontMap.atom 49392312366 6 [46,2147672066,4294983684,8589967368,34359869472,49392123904]
theorem fM116 : Bank.SubLB [3520,225280,532608,4260864,5326080] 14646720 7 := FrontMap.atom 14646720 7 [3520,225280,532608,4260864,5326080]
theorem fM117 : Bank.SubLB [1920,122880,67125508,134251016,268502032,503324802] 503441310 7 := FrontMap.atom 503441310 7 [1920,122880,67125508,134251016,268502032,503324802]
theorem fM118 : Bank.SubLB [192512,2181046272,4362092544,42530402304,50465865728] 51254587392 7 := FrontMap.atom 51254587392 7 [192512,2181046272,4362092544,42530402304,50465865728]
theorem fM119 : Bank.SubLB [10,12,16] 63 4 := FrontMap.atom 63 4 [10,12,16]
theorem fM120 : Bank.SubLB [2624,167936,8589967872] 44023585344 4 := FrontMap.atom 44023585344 4 [2624,167936,8589967872]
theorem fM121 : Bank.SubLB [25,233472,14942233,8592064520,17184129040] 61218459673 7 := FrontMap.atom 61218459673 7 [25,233472,14942233,8592064520,17184129040]
theorem fM122 : Bank.SubLB [81920,83200,5242880,4296032512] 21480162560 5 := FrontMap.atom 21480162560 5 [81920,83200,5242880,4296032512]
theorem fM123 : Bank.SubLB [192512,33562624,67125248,788578304] 788721664 5 := FrontMap.atom 788721664 5 [192512,33562624,67125248,788578304]
theorem fM124 : Bank.SubLB [53,16388,217088,4259856] 13062197 4 := FrontMap.atom 13062197 4 [53,16388,217088,4259856]
theorem fM125 : Bank.SubLB [130,1040,32768,36603,36808] 36863 5 := FrontMap.atom 36863 5 [130,1040,32768,36603,36808]
theorem fM126 : Bank.SubLB [8194,32776,49164,192512] 192559 5 := FrontMap.atom 192559 5 [8194,32776,49164,192512]
theorem fM127 : Bank.SubLB [47,16644,24966,33288,192512] 195567 7 := FrontMap.atom 195567 7 [47,16644,24966,33288,192512]
theorem fM128 : Bank.SubLB [8194,16388,49164,192512] 192559 5 := FrontMap.atom 192559 5 [8194,16388,49164,192512]
theorem fM129 : Bank.SubLB [245760,4294983680,12884951040,34359869440] 64424755200 5 := FrontMap.atom 64424755200 5 [245760,4294983680,12884951040,34359869440]
theorem fM130 : Bank.SubLB [2147491840,8589967360,17179934720,63350767616] 63351009280 5 := FrontMap.atom 63351009280 5 [2147491840,8589967360,17179934720,63350767616]
theorem fM131 : Bank.SubLB [4296032256,4296200192,8601763840,48318382080] 48330362880 5 := FrontMap.atom 48330362880 5 [4296032256,4296200192,8601763840,48318382080]
theorem fM132 : Bank.SubLB [32768,33554562,134254280,268436496,989892296] 989892347 5 := FrontMap.atom 989892347 5 [32768,33554562,134254280,268436496,989892296]
theorem fM133 : Bank.SubLB [90112,532608,1065216,1066368,5767168] 5858688 5 := FrontMap.atom 5858688 5 [90112,532608,1065216,1066368,5767168]
theorem fM134 : Bank.SubLB [1280,81920,5324800,4296032512] 21480162560 5 := FrontMap.atom 21480162560 5 [1280,81920,5324800,4296032512]
theorem fM135 : Bank.SubLB [241664,10737459200,25769902080,63350767616] 63351009280 5 := FrontMap.atom 63351009280 5 [241664,10737459200,25769902080,63350767616]
theorem fM136 : Bank.SubLB [8724185088,17448370176,61203283968,62159585280] 62159835136 5 := FrontMap.atom 62159835136 5 [8724185088,17448370176,61203283968,62159585280]
theorem fM137 : Bank.SubLB [2496,16644,24966,159744] 162279 5 := FrontMap.atom 162279 5 [2496,16644,24966,159744]
theorem fM138 : Bank.SubLB [8194,16388,159783,192512] 192559 5 := FrontMap.atom 192559 5 [8194,16388,159783,192512]
theorem fM139 : Bank.SubLB [10,40960,167772160,8724185608,10737418240] 10905232010 5 := FrontMap.atom 10905232010 5 [10,40960,167772160,8724185608,10737418240]
theorem fM140 : Bank.SubLB [55,225280,2147491842,4294983684,17179934736] 59056025655 5 := FrontMap.atom 59056025655 5 [55,225280,2147491842,4294983684,17179934736]
theorem fM141 : Bank.SubLB [51,208896,13369344,2148016130,17184129040] 54774411315 5 := FrontMap.atom 54774411315 5 [51,208896,13369344,2148016130,17184129040]
theorem fM142 : Bank.SubLB [9,2624,167936,8600715784] 44034333257 5 := FrontMap.atom 44034333257 5 [9,2624,167936,8600715784]
theorem fM143 : Bank.SubLB [192512,33562752,67125504,201378752,788564928] 788724672 5 := FrontMap.atom 788724672 5 [192512,33562752,67125504,201378752,788564928]
theorem fM144 : Bank.SubLB [176128,8592067264,10740083392,46170898432] 46182349504 4 := FrontMap.atom 46182349504 4 [176128,8592067264,10740083392,46170898432]
theorem fM145 : Bank.SubLB [4,184320,8589967368,48318398468] 48318566445 5 := FrontMap.atom 48318566445 5 [4,184320,8589967368,48318398468]
theorem fM146 : Bank.SubLB [32776,65536,81924,249856] 249901 5 := FrontMap.atom 249901 5 [32776,65536,81924,249856]
theorem fM147 : Bank.SubLB [47,8322,159783,192516] 195311 5 := FrontMap.atom 195311 5 [47,8322,159783,192516]
theorem fM148 : Bank.SubLB [184320,4294983684,8589967368,48318431244] 48318566445 5 := FrontMap.atom 48318566445 5 [184320,4294983684,8589967368,48318431244]
theorem fM149 : Bank.SubLB [44,163840,8589967368,34359869472,47244640256] 47244804140 4 := FrontMap.atom 47244804140 4 [44,163840,8589967368,34359869472,47244640256]
theorem fM150 : Bank.SubLB [55,217088,524290,1064964,4259856] 14635063 5 := FrontMap.atom 14635063 5 [55,217088,524290,1064964,4259856]
theorem fM151 : Bank.SubLB [16644,32768,36680,66576,249856] 253821 5 := FrontMap.atom 253821 5 [16644,32768,36680,66576,249856]
theorem fM152 : Bank.SubLB [2147491968,4295160064,8589970368,50465865728] 50466061248 5 := FrontMap.atom 50466061248 5 [2147491968,4295160064,8589970368,50465865728]
theorem fM153 : Bank.SubLB [192512,67125504,134253504,167816128,788564928] 788724672 5 := FrontMap.atom 788724672 5 [192512,67125504,134253504,167816128,788564928]
theorem fM154 : Bank.SubLB [249856,249917,67125252,134250504,335626260] 1023660093 6 := FrontMap.atom 1023660093 6 [249856,249917,67125252,134250504,335626260]
theorem fM155 : Bank.SubLB [1408,122880,1065220,2129928,4260880,7864320] 7988638 8 := FrontMap.atom 7988638 8 [1408,122880,1065220,2129928,4260880,7864320]
theorem fM156 : Bank.SubLB [184320,4294983680,12884951040,48318382080] 48318566400 5 := FrontMap.atom 48318566400 5 [184320,4294983680,12884951040,48318382080]
theorem fM157 : Bank.SubLB [55,3520,2147483778,4294967556,17179870224] 59055803895 5 := FrontMap.atom 59055803895 5 [55,3520,2147483778,4294967556,17179870224]
theorem fM158 : Bank.SubLB [63,130,1040,1048836,2101192] 3149823 5 := FrontMap.atom 3149823 5 [63,130,1040,1048836,2101192]
theorem fM159 : Bank.SubLB [14,896,8322,33288,57604] 58254 5 := FrontMap.atom 58254 5 [14,896,8322,33288,57604]
theorem fM160 : Bank.SubLB [55,3520,524418,4195344,13372659] 14421495 7 := FrontMap.atom 14421495 7 [55,3520,524418,4195344,13372659]
theorem fM161 : Bank.SubLB [1408,90112,33562752,67125504,369115392] 369190272 5 := FrontMap.atom 369190272 5 [1408,90112,33562752,67125504,369115392]
theorem fM162 : Bank.SubLB [184320,8589967368,48318414856,48318431244] 48318566445 5 := FrontMap.atom 48318566445 5 [184320,8589967368,48318414856,48318431244]
theorem fM163 : Bank.SubLB [176128,2147491968,37581107200,46170898432] 46171077312 5 := FrontMap.atom 46171077312 5 [176128,2147491968,37581107200,46170898432]
theorem fM164 : Bank.SubLB [16640,249856,8589971264,17179952384] 61203537728 6 := FrontMap.atom 61203537728 6 [16640,249856,8589971264,17179952384]
theorem fM165 : Bank.SubLB [176128,33562754,134253291,721455816] 721599211 5 := FrontMap.atom 721599211 5 [176128,33562754,134253291,721455816]
theorem fM166 : Bank.SubLB [55,532482,1273860,4259856] 14643255 5 := FrontMap.atom 14643255 5 [55,532482,1273860,4259856]
theorem fM167 : Bank.SubLB [241664,2147491840,8589967368,17179934720,63350800392] 63351009288 5 := FrontMap.atom 63351009288 5 [241664,2147491840,8589967368,17179934720,63350800392]
theorem fM168 : Bank.SubLB [3008,4296016128,8592032256,50466390144] 50478189504 5 := FrontMap.atom 50478189504 5 [3008,4296016128,8592032256,50466390144]
theorem fM169 : Bank.SubLB [176128,2147491970,8589967880,46170898432,46170901184] 46171077355 6 := FrontMap.atom 46171077355 6 [176128,2147491970,8589967880,46170898432,46170901184]
theorem fM170 : Bank.SubLB [47,524418,2100168,10223655,11274987] 12323823 5 := FrontMap.atom 12323823 5 [47,524418,2100168,10223655,11274987]
theorem fM171 : Bank.SubLB [4362260736,8724185600,8724337152,48318382080] 49073544000 5 := FrontMap.atom 49073544000 5 [4362260736,8724185600,8724337152,48318382080]
theorem fM172 : Bank.SubLB [45,4295151620,8589967368,12885086220,48318382080] 48318566445 5 := FrontMap.atom 48318566445 5 [45,4295151620,8589967368,12885086220,48318382080]
theorem fM173 : Bank.SubLB [167936,167976,8724185096,44023582720] 44711448616 5 := FrontMap.atom 44711448616 5 [167936,167976,8724185096,44023582720]
theorem fM174 : Bank.SubLB [184320,4362260736,8724185600,48452633088] 49073544000 5 := FrontMap.atom 49073544000 5 [184320,4362260736,8724185600,48452633088]
theorem fM175 : Bank.SubLB [896,57344,532608,1065216,3703296] 3728256 5 := FrontMap.atom 3728256 5 [896,57344,532608,1065216,3703296]
theorem fM176 : Bank.SubLB [176128,532482,8601239560,44023590912] 44034863147 6 := FrontMap.atom 44034863147 6 [176128,532482,8601239560,44023590912]
theorem fM177 : Bank.SubLB [3008,3055,8322,16644,33288] 64495 7 := FrontMap.atom 64495 7 [3008,3055,8322,16644,33288]
theorem fM178 : Bank.SubLB [3008,192512,8589967872,50465874048,50465890688] 50466061248 6 := FrontMap.atom 50466061248 6 [3008,192512,8589967872,50465874048,50465890688]
theorem fM179 : Bank.SubLB [55,524290,1265668,4259856,14417920] 14635063 5 := FrontMap.atom 14635063 5 [55,524290,1265668,4259856,14417920]
theorem fM180 : Bank.SubLB [241664,2147491840,8589967360,17179934720] 63351009280 5 := FrontMap.atom 63351009280 5 [241664,2147491840,8589967360,17179934720]
theorem fM181 : Bank.SubLB [43,172075,2147491842,8589967368] 46171070507 6 := FrontMap.atom 46171070507 6 [43,172075,2147491842,8589967368]
theorem fM182 : Bank.SubLB [192512,532608,1065216,2132928,2292672] 12516288 5 := FrontMap.atom 12516288 5 [192512,532608,1065216,2132928,2292672]
theorem fM183 : Bank.SubLB [2944,188416,12058624,2148016256,4296032512,8592065024] 49404373888 8 := FrontMap.atom 49404373888 8 [2944,188416,12058624,2148016256,4296032512,8592065024]
theorem fM184 : Bank.SubLB [3520,524418,1048836,4195344,14417920] 14421495 6 := FrontMap.atom 14421495 6 [3520,524418,1048836,4195344,14417920]
theorem fM185 : Bank.SubLB [57,233472,13045809,8592067144,17184129040] 61218462329 6 := FrontMap.atom 61218462329 6 [57,233472,13045809,8592067144,17184129040]
theorem fM186 : Bank.SubLB [2880,184320,4296200448,8601764352] 48330365760 6 := FrontMap.atom 48330365760 6 [2880,184320,4296200448,8601764352]
theorem fM187 : Bank.SubLB [233472,233529,8724185096,17448370192,61203283968] 62159818809 6 := FrontMap.atom 62159818809 6 [233472,233529,8724185096,17448370192,61203283968]
theorem fM188 : Bank.SubLB [896,581760,1065216,2130432,3670016] 3728256 5 := FrontMap.atom 3728256 5 [896,581760,1065216,2130432,3670016]
theorem fM189 : Bank.SubLB [225280,33562752,67125504,268502016,922746880,922750400] 922975680 6 := FrontMap.atom 922975680 6 [225280,33562752,67125504,268502016,922746880,922750400]
theorem fM190 : Bank.SubLB [1408,5767168,2148098176,4296032512] 23628178816 6 := FrontMap.atom 23628178816 6 [1408,5767168,2148098176,4296032512]
theorem fM191 : Bank.SubLB [192512,2147491968,8589967872,50466058496] 50466061248 6 := FrontMap.atom 50466061248 6 [192512,2147491968,8589967872,50466058496]
theorem fM192 : Bank.SubLB [1408,90112,5767168,2148016256,4296032512,4296106240] 23628178816 6 := FrontMap.atom 23628178816 6 [1408,90112,5767168,2148016256,4296032512,4296106240]
theorem fM193 : Bank.SubLB [241664,2133696,2666176,4260864,4436992] 15711936 5 := FrontMap.atom 15711936 5 [241664,2133696,2666176,4260864,4436992]
theorem fM194 : Bank.SubLB [3008,4294983936,8589967872,50465868736,50465874048] 50466061248 6 := FrontMap.atom 50466061248 6 [3008,4294983936,8589967872,50465868736,50465874048]
theorem fM195 : Bank.SubLB [43,176128,2147491970,8589970155,46170898432] 46171077355 6 := FrontMap.atom 46171077355 6 [43,176128,2147491970,8589970155,46170898432]
theorem fM196 : Bank.SubLB [30,1920,16644,532610,2220552,6815744] 6940574 7 := FrontMap.atom 6940574 7 [30,1920,16644,532610,2220552,6815744]
theorem fM197 : Bank.SubLB [896,8322,16644,32768,57344] 58254 5 := FrontMap.atom 58254 5 [896,8322,16644,32768,57344]
theorem fM198 : Bank.SubLB [249856,67125508,134251016,134251069,268502032] 1023663997 7 := FrontMap.atom 1023663997 7 [249856,67125508,134251016,134251069,268502032]
theorem fM199 : Bank.SubLB [61,249856,67125508,134251016,134468104,268502032] 1023663997 7 := FrontMap.atom 1023663997 7 [61,249856,67125508,134251016,134468104,268502032]
theorem fM200 : Bank.SubLB [58,237568,838860800,2181046274,8589967368,17448370192] 63116124218 8 := FrontMap.atom 63116124218 8 [58,237568,838860800,2181046274,8589967368,17448370192]
theorem fM201 : Bank.SubLB [192512,33562752,67125504,134251008,134253504] 788724672 7 := FrontMap.atom 788724672 7 [192512,33562752,67125504,134251008,134253504]
theorem fM202 : Bank.SubLB [225280,922746880,2181046272,4362092544,17448370176] 25619034112 6 := FrontMap.atom 25619034112 6 [225280,922746880,2181046272,4362092544,17448370176]
theorem fM203 : Bank.SubLB [1920,33562752,67125504,134341120,503316480] 503441280 6 := FrontMap.atom 503441280 6 [1920,33562752,67125504,134341120,503316480]
theorem fM204 : Bank.SubLB [4294983684,8589967360,50465873922,50466058242] 50466058279 6 := FrontMap.atom 50466058279 6 [4294983684,8589967360,50465873922,50466058242]
theorem fM205 : Bank.SubLB [184320,4296032260,8601763848,8601763885] 48330362925 6 := FrontMap.atom 48330362925 6 [184320,4296032260,8601763848,8601763885]
theorem fM206 : Bank.SubLB [39,1048836,2100160,2624450,3148740] 12323815 5 := FrontMap.atom 12323815 5 [39,1048836,2100160,2624450,3148740]
theorem fM207 : Bank.SubLB [8322,16644,19396,33288,192512] 195567 6 := FrontMap.atom 195567 6 [8322,16644,19396,33288,192512]
theorem fM208 : Bank.SubLB [192512,2147491968,8589967872,50465882368,50465885120] 50466061248 6 := FrontMap.atom 50466061248 6 [192512,2147491968,8589967872,50465882368,50465885120]
theorem fM209 : Bank.SubLB [57344,1065216,1065856,2130432,3670016] 3728256 5 := FrontMap.atom 3728256 5 [57344,1065216,1065856,2130432,3670016]
theorem fM210 : Bank.SubLB [47,8322,35784,178923,192512] 195567 6 := FrontMap.atom 195567 6 [47,8322,35784,178923,192512]
theorem fM211 : Bank.SubLB [1408,90112,5767168,2148098176,4296032512] 23628178816 6 := FrontMap.atom 23628178816 6 [1408,90112,5767168,2148098176,4296032512]
theorem fM212 : Bank.SubLB [225280,532608,1065216,5326080,14417920] 14646656 7 := FrontMap.atom 14646656 7 [225280,532608,1065216,5326080,14417920]
theorem fM213 : Bank.SubLB [241664,532608,2133696,11451072] 15711936 6 := FrontMap.atom 15711936 6 [241664,532608,2133696,11451072]
theorem fM214 : Bank.SubLB [3008,8322,33288,192512,192772] 195567 6 := FrontMap.atom 195567 6 [3008,8322,33288,192512,192772]
theorem fM215 : Bank.SubLB [45,2148008064,4296016132,8592034760,50467965896] 50478189549 5 := FrontMap.atom 50478189549 5 [45,2148008064,4296016132,8592034760,50467965896]
theorem fM216 : Bank.SubLB [61,184320,4294983684,8589967368,25769836568] 65498435645 7 := FrontMap.atom 65498435645 7 [61,184320,4294983684,8589967368,25769836568]
theorem fM217 : Bank.SubLB [896,57344,1065220,1065230,2130440,3670016] 3728270 6 := FrontMap.atom 3728270 6 [896,57344,1065220,1065230,2130440,3670016]
theorem fM218 : Bank.SubLB [896,57344,581760,1065216,2130432,3670016] 3728256 5 := FrontMap.atom 3728256 5 [896,57344,581760,1065216,2130432,3670016]
theorem fM219 : Bank.SubLB [61,249856,4259856,15175737,16023560] 16240701 6 := FrontMap.atom 16240701 6 [61,249856,4259856,15175737,16023560]
theorem fM220 : Bank.SubLB [61,1048836,2101192,2625480,6295512] 16519165 6 := FrontMap.atom 16519165 6 [61,1048836,2101192,2625480,6295512]
theorem fM221 : Bank.SubLB [32768,2147491840,8589967360,17179934720,63350767616] 63351009280 5 := FrontMap.atom 63351009280 5 [32768,2147491840,8589967360,17179934720,63350767616]
theorem fM222 : Bank.SubLB [45,4296016132,8592034760,10740042696,50465865728] 50478189549 5 := FrontMap.atom 50478189549 5 [45,4296016132,8592034760,10740042696,50465865728]
theorem fM223 : Bank.SubLB [3008,16644,33288,41610,192512] 195567 7 := FrontMap.atom 195567 7 [3008,16644,33288,41610,192512]
theorem fM224 : Bank.SubLB [32768,249856,1064964,4259856,16023560] 16240701 6 := FrontMap.atom 16240701 6 [32768,249856,1064964,4259856,16023560]
theorem fM225 : Bank.SubLB [44,184320,4296032260,8601763848,12896747532] 48330362924 6 := FrontMap.atom 48330362924 6 [44,184320,4296032260,8601763848,12896747532]
theorem fM226 : Bank.SubLB [217141,249856,1064964,4259856,16023560] 16240701 6 := FrontMap.atom 16240701 6 [217141,249856,1064964,4259856,16023560]
theorem fM227 : Bank.SubLB [122880,532608,1065216,2131840,7864320] 7989120 6 := FrontMap.atom 7989120 6 [122880,532608,1065216,2131840,7864320]
theorem fM228 : Bank.SubLB [55,524418,1048836,4197840,14417920] 14421495 6 := FrontMap.atom 14421495 6 [55,524418,1048836,4197840,14417920]
theorem fM229 : Bank.SubLB [61,249856,1064964,5324820,16023560] 16240701 6 := FrontMap.atom 16240701 6 [61,249856,1064964,5324820,16023560]
theorem fM230 : Bank.SubLB [233472,15175680,8592064569,17184129040,61203283968] 61218459705 6 := FrontMap.atom 61218459705 6 [233472,15175680,8592064569,17184129040,61203283968]
theorem fM231 : Bank.SubLB [53,225280,14110773,4296032260,17184129040] 59070443573 5 := FrontMap.atom 59070443573 5 [53,225280,14110773,4296032260,17184129040]
theorem fM232 : Bank.SubLB [249856,1064964,4259856,16023560,16240648] 16240701 6 := FrontMap.atom 16240701 6 [249856,1064964,4259856,16023560,16240648]
theorem fM233 : Bank.SubLB [4032,225280,532608,1065216,4260864,16515584] 16744384 6 := FrontMap.atom 16744384 6 [4032,225280,532608,1065216,4260864,16515584]
theorem fM234 : Bank.SubLB [1408,90112,33562774,67125508,369098752] 369190294 6 := FrontMap.atom 369190294 6 [1408,90112,33562774,67125508,369098752]
theorem fM235 : Bank.SubLB [188416,2147491970,4294986628,8589967872,34359871520,49392123904] 49392315302 7 := FrontMap.atom 49392315302 7 [188416,2147491970,4294986628,8589967872,34359871520,49392123904]
theorem fM236 : Bank.SubLB [46,2147672066,4294983684,8589967368,34359869472] 49392312366 6 := FrontMap.atom 49392312366 6 [46,2147672066,4294983684,8589967368,34359869472]
theorem fM237 : Bank.SubLB [192512,532482,1064964,12320815,12353544] 12513327 6 := FrontMap.atom 12513327 6 [192512,532482,1064964,12320815,12353544]
theorem fM238 : Bank.SubLB [3392,249856,4294983936,8589967360,21474919680] 65498504512 7 := FrontMap.atom 65498504512 7 [3392,249856,4294983936,8589967360,21474919680]
theorem fM239 : Bank.SubLB [217088,4296032260,17184129040,59056324610,59056324663] 59070435383 5 := FrontMap.atom 59070435383 5 [217088,4296032260,17184129040,59056324610,59056324663]
theorem fM240 : Bank.SubLB [47,8322,16644,35784,192512,193032] 195567 6 := FrontMap.atom 195567 6 [47,8322,16644,35784,192512,193032]
theorem fM241 : Bank.SubLB [44,184320,4296200196,8601763848,48318382080] 48330362924 6 := FrontMap.atom 48330362924 6 [44,184320,4296200196,8601763848,48318382080]
theorem fM242 : Bank.SubLB [2432,188416,532608,1065216,12091392] 12249472 6 := FrontMap.atom 12249472 6 [2432,188416,532608,1065216,12091392]
theorem fM243 : Bank.SubLB [237568,13107200,2148016186,8589967368,34368258080] 62290370618 7 := FrontMap.atom 62290370618 7 [237568,13107200,2148016186,8589967368,34368258080]
theorem fM244 : Bank.SubLB [192512,2147491968,4294983936,8589967360,50465865728,50465868224] 50466060736 7 := FrontMap.atom 50466060736 7 [192512,2147491968,4294983936,8589967360,50465865728,50465868224]
theorem fM245 : Bank.SubLB [8322,16644,35784,192512,192772] 195567 6 := FrontMap.atom 195567 6 [8322,16644,35784,192512,192772]
theorem fM246 : Bank.SubLB [1408,122880,532608,1065216,7897088] 7988608 6 := FrontMap.atom 7988608 6 [1408,122880,532608,1065216,7897088]
theorem fM247 : Bank.SubLB [47,8322,16644,35784,192512,195528] 195567 6 := FrontMap.atom 195567 6 [47,8322,16644,35784,192512,195528]
theorem fM248 : Bank.SubLB [192512,2147491842,4295159812,8589967368,50465865728] 50466058287 7 := FrontMap.atom 50466058287 7 [192512,2147491842,4295159812,8589967368,50465865728]
theorem fM249 : Bank.SubLB [253952,67125248,134471680,167813120,268500992,1056964608] 1057218560 6 := FrontMap.atom 1057218560 6 [253952,67125248,134471680,167813120,268500992,1056964608]
theorem fM250 : Bank.SubLB [47,8322,16644,35784,52172,192512] 195567 6 := FrontMap.atom 195567 6 [47,8322,16644,35784,52172,192512]
theorem fM251 : Bank.SubLB [3328,212992,4294983936,4294983984,34359871520] 55834791216 6 := FrontMap.atom 55834791216 6 [3328,212992,4294983936,4294983984,34359871520]
theorem fM252 : Bank.SubLB [59,241664,532610,2133755,4260880] 15711995 7 := FrontMap.atom 15711995 7 [59,241664,532610,2133755,4260880]
theorem fM253 : Bank.SubLB [225280,33562752,67125504,335627520,922746880] 922975680 7 := FrontMap.atom 922975680 7 [225280,33562752,67125504,335627520,922746880]
theorem fM254 : Bank.SubLB [172032,2181046400,9311388160,9311390400,46170898432] 46892493504 6 := FrontMap.atom 46892493504 6 [172032,2181046400,9311388160,9311390400,46170898432]
theorem fM255 : Bank.SubLB [63,1048836,2625482,6295512] 16519167 6 := FrontMap.atom 16519167 6 [63,1048836,2625482,6295512]
theorem fM256 : Bank.SubLB [1920,122880,503316480,2181046400,4362092800,8724185600] 32715696000 8 := FrontMap.atom 32715696000 8 [1920,122880,503316480,2181046400,4362092800,8724185600]
theorem fM257 : Bank.SubLB [192512,2181046400,8724185088,50532991232,50532993472] 51254589888 7 := FrontMap.atom 51254589888 7 [192512,2181046400,8724185088,50532991232,50532993472]
theorem fM258 : Bank.SubLB [61,67125252,134250504,268501008,1023410176] 1023660093 8 := FrontMap.atom 1023660093 8 [61,67125252,134250504,268501008,1023410176]
theorem fM259 : Bank.SubLB [47,8322,178923,192512,8589967880] 48318577647 7 := FrontMap.atom 48318577647 7 [47,8322,178923,192512,8589967880]
theorem fM260 : Bank.SubLB [249856,4294983940,4294987588,8589967880,17179935760,65498251264] 65498505085 8 := FrontMap.atom 65498505085 8 [249856,4294983940,4294987588,8589967880,17179935760,65498251264]
theorem fM261 : Bank.SubLB [57,233472,8592064569,17184129040,61203283968] 61218459705 7 := FrontMap.atom 61218459705 7 [57,233472,8592064569,17184129040,61203283968]
theorem fM262 : Bank.SubLB [241664,532610,2133704,2133755,4260880] 15711995 7 := FrontMap.atom 15711995 7 [241664,532610,2133704,2133755,4260880]
theorem fM263 : Bank.SubLB [57,3705,233472,8589967880,17179935760,61203283968] 61203521145 7 := FrontMap.atom 61203521145 7 [57,3705,233472,8589967880,17179935760,61203283968]
theorem fM264 : Bank.SubLB [225280,532608,1065216,4260864,14417920] 14646720 7 := FrontMap.atom 14646720 7 [225280,532608,1065216,4260864,14417920]
theorem fM265 : Bank.SubLB [3840,245760,245820,4294983940,8589967880,34359871520] 64424759100 7 := FrontMap.atom 64424759100 7 [3840,245760,245820,4294983940,8589967880,34359871520]
theorem fM266 : Bank.SubLB [2432,155648,4294983974,34359871520,40802189312] 40802347430 6 := FrontMap.atom 40802347430 6 [2432,155648,4294983974,34359871520,40802189312]
theorem fM267 : Bank.SubLB [3520,225280,532608,1065216,5326080] 14646720 7 := FrontMap.atom 14646720 7 [3520,225280,532608,1065216,5326080]
theorem fM268 : Bank.SubLB [2496,159744,2147491970,2147492007,4294983940] 41876093415 6 := FrontMap.atom 41876093415 6 [2496,159744,2147491970,2147492007,4294983940]
theorem fM269 : Bank.SubLB [192512,532608,1065216,12354048] 12516288 7 := FrontMap.atom 12516288 7 [192512,532608,1065216,12354048]
theorem fM270 : Bank.SubLB [896,1065216,2155008,3670016] 3728256 5 := FrontMap.atom 3728256 5 [896,1065216,2155008,3670016]
theorem fM271 : Bank.SubLB [47,8322,16644,162279,192512] 195567 7 := FrontMap.atom 195567 7 [47,8322,16644,162279,192512]
theorem fM272 : Bank.SubLB [55,3520,8322,66576,225540] 228855 6 := FrontMap.atom 228855 6 [55,3520,8322,66576,225540]
theorem fM273 : Bank.SubLB [47,3008,8322,16644,33288,193032] 195567 7 := FrontMap.atom 195567 7 [47,3008,8322,16644,33288,193032]
theorem fM274 : Bank.SubLB [55,3520,1048836,4195344,4719762] 14421495 7 := FrontMap.atom 14421495 7 [55,3520,1048836,4195344,4719762]
theorem fM275 : Bank.SubLB [43,3051,8322,16640,33288] 195563 7 := FrontMap.atom 195563 7 [43,3051,8322,16640,33288]
theorem fM276 : Bank.SubLB [47,3008,8322,33288,192772,193032] 195567 6 := FrontMap.atom 195567 6 [47,3008,8322,33288,192772,193032]
theorem fM277 : Bank.SubLB [57,233472,15175680,8592064520,17184129040] 61218459705 7 := FrontMap.atom 61218459705 7 [57,233472,15175680,8592064520,17184129040]
theorem fM278 : Bank.SubLB [258048,67125248,134250496,167813120,268500992] 1057222656 7 := FrontMap.atom 1057222656 7 [258048,67125248,134250496,167813120,268500992]
theorem fM279 : Bank.SubLB [241664,989855744,990097467,2181046274,8724185096,17448370192] 64340865083 7 := FrontMap.atom 64340865083 7 [241664,989855744,990097467,2181046274,8724185096,17448370192]
theorem fM280 : Bank.SubLB [3520,922746880,2181038208,4362076420,59324236816] 59978550773 6 := FrontMap.atom 59978550773 6 [3520,922746880,2181038208,4362076420,59324236816]
theorem fM281 : Bank.SubLB [47,192512,4294983684,6442475526,8589967368] 50466058287 7 := FrontMap.atom 50466058287 7 [47,192512,4294983684,6442475526,8589967368]
theorem fM282 : Bank.SubLB [192512,2147491968,4295160064,8589967872,50465865728] 50466061248 7 := FrontMap.atom 50466061248 7 [192512,2147491968,4295160064,8589967872,50465865728]
theorem fM283 : Bank.SubLB [3520,532608,1065216,4260864,14417920] 14646720 7 := FrontMap.atom 14646720 7 [3520,532608,1065216,4260864,14417920]
theorem fM284 : Bank.SubLB [249856,249917,4362326020,8724185096,17448370192,65498251264] 66521911357 7 := FrontMap.atom 66521911357 7 [249856,249917,4362326020,8724185096,17448370192,65498251264]
theorem fM285 : Bank.SubLB [249856,1064964,4259856,16023560,16023613] 16240701 6 := FrontMap.atom 16240701 6 [249856,1064964,4259856,16023560,16023613]
theorem fM286 : Bank.SubLB [3520,524418,1048836,4195344,14417920] 14421495 7 := FrontMap.atom 14421495 7 [3520,524418,1048836,4195344,14417920]
theorem fM287 : Bank.SubLB [253952,4362092544,8724185088,17448370176,34896740352,66571993088] 67612434432 8 := FrontMap.atom 67612434432 8 [253952,4362092544,8724185088,17448370176,34896740352,66571993088]
theorem fM288 : Bank.SubLB [2944,16644,188416,8589967880,34359871520,45097156608] 45097348014 8 := FrontMap.atom 45097348014 8 [2944,16644,188416,8589967880,34359871520,45097156608]
theorem fM289 : Bank.SubLB [3520,3571,14417920,2148008066,4296016128,17184064528] 59070221811 7 := FrontMap.atom 59070221811 7 [3520,3571,14417920,2148008066,4296016128,17184064528]
theorem fM290 : Bank.SubLB [1920,122880,532608,1065220,2130440,7864320] 7989148 8 := FrontMap.atom 7989148 8 [1920,122880,532608,1065220,2130440,7864320]
theorem fM291 : Bank.SubLB [180224,4294983684,4294983724,8589967368,34359869472,47244640256] 47244820524 5 := FrontMap.atom 47244820524 5 [180224,4294983684,4294983724,8589967368,34359869472,47244640256]
theorem fM292 : Bank.SubLB [3520,225280,922746880,2181046400,4362092800,17448371200] 59978776000 8 := FrontMap.atom 59978776000 8 [3520,225280,922746880,2181046400,4362092800,17448371200]
theorem fM293 : Bank.SubLB [47,192512,2147491970,4295160068,8589970376] 50466061295 7 := FrontMap.atom 50466061295 7 [47,192512,2147491970,4295160068,8589970376]
theorem fM294 : Bank.SubLB [3008,192512,2181046400,4362268928,9378497024] 51254590400 7 := FrontMap.atom 51254590400 7 [3008,192512,2181046400,4362268928,9378497024]
theorem fM295 : Bank.SubLB [55,3520,922746880,2181038210,4362076420,17448305680] 59978550775 7 := FrontMap.atom 59978550775 7 [55,3520,922746880,2181038210,4362076420,17448305680]
theorem fM296 : Bank.SubLB [192512,192559,2147491970,4294983940,8589967880,50465865728] 50466061295 8 := FrontMap.atom 50466061295 8 [192512,192559,2147491970,4294983940,8589967880,50465865728]
theorem fM297 : Bank.SubLB [192512,2147491968,4294983936,4295160064,8589967872,50465865728] 50466061248 7 := FrontMap.atom 50466061248 7 [192512,2147491968,4294983936,4295160064,8589967872,50465865728]
theorem fM298 : Bank.SubLB [249856,4294983684,4295217156,8589967368,17179934736,65498251264] 65498501181 7 := FrontMap.atom 65498501181 7 [249856,4294983684,4295217156,8589967368,17179934736,65498251264]
theorem fM299 : Bank.SubLB [3008,2181046400,4362268928,9378497024,50465865728] 51254590400 7 := FrontMap.atom 51254590400 7 [3008,2181046400,4362268928,9378497024,50465865728]
theorem fM300 : Bank.SubLB [47,3008,16644,24966,33288,192512] 195567 7 := FrontMap.atom 195567 7 [47,3008,16644,24966,33288,192512]
theorem fM301 : Bank.SubLB [53,4296016132,17184064528,56922210357,65498251264] 65514246005 7 := FrontMap.atom 65514246005 7 [53,4296016132,17184064528,56922210357,65498251264]
theorem fM302 : Bank.SubLB [1298692,2133832,2133885,4260880] 16244605 6 := FrontMap.atom 16244605 6 [1298692,2133832,2133885,4260880]
theorem fM303 : Bank.SubLB [63,1306884,2133960,2666442,4260880] 16777215 7 := FrontMap.atom 16777215 7 [63,1306884,2133960,2666442,4260880]
theorem fM304 : Bank.SubLB [524418,1048836,1052100,4195344,14417920] 14421495 7 := FrontMap.atom 14421495 7 [524418,1048836,1052100,4195344,14417920]
theorem fM305 : Bank.SubLB [258048,532482,1064964,16547848,16613400] 16773183 7 := FrontMap.atom 16773183 7 [258048,532482,1064964,16547848,16613400]
theorem fM306 : Bank.SubLB [241664,2148016256,8605434368,17184132800,63350767616] 63366479552 7 := FrontMap.atom 63366479552 7 [241664,2148016256,8605434368,17184132800,63350767616]
def vL13 := FrontMap.reuse 14421495 0x4c01c00530000000000000000005002000945c02c0140580280116 [55,3520,524418,1048836,4195344] fM35
def vL14 := FrontMap.home fM283
def vL15 := FrontMap.home fM264
def vL16 := FrontMap.home fM286
def vL17 := FrontMap.reuse 162279 0xe00d01100000000000800b00b000000000002001005 [39,10690,16644,159744] fM5
def vL18 := FrontMap.reuse 162279 0x2c000720b44000d391140001085 [39,8322,10690,16644,159744] fM95
def vL19 := FrontMap.home fM13
def vL20 := FrontMap.reuse 220533 0xe01001100000000000800b00b000000000002004005 [53,16644,68944,217088] fM5
def vL21 := FrontMap.home fM272
def vL22 := FrontMap.home fM95
def vL23 := FrontMap.reuse 1023660093 0x300210500000000044f00e41175b01a71d000000000 [61,249856,67125252,134250504,268501008] fM111
def vL24 := FrontMap.reuse 195567 0x300204500000000044f00e3512c90081cb000000000 [47,8322,16644,33288,192512] fM111
def vL25 := FrontMap.reuse 220480 0x2ca00800b00000000045000e011000000000000000000 [16640,66560,217088] fM0
def vL26 := FrontMap.home fM207
def vL27 := FrontMap.reuse 195567 0x803800000000000000000000002c03c7000140441000000000000 [8322,16644,35784,192512] fM4
def vL28 := FrontMap.home fM214
def vL29 := FrontMap.reuse 1023660093 0x1007000000000000000000000004403ce000140742000000000000 [249856,67125252,268501008,1023442952] fM4
def vL30 := FrontMap.home fM137
def vL31 := FrontMap.home fM128
def vL32 := FrontMap.reuse 192559 0x4404453510003c3000000000000000382000 [47,8194,16388,32776] fM2
def vL33 := FrontMap.reuse 63366475835 0x8e28407c05d60004c00000000004503c03400000000001440c0040 [59,241664,15466496,2148016130,8592064520,17184129040] fM200
def vL34 := FrontMap.reuse 61218459673 0x8c08408a30000000000000000004403c04115c05405800000c0100 [25,233472,8592064520,17184129040,61203283968] fM35
def vL35 := FrontMap.reuse 48318566445 0x8c08400000000000000000000004403ce0000000000001400c2000 [45,4294983684,8589967368,48318382080] fM7
def vL36 := FrontMap.reuse 48318566445 0x8c08400000000000000000000004403ce0001400c2000000000000 [184320,4294983684,8589967368,48318382080] fM4
def vL37 := FrontMap.reuse 48318566445 0x1518c000009180000000f840000000000 [45,4295151620,8589967368,48318382080] fM11
def vL38 := FrontMap.home fM221
def vL39 := FrontMap.home fM50
def vL40 := FrontMap.home fM74
def vL41 := FrontMap.reuse 66521849709 0x8c08400000000000000000000004403ce0007406da000000000000 [184320,4362092804,8724185608,65498251264] fM4
def vL42 := FrontMap.reuse 44711451241 0x7400218dd00000000014000f445000000000 [167977,8724185608,44023582720] fM1
def vL43 := FrontMap.reuse 249917 0x4403ce4110000000001400c2105 [16388,32776,65552,249856,249864] fM71
def vL44 := FrontMap.reuse 49164 0x803800020000000000000000000c03c000338038000e000000000 [32776,49152] fM23
def vL45 := FrontMap.home fM146
def vL46 := FrontMap.home fM198
def vL47 := FrontMap.home fM56
def vL48 := FrontMap.home fM171
def vL49 := FrontMap.home fM174
def vL50 := FrontMap.reuse 889412977 0x44000e41114000010574001a71d000000000 [49,217088,67125504,268502032] fM8
def vL51 := FrontMap.home fM199
def vL52 := FrontMap.reuse 49073543744 0x8c08400000000000000000000004403ce0007406da000000000000 [184320,4362092544,8724185600,48318382080] fM4
def vL53 := FrontMap.reuse 49073527616 0x75102301d0000000006cf02101b000000000000000000 [167936,8724185600,48385491200] fM0
def vL54 := FrontMap.reuse 40483609408 0x75b02301d00000000044f00e011000000000000000000 [184320,134251008,39795572992] fM0
def vL55 := FrontMap.reuse 49073544000 0x7400218dd00000000044000f391000000000 [184320,8724185600,48519758592] fM1
def vL56 := FrontMap.reuse 755161920 0x74001b69d00000000044000f391000000000 [184320,134251008,201376512] fM1
def vL57 := FrontMap.reuse 889412928 0x74001c69d000000000440010391000000000 [217088,268502016,335627520] fM1
def vL58 := FrontMap.reuse 49073544000 0x8c08400000000000000000000004403ce0007406da000000000000 [184320,4362092800,8724185600,48318382080] fM4
def vL59 := FrontMap.home fM256
def vL61 := FrontMap.reuse 116508 0x220e00000300f000004290000 [28,1792,16644,33288] fM22
def vL64 := FrontMap.reuse 335627540 0x71000000000000000000000038868e08e000000000000000000 [20,1280,67125508,67191044,335544320] fM14
def vL65 := FrontMap.home fM203
def vL67 := FrontMap.home fM161
def vL70 := FrontMap.reuse 58254 0x20e08000024f0c00001cd040 [14,896,8322,16644] fM89
def vL74 := FrontMap.reuse 15032443776 0xd3ce00000700800001f860000 [896,57344,2147491968,8589967872] fM22
def vL75 := FrontMap.reuse 234939264 0xd3ce0000070080000196da000 [896,57344,33562752,134251008] fM22
def vL76 := FrontMap.home fM89
def vL77 := FrontMap.home fM22
def vL78 := FrontMap.reuse 58254 0x3ce3400002481c00000c0040 [14,896,8322,33288,57344] fM36
def vL81 := FrontMap.reuse 58254 0x220e00000300f0000011cd000 [14,896,16644,33288] fM22
def vL85 := FrontMap.reuse 503441310 0x1c29010000000000001a20e08001b24f0c00191cd100 [1920,122880,67125508,134251016,268502046,503316480] fM117
def vL87 := FrontMap.reuse 100688262 0x1cd00000000000000000000039a20e08e000000000000000000 [6,384,67125508,67133700,100663296] fM14
def vL88 := FrontMap.reuse 503441310 0x1c29010000000000001a20e08001b24f0c00191cf040 [30,1920,67125508,134341128,268502032,503316480] fM105
def vL99 := FrontMap.home fM25
def vL100 := FrontMap.reuse 58254 0x20e08000024f0c00001c0040 [14,896,8322,16644,33288] fM36
def vL103 := FrontMap.reuse 124800 0x28800000000000000000000038f40e34e000000000000000000 [8320,33280,66560,122880,123136] fM14
def vL105 := FrontMap.home fM105
def vL108 := FrontMap.home fM197
def vL110 := FrontMap.home fM86
def vL116 := FrontMap.home fM159
def vL119 := FrontMap.reuse 234939264 0x3ce3400002481c00006da640 [896,57344,67125504,134251008,234889344] fM86
def vL121 := FrontMap.home fM200
def vL122 := FrontMap.reuse 47983017984 0x8c08400000000000000000000004403ce0007406da000000000000 [180224,4362092544,8724185088,47244640256] fM4
def vL123 := FrontMap.reuse 47244820524 0x8c08400000000000000000000004403ce0000000000001400c2000 [44,4294983684,8589967368,47244640256] fM7
def vL124 := FrontMap.reuse 47244823296 0x8c08400000000000000000000004403ce0002c0248000000000000 [180224,4294983936,8589967872,47244640256] fM4
def vL125 := FrontMap.reuse 47244820524 0x8c08400000000000000000000004403ce0001400c2000000000000 [180224,4294983684,8589967368,47244640256] fM4
def vL126 := FrontMap.home fM108
def vL127 := FrontMap.reuse 55834791220 0x8c00000002ca00800000000000045000e000000000000144002000 [52,212992,4294983940,34359871520,55834574848] fM108
def vL128 := FrontMap.reuse 503441310 0x40c204001c6da6400000000000103ce34000a2481c0000000000 [1920,122880,33562754,67125508,134251016,503316480] fM256
def vL129 := FrontMap.home fM234
def vL130 := FrontMap.home fM100
def vL131 := FrontMap.reuse 42949853228 0x8e100000044f380000140080 [44,16388,180224,34359869472] fM34
def vL132 := FrontMap.reuse 43688050688 0x6803800000000000000000000006c03e1000000000000740463000 [180224,67125248,34896740352,42949672960] fM7
def vL133 := FrontMap.reuse 42949856000 0x2003800000000000000000000002403e10000000000002c0463000 [16640,180224,34359871488,42949672960] fM7
def vL134 := FrontMap.reuse 47244820524 0x803800000000000000000000000c03e1000000000000140463000 [180224,4294983684,34359869472,47244640256] fM7
def vL135 := FrontMap.reuse 47244820516 0x8e180000044f380000140080 [36,180224,4294983684,34359869472,47244640256] fM36
def vL136 := FrontMap.reuse 50164066688 0x1d2d18c001a20e80001b00f8400191cd7c0 [2432,188416,771751936,4362092800,8724185088,34896742400] fM155
def vL137 := FrontMap.home fM287
def vL138 := FrontMap.reuse 38654863782 0x8c00000002c700800000000000044d00e000000000000141002000 [38,155648,4294983940,34359871520,38654705664] fM108
def vL139 := FrontMap.home fM288
def vL140 := FrontMap.home fM266
def vL141 := FrontMap.reuse 49392315264 0x8df86000000000000000000000044d3ce0002c7248000000000000 [188416,4294983936,4294986624,8589967872,34359871488,49392123904] fM100
def vL142 := FrontMap.reuse 49392312366 0x50118c000200e80000300f84001f00d7c0 [188416,2147491886,4294983684,8589967368,34359869472] fM53
def vL143 := FrontMap.home fM236
def vL144 := FrontMap.reuse 50164064256 0x1d0118c001a00e80001b00f84001f00d7c0 [188416,2919243776,4362092544,8724185088,34896740352] fM53
def vL145 := FrontMap.reuse 50164064256 0x1d0118c001a00e80001b00f8400000197c0 [2181226496,4362092544,8724185088,34896740352,49392123904] fM17
def vL146 := FrontMap.reuse 45097331328 0x2100f00900000000002301101100000000001f00d007 [2147491968,8589967872,34359912448,45097156608] fM5
def vL147 := FrontMap.reuse 234939264 0x1db20000065b68000000f380000000000 [57344,33562752,67125504,234914304] fM11
def vL148 := FrontMap.reuse 49392312366 0x50118c000200e80000300f84000000d7c0 [2147672066,4294983684,8589967368,34359869472,49392123904] fM17
def vL149 := FrontMap.reuse 64424755260 0x50118c000200e80000300f840000010880 [4294983684,8589967368,17180114960,34359869472,64424509440] fM17
def vL150 := FrontMap.home fM117
def vL151 := FrontMap.home fM20
def vL152 := FrontMap.reuse 58254 0x220e00000324f0000011cd000 [896,8322,16644,33294,57344] fM45
def vL153 := FrontMap.reuse 47244823296 0x8c08600000000000000000000004403ce0000000000002c0248000 [180224,4294986496,8589967872,34359871488,47244640256] fM20
def vL154 := FrontMap.home fM45
def vL155 := FrontMap.home fM115
def vL156 := FrontMap.home fM149
def vL157 := FrontMap.reuse 47244820524 0x1518c000008e8000000cf840000000000 [44,4294983684,8590114824,34359869472,47244640256] fM106
def vL158 := FrontMap.reuse 64424755260 0x8c08608800000000000000000004403ce4000000000001400c2100 [60,4294983684,8589967368,17180114960,34359869472,64424509440] fM115
def vL159 := FrontMap.reuse 47983017984 0x8c08600000000000000000000004403ce0000000000007406da000 [180224,5033181184,8724185088,34896740352,47244640256] fM20
def vL160 := FrontMap.home fM289
def vL161 := FrontMap.home fM268
def vL162 := FrontMap.reuse 40802351591 0x8c00007e300000000000000000044000e3512c00081cb140002045 [39,2496,159744,2147491970,4294983940] fM39
def vL163 := FrontMap.reuse 228800 0x44044b411000347000000000000000388000 [3520,8320,16640,66560] fM2
def vL164 := FrontMap.reuse 41886157248 0x8c001f8230000000002c000720b0000000005c0013517000000000 [2496,10226112,2148008064,4296016128] fM66
def vL165 := FrontMap.home fM66
def vL166 := FrontMap.home fM140
def vL167 := FrontMap.reuse 41876093415 0x8c001f82314000108500000000000000020b44000d391000000000 [39,2496,159744,2147494338,4294983940] fM52
def vL168 := FrontMap.reuse 56922427445 0x54630000000000000044160000000000000023a0000 [53,217088,13893632,4296032260,17184129040] fM25
def vL169 := FrontMap.reuse 41876093159 0x54630000000000000013470000000000000023a0000 [39,2240,159744,2147491970,4294983684] fM25
def vL170 := FrontMap.home fM54
def vL171 := FrontMap.home fM141
def vL172 := FrontMap.reuse 41886314535 0x8c05007e3000000000000000000140080005000000000440380351 [39,159744,10223616,2148016130,4296032260] fM74
def vL173 := FrontMap.home fM39
def vL174 := FrontMap.reuse 41876093415 0x8c001f8230000000000000000002c000720b44001f391140001080 [39,2496,2147491970,2147643522,4294983940] fM54
def vL175 := FrontMap.reuse 41886157286 0x8c001f8230000000000000000002c000720b5c001f517140001080 [38,2496,2148008066,2157707394,4296016132] fM54
def vL176 := FrontMap.reuse 41876093376 0x2301f80000000000000b00720000000000000000d380000000000 [2496,159744,2147491968,6442475904] fM58
def vL177 := FrontMap.reuse 54774205683 0x55e30000000000000014c70000000000000045a2000 [51,3264,13369344,2148008066,17184064528] fM25
def vL179 := FrontMap.reuse 5858688 0x4c01c000000000000000000000050020e000580290000000000000 [1408,90112,532608,1065216] fM4
def vL180 := FrontMap.reuse 5858688 0x400380000000000000000000000280207000000000000580513000 [90112,532608,1065216,5767168] fM7
def vL181 := FrontMap.home fM290
def vL184 := FrontMap.reuse 5858688 0x58a4000004ca340000008380000000000 [90112,533888,1065216,5767168] fM11
def vL185 := FrontMap.home fM133
def vL186 := FrontMap.home fM69
def vL187 := FrontMap.reuse 21474919700 0x2900000000000000000000003a020e08e000000000000000000 [20,1280,4294983940,4295049476,21474836480] fM14
def vL188 := FrontMap.reuse 3728256 0x4c01c000000000000000000000050020e00054024f000000000000 [896,57344,532608,1065216] fM4
def vL189 := FrontMap.reuse 3728256 0x3c0380000000000000000000000240207000000000000540513000 [57344,532608,1065216,3670016] fM7
def vL192 := FrontMap.reuse 32220243328 0x165544c00103ce34000a0081c00228607c0 [1408,122880,7864320,4296032512,8592064512,17184130048] fM155
def vL194 := FrontMap.reuse 3728256 0x2070000005135400003803c0 [57344,1065216,2130432,3670016] fM34
def vL195 := FrontMap.home fM155
def vL196 := FrontMap.reuse 3728270 0xc00800000000000005544c00003ce3400002481c0000000000 [896,57344,1065230,2130440,3670016] fM94
def vL197 := FrontMap.home fM217
def vL198 := FrontMap.home fM53
def vL199 := FrontMap.home fM209
def vL200 := FrontMap.reuse 6442475910 0x1cd0000000000000000000003a020e08e000000000000000000 [6,384,4294983940,4294992132,6442450944] fM14
def vL201 := FrontMap.home fM270
def vL213 := FrontMap.reuse 3728256 0x150093c00130074c0014008380000000000 [896,581760,1065216,2130432] fM69
def vL214 := FrontMap.reuse 3728256 0x4c73400005083800005403c0 [57344,532608,1065216,2130432,3670016] fM36
def vL215 := FrontMap.reuse 5858710 0x40020400000000000160144c001000e00000a0081c0000000000 [1408,90112,532610,1065220,4260880,5857280] fM103
def vL218 := FrontMap.reuse 7987230 0x40c24c00000000000165544c00103ce340000000000000000000 [122880,1064964,2129928,4259856,7872514] fM88
def vL219 := FrontMap.home fM106
def vL220 := FrontMap.home fM188
def vL221 := FrontMap.home fM218
def vL222 := FrontMap.reuse 3728256 0x4c01cd00000000000000000000050020e00000000000054024f000 [896,532608,1065216,2155008,3670016] fM20
def vL224 := FrontMap.reuse 3728256 0x3c038d000000000000000000000240207000000000000540513000 [896,57344,1065216,2130432,3678336] fM20
def vL225 := FrontMap.home fM175
def vL226 := FrontMap.home fM183
def vL227 := FrontMap.reuse 60144451640 0x8c08408a30000000000000000004403c04115c05405801400c0105 [56,229376,8592064520,17184129040,60129542144] fM35
def vL228 := FrontMap.home fM7
def vL229 := FrontMap.home fM4
def vL230 := FrontMap.reuse 158118 0xe00d01100000000000800b00b000000000002001005 [38,10626,16644,155648] fM5
def vL231 := FrontMap.reuse 191406 0xd3ce0112c72c80001410c2000 [46,8322,16644,35720,188416] fM41
def vL232 := FrontMap.reuse 47244820524 0x1518c000009180000000f840000000000 [44,4295147524,8589967368,47244640256] fM11
def vL233 := FrontMap.home fM242
def vL234 := FrontMap.home fM265
def vL235 := FrontMap.home fM243
def vL236 := FrontMap.reuse 30064887576 0x228600000000000000210030000103ce00000a248000000000000 [1792,114688,4294983960,8589967880] fM90
def vL237 := FrontMap.home fM251
def vL238 := FrontMap.home fM122
def vL239 := FrontMap.home fM76
def vL240 := FrontMap.home fM134
def vL241 := FrontMap.home fM190
def vL242 := FrontMap.home fM211
def vL243 := FrontMap.home fM192
def vL244 := FrontMap.reuse 30064887552 0x2229000000000000000000000002020e000021250000000000000 [1792,114688,4294983936,8590049792] fM76
def vL245 := FrontMap.home fM90
def vL246 := FrontMap.home fM58
def vL247 := FrontMap.home fM129
def vL248 := FrontMap.home fM17
def vL249 := FrontMap.home fM227
def vL250 := FrontMap.home fM196
def vL251 := FrontMap.home fM246
def vL252 := FrontMap.reuse 23628178816 0x160144c001000e34000a0081c00000227c0 [1408,90112,5767168,2148016256,23623385344] fM17
def vL253 := FrontMap.reuse 47244823296 0x8e100000044f3800002c0200 [2816,180224,4294983936,34359871488] fM34
def vL254 := FrontMap.reuse 3728256 0x4c01c000000000000000000000050020e00000000000054024f000 [896,57344,532608,2130432] fM7
def vL255 := FrontMap.home fM34
def vL256 := FrontMap.home fM36
def vL257 := FrontMap.reuse 49404373888 0x4c01cd7c00000000005c02d18c050020e80054024f840000000000 [2944,188416,4296032512,8592065024,34368260096,49392123904] fM183
def vL258 := FrontMap.home fM94
def vL259 := FrontMap.home fM103
def vL260 := FrontMap.home fM88
def vL261 := FrontMap.home fM11
def vL262 := FrontMap.home fM235
def vL263 := FrontMap.reuse 49392304174 0x50118c000200e80000300f8400000017c0 [2147663874,4294983684,8589967368,34359869472,49392123904] fM17
def vL264 := FrontMap.home fM291
def vL265 := FrontMap.reuse 58254 0xd3ce0000072480000010c2000 [14,9090,16644,33288,57344] fM45
def vL266 := FrontMap.reuse 48318566445 0x803800020000000000000000000c03e1003000000000140463000 [184320,184365,4294983684,8589967368] fM3
def vL267 := FrontMap.home fM55
def vL268 := FrontMap.reuse 46171077355 0x8c08400232c784000b00000000044d3c0011000000000841840021 [176128,2147491970,8589967915,8589970155] fM30
def vL269 := FrontMap.home fM30
def vL270 := FrontMap.reuse 48318566445 0x8c08600238408600210000000004403ce011000000000000000000 [184320,4294983684,12884951085] fM24
def vL271 := FrontMap.reuse 65498370109 0x8e28600230000000000000000003103ce00c000000000840842021 [118784,4294983684,8589967421,21474918420] fM93
def vL272 := FrontMap.reuse 46171074603 0x8c04407e30000000000000000008403c0061440440011000000000 [2147491842,8589967403,46170898475] fM9
def vL273 := FrontMap.reuse 48318569280 0x2003800080000000000000000002403e10090000000002c0463000 [184320,187200,4294983936,8589967872] fM3
def vL274 := FrontMap.reuse 48318569280 0x8c08600230000000000000000004403ce0110000000002c026000b [184320,4294983936,4294986560,8589967872] fM55
def vL275 := FrontMap.reuse 46171077355 0x8df84002384784002100000000044d3c0011000000000141840005 [176128,2147491970,8589970120,8589970155] fM38
def vL276 := FrontMap.home fM202
def vL277 := FrontMap.reuse 46171077291 0x8df84002300000000084784002144d3c00110000000001410c0000 [43,176128,2147491970,8589970056,8590113416] fM49
def vL278 := FrontMap.reuse 46892497600 0x8df84002384784002100000000044d3c001100000000075984001d [176128,2181046400,8724187840,9311390400] fM38
def vL279 := FrontMap.home fM23
def vL280 := FrontMap.reuse 48318569280 0x8c08600238408600210000000004403ce011000000000000000000 [184320,4294983936,12884953920] fM24
def vL281 := FrontMap.home fM21
def vL282 := FrontMap.home fM164
def vL283 := FrontMap.home fM9
def vL284 := FrontMap.reuse 48318569280 0x8c04408230000000000000000008403c0221440440011000000000 [4294983936,8589970240,48318384960] fM9
def vL285 := FrontMap.home fM292
def vL286 := FrontMap.reuse 49073541120 0x68038001a0000000000000000006c03e101b000000000740463000 [184320,755159040,4362092544,8724185088] fM3
def vL287 := FrontMap.home fM180
def vL288 := FrontMap.home fM42
def vL289 := FrontMap.reuse 48318569280 0x8c08600230000000000000000004403d10110000000002c026000b [184320,4295151872,4295154496,8589967872] fM42
def vL290 := FrontMap.reuse 49073541120 0x8c08600230000000000000000004403d10110000000007406e001d [184320,4362260480,5050126336,8724185088] fM42
def vL291 := FrontMap.home fM14
def vL292 := FrontMap.home fM52
def vL293 := FrontMap.home fM157
def vL294 := FrontMap.reuse 41876093415 0x8c00207e31400020450000000000000003512c00081cb000000000 [39,2496,159744,2147491970,4295127300] fM52
def vL295 := FrontMap.home fM293
def vL296 := FrontMap.home fM294
def vL297 := FrontMap.reuse 50466054191 0x8df8600230000000000000000004403d10110000000001410c2005 [47,188416,4295155716,8589967368,10737459210] fM98
def vL298 := FrontMap.home fM98
def vL299 := FrontMap.reuse 64340865083 0x8e28407c075c0006400000000004503c03400000000001440c0040 [59,241664,989855744,2181046274,8724185096,17448370192] fM200
def vL300 := FrontMap.home fM295
def vL301 := FrontMap.reuse 49073541120 0x8c08600230000000000000000004403ce0110000000007406e001d [184320,4362092544,5049958400,8724185088] fM55
def vL302 := FrontMap.home fM38
def vL303 := FrontMap.reuse 46892497600 0x8c08400232c784000b00000000044d3c0011000000000859840021 [176128,2181046400,9311388160,9311390400] fM30
def vL304 := FrontMap.reuse 56908533109 0x8c00008a300000000000000000044000e4112c000828b140002105 [53,3392,212992,4294983940,17179935760] fM39
def vL305 := FrontMap.reuse 62159818809 0x8e284002300000000085c8400214503c00110000000001440c0000 [57,233472,9546268680,9546469384,17448370192] fM49
def vL306 := FrontMap.reuse 44711448576 0x8c08400230000000000000000004403c0011840840021000000000 [167936,9277833216] fM23
def vL307 := FrontMap.home fM24
def vL308 := FrontMap.reuse 62159687737 0x8c08408a30000000000000000003003c040c0008407211400c0105 [57,102400,9546268680,17448370192] fM21
def vL309 := FrontMap.reuse 46892494848 0x8c08407e30000000000000000004403c0351840840021000000000 [176128,2181046272,37581107200] fM9
def vL310 := FrontMap.reuse 46892494848 0x8c04407e30000000000000000008403c0661440440011000000000 [2181046272,9311387648,46892318720] fM9
def vL311 := FrontMap.reuse 27800080441 0x78084089e0000000000000000004403c04110008407211400c0105 [57,233472,9546268680,17448370192] fM21
def vL312 := FrontMap.home fM281
def vL313 := FrontMap.reuse 50466058286 0x8df8600230000000000000000004403ce0110000000001410c2005 [46,192512,4294983684,8589967368,10737459210] fM216
def vL314 := FrontMap.reuse 48318566400 0x8c08600238408600210000000004403ce011000000000000000000 [184320,4294983680,12884951040] fM24
def vL315 := FrontMap.home fM85
def vL316 := FrontMap.home fM216
def vL317 := FrontMap.home fM92
def vL318 := FrontMap.reuse 249917 0x14015110500008e0000000000000000cf000 [16388,32776,65552,249856] fM2
def vL319 := FrontMap.reuse 67293229 0x14301a00500000000044f00e011000000000000000000 [32776,184320,67125252] fM0
def vL320 := FrontMap.reuse 134410287 0x14015104500008e0000000000000006cf000 [8194,16388,192512,134250504] fM2
def vL321 := FrontMap.reuse 654473703 0x2c700800b00000000044d00e01100000000075901a01d [159783,162240,33562754,67125508] fM18
def vL322 := FrontMap.reuse 44711448617 0x7400218dd00000000014000f445000000000 [167977,8724185096,44023582720] fM1
def vL323 := FrontMap.home fM173
def vL324 := FrontMap.home fM284
def vL325 := FrontMap.home fM71
def vL326 := FrontMap.home fM187
def vL327 := FrontMap.reuse 159783 0x44e000351000000000000000000000000000142000045 [8194,16388,159744] fM16
def vL328 := FrontMap.reuse 49164 0xcf00000000000000008e000000000000000000000 [16388,49152] fM64
def vL329 := FrontMap.home fM67
def vL330 := FrontMap.reuse 44711451241 0x7400218dd00000000014000f445000000000 [167977,8724187720,44023582720] fM1
def vL331 := FrontMap.reuse 184364 0x14300200500000000044f00e011000000000000000000 [16388,32776,184320] fM0
def vL332 := FrontMap.reuse 192559 0x14015104500008e0000000000000000cf000 [8194,16388,32776,192512] fM2
def vL333 := FrontMap.reuse 855641331 0x74501901d00000000070400701c000000000000000000 [51,33554562,268438736] fM0
def vL334 := FrontMap.reuse 192559 0x4403ce0110000000001410c2005 [16388,32776,40970,192512] fM67
def vL335 := FrontMap.home fM126
def vL336 := FrontMap.home fM154
def vL337 := FrontMap.home fM138
def vL338 := FrontMap.reuse 1023660093 0x1400da1050000000004403ce4117406da71d000000000 [249856,67125252,67125309,134250504,268501008] fM63
def vL339 := FrontMap.reuse 62159818809 0x6db0213db00000000075b02345d70402241c [233472,8724185145,17448370192,61203283968] fM62
def vL340 := FrontMap.reuse 1023660085 0x75c6da01d0000000004503ce01175c6da01d1446c2005 [249856,67125252,134250496,134250549,268501008] fM198
def vL341 := FrontMap.reuse 654473664 0x2c700800b00000000044d00e01100000000075901a01d [159744,162240,33562752,67125504] fM18
def vL342 := FrontMap.reuse 62159818809 0x8c08408a30000000000000000004403c04117406c07001400c0105 [57,233472,8724185096,17448370192,61203283968] fM35
def vL343 := FrontMap.reuse 788724672 0x4403ce3516c06c81db7406da65d [192512,33562752,67125504,134253504] fM110
def vL344 := FrontMap.home fM201
def vL345 := FrontMap.reuse 922975680 0x44040e3517007081dc74071a65d [225280,33562752,67125504,268504512] fM110
def vL346 := FrontMap.reuse 44711448576 0x7400118dd0000000006c000f85b000000000 [167936,8724185088,44023582720] fM1
def vL347 := FrontMap.reuse 44711448576 0x75102301d0000000006cf02101b000000000000000000 [167936,8724185088,44023414784] fM0
def vL348 := FrontMap.reuse 51254587392 0x8c08607e30000000000000000004403d13510000000007406da65d [192512,2181046272,4362268672,8724185088,50465865728] fM248
def vL349 := FrontMap.reuse 1023660093 0x75c6da01d0000000004503ce01175c6da01d1440c2005 [61,249856,67125252,134250504,134467592,268501008] fM199
def vL350 := FrontMap.home fM15
def vL351 := FrontMap.reuse 51254583296 0x6803a001a7404630000000000006c03e101b000000000000000000 [188416,4362092544,8724185088,50499428352,50499608576] fM31
def vL352 := FrontMap.reuse 51221032960 0x8e384002300000000000000000044d3ce0110000000007636da01d [192512,8724185088,50465873920,50532999168] fM19
def vL353 := FrontMap.reuse 51254587392 0x8e386002300000000000000000000d3ce0110000000007636e001d [192512,4362092544,8724185088,50566553600] fM32
def vL354 := FrontMap.reuse 889409585 0x44000e41114000010574001a71d000000000 [49,217088,67125248,268501008] fM8
def vL355 := FrontMap.reuse 51254587392 0x68038001a0000000000000000006c03e101b000000000740463000 [192512,755159040,4362092544,8724185088] fM3
def vL356 := FrontMap.reuse 66521911357 0x1400e31050000000004403ce4117406e371d000000000 [249856,8724185096,17448370192,65565376516,65565376573] fM63
def vL357 := FrontMap.home fM257
def vL358 := FrontMap.reuse 49073524736 0x75102301d0000000006cf02101b000000000000000000 [167936,8724185088,48385490944] fM0
def vL359 := FrontMap.reuse 51254587392 0x8c085f0237406d901d0000000004403c00117406d901d000000000 [192512,2181046272,8724185088,50533167104] fM56
def vL360 := FrontMap.reuse 44778573824 0x3a30237404630000000000006c03e101b000000000000000000 [184320,8724185088,44090540032,44090707968] fM6
def vL361 := FrontMap.reuse 51254590400 0x4403ce3512c02481cb7406e365d [3008,192512,8724185600,50532991232,50566553984] fM44
def vL362 := FrontMap.reuse 49073541120 0x7400218dd00000000044000f391000000000 [184320,8724185088,48519757824] fM1
def vL363 := FrontMap.home fM6
def vL364 := FrontMap.reuse 66521911296 0x8e38630230000000000000000000103ce01175c6e3000000000000 [249856,8724185088,65565376512,65833877504] fM28
def vL365 := FrontMap.reuse 66521911357 0x8c08630230000000000000000004403ce4117406e371d1400c2105 [61,249856,956534841,8724185096,17448370192] fM259
def vL366 := FrontMap.home fM48
def vL367 := FrontMap.reuse 788724672 0x4403ce3512c02481cb7406da65d [3008,192512,67125504,100688256,134251008] fM44
def vL368 := FrontMap.home fM278
def vL369 := FrontMap.reuse 49073541120 0x68038069a74046369d0000000006c03e169b000000000000000000 [184320,4362092544,13086277632,48318382080] fM15
def vL370 := FrontMap.reuse 755159040 0x74001b69d00000000044000f391000000000 [184320,134250496,201375744] fM1
def vL371 := FrontMap.home fM31
def vL372 := FrontMap.reuse 1023660093 0x4403ce4117406da71d1400c2105 [61,249856,67125252,134250504,335626260] fM127
def vL373 := FrontMap.reuse 1023660093 0x4403ce4117406da71d1400c2105 [61,249856,67125252,134250504,402751512] fM109
def vL374 := FrontMap.home fM136
def vL375 := FrontMap.reuse 66387693568 0x8c08608a30000000000000000004403ce41174001a71d000000000 [249856,4362092544,8589967360,17448370176,65498251264,66387443712] fM244
def vL376 := FrontMap.reuse 43167961088 0x8c08400230000000000000000004403ce0110000000006006da000 [184320,8724185088,42949672960,43100835840] fM3
def vL377 := FrontMap.reuse 46892486656 0x74075b65d0008e100000000000000044f000 [167936,2181038080,8724185088,46170898432] fM2
def vL378 := FrontMap.home fM118
def vL379 := FrontMap.home fM258
def vL380 := FrontMap.home fM296
def vL381 := FrontMap.reuse 195567 0x1400c80450000000004403ce3512c02481cb000000000 [8322,16644,16687,33288,192512] fM63
def vL382 := FrontMap.reuse 195567 0x45100e3510000000002d10081cb24f002049 [8322,16644,33327,192512] fM62
def vL383 := FrontMap.reuse 195567 0x2c724800b00000000044d3ce0112c724800b141242005 [8322,16644,33288,33327,192512] fM198
def vL384 := FrontMap.reuse 44711451200 0x2c00218cb00000000074000f45d000000000 [688033792,8724185600,44023582720] fM1
def vL385 := FrontMap.home fM0
def vL386 := FrontMap.home fM64
def vL387 := FrontMap.reuse 44023585344 0x2c00118cb00000000024000f849000000000 [167936,8589967872,44023582720] fM1
def vL388 := FrontMap.reuse 44023585280 0x2d102300b00000000024f021009000000000000000000 [167936,8589967872,44023414784] fM0
def vL389 := FrontMap.home fM282
def vL390 := FrontMap.home fM297
def vL391 := FrontMap.reuse 195567 0x2c724800b00000000044d3ce0112c724800b1410c2005 [47,8322,16644,33288,192512,193032] fM199
def vL392 := FrontMap.home fM63
def vL393 := FrontMap.reuse 788724672 0x45100e3510000000002d10081cb74f01a65d [192512,33562752,67125504,788562432] fM62
def vL394 := FrontMap.home fM111
def vL395 := FrontMap.reuse 922975680 0x45100e3510000000002d10081cb75001a65d [225280,33562752,67125504,922813440] fM62
def vL396 := FrontMap.reuse 50466061295 0x1400e30450000000004403ce3512c02631cb000000000 [192512,2147491970,8589967880,50465882372,50465882415] fM63
def vL397 := FrontMap.reuse 65498488640 0x2400213c928000040a2c002344b000000000 [233472,8589967872,17179935744,65498251520] fM8
def vL398 := FrontMap.reuse 48318569280 0x2c00118cb00000000024000f849000000000 [184320,8589967872,48318566656] fM1
def vL399 := FrontMap.reuse 44023601984 0x3a30232c04630000000000002403e1009000000000000000000 [184320,8589967872,44023431424,44023599360] fM6
def vL400 := FrontMap.reuse 50466061248 0x8e386302300000000000000000000d3ce0112c7263000000000000 [192512,8589967872,50465882368,50465890688] fM28
def vL401 := FrontMap.reuse 48318569216 0x2c00218cb00000000044000f391000000000 [184320,8589967872,48318432000] fM1
def vL402 := FrontMap.reuse 13958830656 0x8600202c02600000000000004403ce011000000000000000000 [184320,8589967872,13958660096,13958693376] fM6
def vL403 := FrontMap.home fM28
def vL404 := FrontMap.home fM259
def vL405 := FrontMap.reuse 50466059200 0x8df86302318726300000000000044d3ce011000000000000000000 [2147491968,8589967872,50465866688,50465882368] fM48
def vL406 := FrontMap.home fM35
def vL407 := FrontMap.home fM127
def vL408 := FrontMap.home fM109
def vL409 := FrontMap.reuse 48318569280 0x2003802082c046320b0000000002403e1209000000000000000000 [184320,4294983936,12884951808,48318382080] fM15
def vL410 := FrontMap.reuse 187200 0x2c000920b00000000044000f391000000000 [33280,49920,184320] fM1
def vL411 := FrontMap.reuse 47244827456 0x8c08600232c02480000000000004403ce011000000000000000000 [184320,4294983936,8589967872,12884951808,47244640256] fM31
def vL412 := FrontMap.home fM253
def vL413 := FrontMap.reuse 253821 0x4403ce4112c024828b1400c2105 [61,16644,33288,99864,249856] fM109
def vL414 := FrontMap.home fM275
def vL415 := FrontMap.home fM244
def vL416 := FrontMap.reuse 48318569280 0x8c08400230000000000000000004403ce0110000000002c0248000 [184320,8589967872,44023585344,48318382080] fM3
def vL417 := FrontMap.reuse 46171077312 0x2400213c91c00003472c002344b000000000 [176128,2147491968,8589967872,46170898432] fM8
def vL418 := FrontMap.home fM271
def vL419 := FrontMap.reuse 162214 0x2c700800b00000000044d00e011000000000141002005 [8322,16644,159744,162176] fM18
def vL420 := FrontMap.home fM260
def vL421 := FrontMap.home fM110
def vL422 := FrontMap.reuse 253821 0x1402421050000000004403ce4112c024828b000000000 [16644,33288,36680,66576,249856] fM201
def vL423 := FrontMap.home fM18
def vL424 := FrontMap.reuse 44023582761 0x1400118c50000000000c000f843000000000 [167936,8589967368,44023582720] fM1
def vL425 := FrontMap.reuse 44023582761 0x1510230050000000000cf021003000000000000000000 [167936,8589967368,44023414784] fM0
def vL426 := FrontMap.home fM248
def vL427 := FrontMap.home fM298
def vL428 := FrontMap.home fM101
def vL429 := FrontMap.reuse 66521911357 0x8e28600230000000000000000004503ce01175c6da01d1440da005 [249856,4362092548,5318393860,8724185096,17448370192,65498251264] fM260
def vL430 := FrontMap.reuse 1023660093 0x7403dc69d440450391140444085 [249856,67125252,268501008,1023442952] fM110
def vL431 := FrontMap.reuse 1023660093 0x1406c21050000000004403ce4117406da71d000000000 [249856,67125252,134250504,268501008,1023442952] fM201
def vL432 := FrontMap.home fM204
def vL433 := FrontMap.reuse 50466058286 0x803a00021404630000000000000c03e1003000000000000000000 [192512,4294983684,8589967368,50465873922,50466058242] fM31
def vL434 := FrontMap.reuse 50466058287 0x8e384002300000000000000000044d3ce0110000000001630c2005 [192512,8589967368,50465873922,50465890310] fM19
def vL435 := FrontMap.reuse 16106319919 0x803800020000000000000000000c03e100300000000014045f000 [184365,192512,4294983684,8589967368] fM3
def vL436 := FrontMap.reuse 253821 0x3ce4112c024828b1400c2105 [3904,3965,16644,33288,66576] fM177
def vL437 := FrontMap.reuse 59978550775 0x75c01a65d0000000000000000002ca0081cb1440028c5 [3520,922746880,4362076420,17448305680,59089354882] fM101
def vL438 := FrontMap.reuse 50466061295 0x8c08637e31400e30450000000004403ce3512c00231cb000000000 [192512,2147491970,8589967880,50465882372,50465885124] fM257
def vL439 := FrontMap.reuse 48318550061 0x1510230050000000000cf021003000000000000000000 [167936,8589967368,48318382084] fM0
def vL440 := FrontMap.reuse 48318566445 0x1400118c50000000000c000f843000000000 [184320,8589967368,48318566404] fM1
def vL441 := FrontMap.reuse 48318566413 0x3a30230004630000000000000c03e1003000000000000000000 [184320,8589967368,48318398468,48318566404] fM6
def vL442 := FrontMap.reuse 50466061295 0x4403ce3512c02481cb1400e3045 [3008,192512,8589967880,50465882372,50465890694] fM44
def vL443 := FrontMap.reuse 39728631853 0x14302300500000000044f00e011000000000000000000 [32776,184320,39728463876] fM0
def vL444 := FrontMap.reuse 48318566445 0x1400218c500000000044000f391000000000 [184320,8589967368,48318431244] fM1
def vL445 := FrontMap.reuse 48318435369 0x8630231400e30000000000003003ce00c000000000000000000 [53248,8589967368,48318398464,48318431240] fM6
def vL446 := FrontMap.home fM169
def vL447 := FrontMap.home fM148
def vL448 := FrontMap.reuse 65498501181 0x8e38600230000000000000000000103ce0110000000001630e0005 [249856,4294983684,8589967368,65498333204] fM32
def vL449 := FrontMap.home fM279
def vL450 := FrontMap.home fM167
def vL451 := FrontMap.home fM162
def vL452 := FrontMap.reuse 65498501181 0x8c08600230000000000000000004403ce011000000000140842005 [151589,249856,4294983684,8589967368] fM65
def vL453 := FrontMap.home fM65
def vL454 := FrontMap.reuse 889192501 0x75c00069d000000000000000000000000000144000085 [67108868,268435472,889192448] fM16
def vL455 := FrontMap.reuse 65498501180 0x8c08408e31400c28c50000000004403ce8d1000000000000000000 [4294983684,8589967368,65498316816,65498501136] fM15
def vL456 := FrontMap.reuse 65498501180 0x803a00021404630000000000000c03e1003000000000000000000 [249856,4294983684,8589967368,65498316816,65498501136] fM31
def vL457 := FrontMap.home fM19
def vL458 := FrontMap.home fM32
def vL459 := FrontMap.reuse 65498501181 0x803800020000000000000000000c03e1003000000000140463000 [184365,249856,4294983684,8589967368] fM3
def vL460 := FrontMap.home fM177
def vL461 := FrontMap.home fM280
def vL462 := FrontMap.home fM44
def vL463 := FrontMap.home fM223
def vL464 := FrontMap.reuse 48318566445 0x803800821404630850000000000c03e1083000000000000000000 [184320,4294983684,12884951052,48318382080] fM15
def vL465 := FrontMap.reuse 184365 0x14000308500000000044000f391000000000 [32776,49164,184320] fM1
def vL466 := FrontMap.reuse 48318566445 0x8c08600231400c20000000000004403ce011000000000000000000 [184320,4294983684,8589967368,12884951052,48318382080] fM31
def vL467 := FrontMap.reuse 253821 0x4403ce4112c024828b1400c2105 [3904,16644,33288,83220,249856] fM44
def vL468 := FrontMap.reuse 253821 0x4403ce4112c024828b1400c2105 [3904,16644,33288,99864,249856] fM223
def vL469 := FrontMap.home fM16
def vL470 := FrontMap.home fM3
def vL471 := FrontMap.reuse 50466058287 0x8c08607e31400c20450000000004403ce351000000000000000000 [192512,2147491842,4294983684,41876090919,50465865728] fM118
def vL472 := FrontMap.reuse 184365 0x14300200500000000044f00e011000000000000000000 [16388,32776,184320] fM0
def vL473 := FrontMap.home fM51
def vL474 := FrontMap.reuse 195566 0x2c724800b00000000044d3ce000000000000141242005 [8322,16644,33326,35784,192512] fM70
def vL475 := FrontMap.home fM70
def vL476 := FrontMap.home fM12
def vL477 := FrontMap.reuse 162240 0x2c700800b00000000044d00e011000000000000000000 [8320,16640,159744] fM0
def vL478 := FrontMap.reuse 46171077355 0x8df84002300000000000000000044d3c00112cb24000b1410c0005 [43,176128,2147494594,8589967880,46170898432] fM97
def vL479 := FrontMap.reuse 47244827456 0x8400230000000000000000004403ce0110000000002c024800b [184320,4294983936,4294986560,8589967872,47244640256] fM51
def vL480 := FrontMap.home fM151
def vL481 := FrontMap.reuse 134254591 0x3c00006ca6c81db1446c8045 [130,260,1040,32768,134254536] fM26
def vL482 := FrontMap.reuse 36863 0x3c00002ca2c81cb1442c8045 [130,260,1040,32768,36808] fM26
def vL483 := FrontMap.home fM165
def vL484 := FrontMap.reuse 36863 0x3c00002cb2c828b1412c2105 [260,1040,32768,36808,36810] fM68
def vL485 := FrontMap.home fM26
def vL486 := FrontMap.home fM68
def vL487 := FrontMap.reuse 956538489 0x75d6c001d0000000004503c00110000000001442c0005 [233472,134254152,134254201,956367888] fM12
def vL488 := FrontMap.reuse 162752 0x44e00d0110000000002c800700b000000000000000000 [3008,8320,16640] fM0
def vL489 := FrontMap.home fM247
def vL490 := FrontMap.home fM132
def vL491 := FrontMap.reuse 620974132 0xe01001100000000001a01d01d000000000002004005 [52,217088,67125252,620822544] fM5
def vL492 := FrontMap.home fM153
def vL493 := FrontMap.home fM143
def vL494 := FrontMap.reuse 195567 0x2cb2c800b00000000044d3ce0110000000001410c2000 [47,16644,35784,43978,192512] fM79
def vL495 := FrontMap.home fM81
def vL496 := FrontMap.home fM250
def vL497 := FrontMap.reuse 253821 0x2cb2c800b0000000004503ce0110000000001440c2000 [61,16644,36680,102232,249856] fM79
def vL498 := FrontMap.home fM41
def vL499 := FrontMap.reuse 122685 0x103ce00c2ca2c80001440c2000 [61,16644,36616,66576,118784] fM41
def vL500 := FrontMap.reuse 50466061248 0x2c03e120b440463391000000000 [4294983936,8589970368,50465874048,50466058368] fM81
def vL501 := FrontMap.reuse 50466061248 0x2c83e100b44e44d011000000000 [192512,8589970368,50465874048,50465890688] fM43
def vL502 := FrontMap.home fM43
def vL503 := FrontMap.home fM163
def vL504 := FrontMap.home fM210
def vL505 := FrontMap.reuse 654313920 0x2c700020b00000000000000000000000000075900069d [2496,33554560,67109120] fM16
def vL506 := FrontMap.reuse 31207 0xe00d00c00000000000800b00b000000000002001005 [39,10690,16644,28672] fM5
def vL507 := FrontMap.home fM240
def vL508 := FrontMap.reuse 788724608 0x2c76c800b00000000044d3ce0000000000007596da01d [192512,33562752,67125504,134253440,788562432] fM70
def vL509 := FrontMap.reuse 195567 0x2c924800b00000000044d3ce0110000000001410c2000 [47,16644,35784,41610,192512] fM57
def vL510 := FrontMap.reuse 253821 0x2ca28800b0000000004503ce0110000000001440c2000 [61,16644,36680,99864,249856] fM57
def vL511 := FrontMap.home fM104
def vL512 := FrontMap.home fM97
def vL513 := FrontMap.reuse 788721664 0x74075165d00068e0000000000000006cf000 [192512,33562624,67125248,134250496] fM2
def vL514 := FrontMap.home fM130
def vL515 := FrontMap.home fM172
def vL516 := FrontMap.reuse 654473664 0x700800b00000000000d01101100000000001901a01d [2496,33562752,67268864,654311424] fM5
def vL517 := FrontMap.reuse 195567 0x4403d13512c02cf1cb140002045 [47,8322,33024,35784,192772] fM102
def vL518 := FrontMap.home fM80
def vL519 := FrontMap.reuse 352538677 0x1c01a018000000000010011011000000000004002005 [53,67325956,268501008,352321536] fM5
def vL520 := FrontMap.home fM5
def vL521 := FrontMap.reuse 922972215 0x45101035100000000075a01c65d000000000142004045 [55,33562626,67334148,268501008,922746880] fM104
def vL522 := FrontMap.home fM27
def vL523 := FrontMap.home fM299
def vL524 := FrontMap.reuse 162279 0x2c700800b00000000044d011011000000000141002005 [39,2275,2496,8322] fM27
def vL525 := FrontMap.home fM276
def vL526 := FrontMap.home fM96
def vL527 := FrontMap.reuse 922972183 0x1c01a65d000000000450011351000000000004002040 [23,225280,33562626,67334148,268501008,922746880] fM96
def vL528 := FrontMap.reuse 922972215 0x1c01a65d000000000450011351000000000144002045 [55,225280,33562626,67334148,268501008,922746880] fM96
def vL529 := FrontMap.reuse 61203521088 0x8e28400230000000002cb24000b4503c0011000000000000000000 [233472,8589967872,17179938368,61203283968] fM50
def vL530 := FrontMap.reuse 62159818752 0x8e284002300000000075d6c001d4503c0011000000000000000000 [233472,8724185088,18136236032,61203283968] fM50
def vL531 := FrontMap.home fM273
def vL532 := FrontMap.home fM249
def vL533 := FrontMap.reuse 49073541120 0x8400230000000000000000004403ce0110000000007406da01d [184320,4362092544,5049958400,8724185088,48318382080] fM51
def vL534 := FrontMap.home fM254
def vL535 := FrontMap.home fM123
def vL536 := FrontMap.home fM79
def vL537 := FrontMap.reuse 1023660032 0x4503ce01175c75a01d000000000 [249856,67125248,335626240,1023442944] fM43
def vL538 := FrontMap.home fM83
def vL539 := FrontMap.reuse 922746935 5409706245 [33554434,67108868,268435472,922746880] fM59
def vL540 := FrontMap.home fM189
def vL541 := FrontMap.home fM57
def vL542 := FrontMap.reuse 62159818809 0x8e28400230000000000000000004503c001175d6c001d1440c0005 [57,233472,8724185096,18136236048,61203283968] fM97
def vL543 := FrontMap.home fM60
def vL544 := FrontMap.home fM178
def vL545 := FrontMap.home fM208
def vL546 := FrontMap.reuse 50466058240 0x8df8408e300000000000000000044d3c08d1000000380000000000 [16384,2147491840,8589967360,50465882112] fM60
def vL547 := FrontMap.home fM91
def vL548 := FrontMap.reuse 65498505024 0x8c08638e30000000000000000004403ce4112c024828b000000000 [3904,249856,8589967872,65498267904,65498334464] fM91
def vL549 := FrontMap.home fM300
def vL550 := FrontMap.home fM139
def vL551 := FrontMap.home fM119
def vL552 := FrontMap.home fM59
def vL553 := FrontMap.home fM135
def vL554 := FrontMap.home fM156
def vL555 := FrontMap.reuse 61203521145 0x8e28400230000000002ca24000b4503c00110000000000040c0005 [57,3705,233472,8589967880,17179935760] fM121
def vL556 := FrontMap.home fM181
def vL557 := FrontMap.reuse 50478382016 0x8c08607c00000000005c05544c04403ce3402c02481c0000000000 [3008,192512,12320768,2148016256,4296032512,8592065024] fM183
def vL558 := FrontMap.home fM121
def vL559 := FrontMap.reuse 61218459673 0x8c08400235d68400170000000004503c0011000000000844840021 [233472,8592064537,8604909593,17184129040] fM30
def vL560 := FrontMap.home fM93
def vL561 := FrontMap.reuse 46171077355 0x8df84002300000000084784002144d3c0011000000000141140005 [43,176128,2147491970,8589970155] fM84
def vL562 := FrontMap.reuse 46171077355 0x8c084002300000000084784002144d3c00110000000001410c0005 [43,176128,2147491970,8589970120,8589970155] fM114
def vL563 := FrontMap.reuse 48318544879 0x8c000082300000000000000000084000722144000d391140001085 [47,8322,159744,4294983940,8589937608] fM39
def vL564 := FrontMap.reuse 46171077355 0x8df84002300000000084784002144d3c00110000000001410c0000 [43,176128,2147491970,8589970120,8590113480] fM49
def vL565 := FrontMap.reuse 46182349504 0x8df84002384784002100000000044d3c00110000000005d3840017 [176128,2148016256,8592067264,8601242304] fM38
def vL566 := FrontMap.reuse 46171077355 0x8c08407e30000000000000000004403c03510008401e11400c0045 [43,176128,2147491970,8589970120] fM21
def vL567 := FrontMap.reuse 61203521088 0x8c08408a30000000000000000004403c0411840840021000000000 [233472,17179935744,52613550080] fM9
def vL568 := FrontMap.home fM277
def vL569 := FrontMap.home fM120
def vL570 := FrontMap.home fM186
def vL571 := FrontMap.home fM205
def vL572 := FrontMap.home fM84
def vL573 := FrontMap.home fM114
def vL574 := FrontMap.reuse 45108476608 0x8c08400232c784000b00000000030d3c000c000000000853840021 [45056,2148016256,8601240064,8601242304] fM30
def vL575 := FrontMap.home fM49
def vL576 := FrontMap.reuse 44034330624 0x8c08400230000000000000000004403c0011840840021000000000 [167936,8600715264] fM23
def vL577 := FrontMap.reuse 48330362925 0x8600230000000000000000004403ce0110000000000000c2005 [45,184320,8601763848,12896747532] fM85
def vL578 := FrontMap.home fM225
def vL579 := FrontMap.reuse 61218459704 0x8c08408a30000000000000000004403c04110008405a11400c0105 [56,233472,8604909576,17184129040] fM21
def vL580 := FrontMap.reuse 46182346752 0x8c08407e30000000000000000004403c0351840840021000000000 [176128,2148016128,37581107200] fM9
def vL581 := FrontMap.reuse 46182346752 0x8c04407e30000000000000000008403c04e1440440011000000000 [2148016128,8601239552,46182170624] fM9
def vL582 := FrontMap.home fM142
def vL583 := FrontMap.home fM238
def vL584 := FrontMap.reuse 46171074603 0x8407e30000000000000000004403c03510000000001400c0045 [43,2147491842,8589967368,46170898475] fM92
def vL585 := FrontMap.reuse 14421495 0x4c11c00130000000005c52c0017502200014000000000004280016 [55,3575,524418,1048836,4195344] fM107
def vL586 := FrontMap.reuse 48330362925 0x5c50118d750200e81454300f855000000000 [45,184365,4296032260,8592064520,48318382080] fM116
def vL587 := FrontMap.reuse 41886157248 0x5c05cb8d70004c7000000000000000508000 [2496,2148008064,4296016128,41875931136] fM2
def vL588 := FrontMap.reuse 46182346752 0x5c05d54d70008e100000000000000044f000 [176128,2148016128,8592064512,46170898432] fM2
def vL589 := FrontMap.reuse 61218459705 0x5550213d50000000005d5023457584022416 [233472,8592064569,17184129040,61203283968] fM62
def vL590 := FrontMap.home fM261
def vL591 := FrontMap.reuse 10385856 0x44000e3515c00144c02c00081cb000000000 [159744,162240,532608,1065216] fM29
def vL592 := FrontMap.home fM262
def vL593 := FrontMap.home fM252
def vL594 := FrontMap.home fM182
def vL595 := FrontMap.reuse 52626395185 0x50118c0000000000000000000584010896 [49,200704,17184129040,52613349425] fM10
def vL596 := FrontMap.reuse 12516288 0x5405473d50002000005c0553457000000000 [256,192512,532608,2132928] fM47
def vL597 := FrontMap.home fM158
def vL598 := FrontMap.reuse 61218463296 0x8518d700000000084084f861580290896 [233472,8592068160,17184130048,61205417536] fM72
def vL599 := FrontMap.reuse 15711936 0x150164c000000000000000000044f010351 [241664,2133696,2666176,4260864] fM10
def vL600 := FrontMap.home fM99
def vL601 := FrontMap.reuse 12323776 0x5d4013017000000000548007015000000000000000000 [524416,1048832,2100160] fM0
def vL602 := FrontMap.reuse 14422015 0x4c01c00530000000000000000005002000945c02c0140580280116 [63,4040,524418,1048836,4195344] fM35
def vL603 := FrontMap.reuse 14118967 0x50000e0945c000d157580010116 [55,8194,225280,1064964,4259856] fM13
def vL604 := FrontMap.reuse 50478189504 0x8c08408e30000000005c08408d7500200814840840861000000000 [4296016128,8592034752,50468490176] fM40
def vL605 := FrontMap.home fM40
def vL606 := FrontMap.home fM124
def vL607 := FrontMap.reuse 14110773 0x5c501101750200e014000000000584010016 [53,1064964,4259856,13893685] fM99
def vL608 := FrontMap.reuse 48330181485 0x210058c0000000000000000000508002814 [45,4296016132,8592034632,48320482120] fM10
def vL609 := FrontMap.home fM185
def vL610 := FrontMap.home fM215
def vL611 := FrontMap.home fM150
def vL612 := FrontMap.reuse 67662254079 0x8c18400230000000005c5840017502200014840840021584280016 [63,13893685,4296016132,8592035784,17184064528] fM185
def vL613 := FrontMap.reuse 11451072 0x4c05404d30000000005c05404d74403c0351540540555000000000 [176128,2132672,2665152] fM40
def vL614 := FrontMap.reuse 14417975 0x140164c0000000000000000000142004045 [55,1048580,1572870,4194320] fM10
def vL615 := FrontMap.reuse 14417975 0x160144c0000000000000000000144002045 [55,1048580,4194320,4718610] fM10
def vL616 := FrontMap.home fM72
def vL617 := FrontMap.reuse 12323823 0x4c05480130000000005c05540175002140145405480151400c2005 [47,1048836,2624458,3148748] fM113
def vL618 := FrontMap.home fM206
def vL619 := FrontMap.home fM255
def vL620 := FrontMap.home fM220
def vL621 := FrontMap.home fM193
def vL622 := FrontMap.home fM144
def vL623 := FrontMap.reuse 14643255 0x50000e0945c000d157580010116 [55,225280,532482,1064964,4259856] fM13
def vL624 := FrontMap.home fM222
def vL625 := FrontMap.reuse 15711936 0x150164c000000000000000000044f010351 [241664,2133696,2666176,4260864] fM10
def vL626 := FrontMap.reuse 14110741 0x5c001101750200e014000000000584010016 [21,217088,1064964,9850885] fM46
def vL627 := FrontMap.reuse 15711936 0x5400073d55800004165c0013457000000000 [241664,532608,2133696,4260864] fM8
def vL628 := FrontMap.reuse 61218463353 0x8c08408a30000000000000000004403c04115c05405801400c0105 [57,233472,8592068168,17184130064,61203283968] fM35
def vL629 := FrontMap.reuse 65514246013 0x5c55408d7502200814543540855584540896 [61,4296016132,8592035656,25776099160,65498251264] fM262
def vL630 := FrontMap.reuse 65514246013 0x5c55408d7502200814543540855584580896 [61,4296016132,17184064528,25776099160,65498251264] fM252
def vL631 := FrontMap.reuse 12483520 0x5d4013017000000000548007015000000000000000000 [532608,1065216,2100160] fM0
def vL632 := FrontMap.home fM10
def vL633 := FrontMap.reuse 44034333248 0x5c00118d700000000054000f855000000000 [167936,8592067136,44023582720] fM1
def vL634 := FrontMap.reuse 16244597 0x54000a2155c0010517140004085 [53,249856,1065220,2133824,4260880] fM13
def vL635 := FrontMap.reuse 15179321 0x5962800160000000004503c0011000000000144540005 [233472,2133512,2133561,4260880] fM12
def vL636 := FrontMap.home fM46
def vL637 := FrontMap.reuse 15994749 0x1450c0005000000000502200014000000000584540016 [61,1048836,2101064,6295384] fM12
def vL638 := FrontMap.reuse 50478189504 0x5d4023017000000000548021015000000000000000000 [4296016128,8592034752,50466390144] fM0
def vL639 := FrontMap.reuse 63366237888 0x5610170155e30170170000000005a2013016 [19332072576,25776099008,63350767616] fM33
def vL640 := FrontMap.reuse 44034333248 0x5d102301700000000054f021015000000000000000000 [167936,8592067136,44023414784] fM0
def vL641 := FrontMap.reuse 46182349504 0x5c05d58d70004c700000000000000044f000 [176128,2148016256,8592067264,46170898432] fM2
def vL642 := FrontMap.home fM301
def vL643 := FrontMap.reuse 12516296 0x5405472150003c00005c0553517000000000 [192512,532608,1065216,2132936] fM47
def vL644 := FrontMap.reuse 14143541 0x50000e0945c000f157580010116 [53,32768,249856,1064964,4259856] fM13
def vL645 := FrontMap.reuse 14111029 0x44000e4115c0008597140002105 [53,256,217088,1065220,4259856] fM13
def vL646 := FrontMap.reuse 15711936 0x5400073d55800004165c0013457000000000 [241664,532608,2133696,4259840] fM8
def vL647 := FrontMap.home fM239
def vL648 := FrontMap.home fM231
def vL649 := FrontMap.home fM170
def vL650 := FrontMap.reuse 16519159 0x5d60144d700000000054a0081d5144002045 [55,524418,2101184,4195344,15470323] fM160
def vL651 := FrontMap.home fM213
def vL652 := FrontMap.reuse 14421495 0x5960072160000000005d6013517144001085 [55,524418,1048836,4197840] fM62
def vL653 := FrontMap.reuse 14421495 0x4c11c00130000000005c52c0017502200014000000000584580016 [55,524418,1048836,4195344,4197840] fM261
def vL654 := FrontMap.reuse 44034330624 0x5c00118d700000000054000f855000000000 [167936,8592064512,44023582720] fM1
def vL655 := FrontMap.reuse 10226112 0x5d40130170000000002c800700b000000000000000000 [2496,524416,1048832] fM0
def vL656 := FrontMap.home fM166
def vL657 := FrontMap.home fM113
def vL658 := FrontMap.home fM302
def vL659 := FrontMap.reuse 14110773 0x5d6014017510014014000000000144002005 [53,1265668,4259856] fM61
def vL660 := FrontMap.home fM61
def vL661 := FrontMap.home fM303
def vL662 := FrontMap.reuse 25776197440 0x5610003d50000000000000000000000000005a2000416 [98560,8592068416,25769803776] fM16
def vL663 := FrontMap.reuse 14635063 0x160144c0000000000000000000144002045 [55,1265668,4259856,4784146] fM10
def vL664 := FrontMap.reuse 14110773 0x5d6014017510014014000000000144002005 [53,4259856,12845105] fM33
def vL665 := FrontMap.reuse 14643255 0x5d60144d7510014354000000000004002045 [55,1273860,4259856,4792338] fM112
def vL666 := FrontMap.home fM33
def vL667 := FrontMap.reuse 14110773 0x5d4016017590016016000000000142004005 [53,1265668,9850917] fM33
def vL668 := FrontMap.home fM112
def vL669 := FrontMap.reuse 65514491965 0x8e28400230000000005d65400175103c00140000000000040c0005 [61,4296265732,17184129040,25776193560,65498251264] fM107
def vL670 := FrontMap.reuse 10226151 0x2c000720b1400000855c0013517000000000 [39,2496,524418,1048836] fM8
def vL671 := FrontMap.reuse 13897077 0x5d40160172c800a00b000000000142004005 [3392,1048836,4195344,13897024] fM46
def vL672 := FrontMap.home fM168
def vL673 := FrontMap.home fM1
def vL674 := FrontMap.home fM274
def vL675 := FrontMap.reuse 48330362880 0x50000e8145c00118c054000f855000000000 [184320,4296032256,12888096768,48318382080] fM29
def vL676 := FrontMap.home fM267
def vL677 := FrontMap.home fM116
def vL678 := FrontMap.home fM107
def vL679 := FrontMap.home fM160
def vL680 := FrontMap.reuse 61218459648 0x5d102301700000000054f021015000000000590022016 [233472,8592064512,44034330624,61203283968] fM18
def vL681 := FrontMap.reuse 253821 0x2ca24800b0000000004503ce0110000000001440c2005 [61,3904,16644,33288,66576] fM258
def vL682 := FrontMap.reuse 187245 0x1400030852c000920044000f391000000000 [45,16644,33288,184365] fM29
def vL683 := FrontMap.reuse 14421495 0x2005000880000000000000000001c04c00472c05c014028058010a [55,524418,1048836,4195344,14417920] fM35
def vL684 := FrontMap.reuse 41886157248 0x2c02d78cb0002140000000000000001d3000 [10223616,2148008064,4296016128,41875931136] fM2
def vL685 := FrontMap.reuse 13958826752 0x7808400000000000000000000004403ce0002c0248000000000000 [180224,4294983936,8589967872,13958643712] fM4
def vL686 := FrontMap.home fM8
def vL687 := FrontMap.home fM269
def vL688 := FrontMap.home fM62
def vL689 := FrontMap.reuse 48318569280 0x2402610094403ce0110000000002c026300b [184320,8589967872,48318398720] fM82
def vL690 := FrontMap.reuse 48318569280 0x44044e0112403e10090000000002c046300b [16384,184320,8589967872,48318398720] fM75
def vL691 := FrontMap.home fM191
def vL692 := FrontMap.reuse 50465930176 0x8e386302300000000000000000000d3ce00c2c7263000000000000 [61440,8589967872,50465882368,50465890688] fM28
def vL693 := FrontMap.reuse 50466061248 0x8df8630232c726300000000000044d3ce011000000000000000000 [2147491968,8589967872,50465868736,50465882368] fM48
def vL694 := FrontMap.home fM212
def vL695 := FrontMap.home fM29
def vL696 := FrontMap.reuse 10226112 0x2c700800b0000000005d3014017000000000000000000 [524416,1048832,10223616] fM0
def vL697 := FrontMap.home fM304
def vL698 := FrontMap.reuse 48318550061 0x1401430850008e100000000000000044f000 [167936,4294967300,8589967368,48318382080] fM2
def vL699 := FrontMap.home fM245
def vL700 := FrontMap.reuse 11980845 0x3820021404420000000000005c03d4017000000000000000000 [184320,1064964,1232900,11829256] fM6
def vL701 := FrontMap.reuse 12323823 0x2c700800b0000000005d3014017000000000141002005 [524418,1048836,12321288,12323784] fM18
def vL702 := FrontMap.home fM224
def vL703 := FrontMap.home fM232
def vL704 := FrontMap.home fM75
def vL705 := FrontMap.reuse 11980845 0x14001708500000000044000f391000000000 [184320,11829256,11845644] fM1
def vL706 := FrontMap.reuse 11980845 0x5020021405c20000000000004403ce011000000000000000000 [184320,1064964,11829256,11845644] fM6
def vL707 := FrontMap.home fM305
def vL708 := FrontMap.home fM176
def vL709 := FrontMap.reuse 15175737 0x1510040050000000005cf016017000000000000000000 [233472,4259856,14974984] fM0
def vL710 := FrontMap.reuse 48330362924 0x1400218c500000000044000f391000000000 [184320,8601763848,48330227724] fM1
def vL711 := FrontMap.reuse 48330362925 0x8630231405e30000000000004403ce011000000000000000000 [184320,8601763848,48319447044,48330227724] fM6
def vL712 := FrontMap.reuse 48330362925 0x1400118c50000000005c000f857000000000 [184320,8601763848,48319614980] fM1
def vL713 := FrontMap.home fM82
def vL714 := FrontMap.reuse 12382255 0x30030e00c5c03d44d7000000000140302045 [532482,1064964,12320815,12353544] fM87
def vL715 := FrontMap.reuse 16240701 0x1045820040000000000000000000103ce0110000000001445c2005 [249856,1064964,5324820,16023560] fM32
def vL716 := FrontMap.home fM87
def vL717 := FrontMap.home fM226
def vL718 := FrontMap.home fM237
def vL719 := FrontMap.reuse 16240701 0x1005800040000000000000000004403ce0110000000001405c2000 [249856,4259856,15175737,16023560] fM3
def vL720 := FrontMap.reuse 15642683 0x14015704500011600000000000000044f000 [176128,532482,4194320,15499272] fM2
def vL721 := FrontMap.reuse 50466058287 0x8c08408e31400c28c50000000004403ce8d1000000000000000000 [4294983684,8589967368,50465873922,50466058242] fM15
def vL722 := FrontMap.reuse 50466058285 0x8e384002300000000000000000044d3ce0110000000001630c2005 [192512,8589967368,50465873920,50465890308] fM19
def vL723 := FrontMap.reuse 50466058287 0x803800020000000000000000000c03e1003000000000140463000 [184365,192512,4294983684,8589967368] fM3
def vL724 := FrontMap.reuse 50466058287 0x8c085f0231400c10050000000004403c00111400c1005000000000 [192512,2147491842,8589967368,50466058244] fM56
def vL725 := FrontMap.reuse 65498501181 0x8e38400230000000000000000004503ce0110000000001630c2005 [249856,8589967368,65498316816,65498333204] fM19
def vL726 := FrontMap.home fM184
def vL727 := FrontMap.reuse 46171074571 0x30400008e100000000000000044f000 [176128,2147491842,8589967368,46170898432] fM2
def vL728 := FrontMap.home fM263
def vL729 := FrontMap.reuse 61218459705 0x8e28400230000000000000000004503c00115d65400171440c0005 [57,233472,14942265,8592064520,17184129040,61203283968] fM263
def vL730 := FrontMap.reuse 46171074603 0x1401430450008e100000000000000044f000 [176128,2147491842,8589967368,46170898432] fM2
def vL731 := FrontMap.reuse 48318566445 0x8400230000000000000000004403ce0110000000001400c2005 [184320,4294983684,4294983725,8589967368,48318382080] fM51
def vL732 := FrontMap.reuse 195559 0x14015104500008e0000000000000002cf000 [8322,16644,35776,192512] fM2
def vL733 := FrontMap.reuse 2134015 0x3c000054a5481d5144548045 [130,260,1040,32768,2133960] fM26
def vL734 := FrontMap.reuse 195567 0x14014b08500004700000000000000044f000 [260,8322,35784,192512] fM2
def vL735 := FrontMap.reuse 12323784 0x5d4013017000000000548007015000000000000000000 [524416,1048832,2100168] fM0
def vL736 := FrontMap.reuse 15179385 0x5d75400170000000004503c00110000000001442c0005 [233472,2133576,2133625,15008784] fM12
def vL737 := FrontMap.home fM125
def vL738 := FrontMap.home fM195
def vL739 := FrontMap.reuse 253757 0x103ce0112ca2c80001440c2000 [61,16644,36616,66576,249856] fM41
def vL740 := FrontMap.reuse 50466061248 0x8c08600230000000000000000004403ce0112c02c800b000000000 [4294983936,8589970368,50465868736,50465874048] fM78
def vL741 := FrontMap.home fM78
def vL742 := FrontMap.home fM230
def vL743 := FrontMap.reuse 10226151 0x1401301700000000000800b00b000000000002001005 [39,526786,1048836,10223616] fM5
def vL744 := FrontMap.home fM228
def vL745 := FrontMap.home fM77
def vL746 := FrontMap.reuse 48318569280 0x2d18c000021180000000f840000000000 [2880,4295151872,8589967872,48318382080] fM11
def vL747 := FrontMap.home fM102
def vL748 := FrontMap.reuse 195567 0x4403d13512c02c01cb1400c2045 [47,8322,35784,192772,195532] fM80
def vL749 := FrontMap.home fM152
def vL750 := FrontMap.reuse 12356544 0x5d401301700000000054f007015000000000000000000 [524416,1081600,2132928] fM0
def vL751 := FrontMap.home fM73
def vL752 := FrontMap.reuse 253821 0x4403d14112c02c02cb1400c2105 [61,36680,102232,250116] fM73
def vL753 := FrontMap.home fM147
def vL754 := FrontMap.home fM179
def vL755 := FrontMap.reuse 195567 0x2c700f00b00000000044d011011000000000141002005 [47,2795,8322,35784] fM27
def vL756 := FrontMap.home fM241
def vL757 := FrontMap.home fM131
def vL758 := FrontMap.reuse 14110773 0x5d7500017000000000144080005000000000450380011 [53,1064964,1265668,13959184] fM12
def vL759 := FrontMap.reuse 10226151 0x5c00174d72c00081cb140002045 [4,2496,524418,10223876] fM77
def vL760 := FrontMap.home fM37
def vL761 := FrontMap.reuse 10226151 0x2c700800b0000000005d3017017000000000141002005 [39,2275,2496,524418] fM27
def vL762 := FrontMap.home fM2
def vL763 := FrontMap.reuse 14501120 0x5c05d44d700040e000000000000000288000 [1280,81920,524288,1065216] fM2
def vL764 := FrontMap.reuse 11980845 0x5405550154403ce0110000000001400c2005 [45,184320,3194892,11812868] fM37
def vL765 := FrontMap.reuse 14114112 0x58059601644040e0110000000002c028800b [3392,217088,5326080,13910272] fM37
def vL766 := FrontMap.reuse 11980837 0x15700200500000000044f00e011000000000000000000 [184320,1064964,11829248] fM0
def vL767 := FrontMap.home fM285
def vL768 := FrontMap.home fM47
def vL769 := FrontMap.home fM233
def vL770 := FrontMap.reuse 11980845 0x5c05d701714008300500000000044038f011 [45,184320,11829256,11845644] fM37
def vL771 := FrontMap.home fM306
def vL772 := FrontMap.home fM229
def vL773 := FrontMap.reuse 46182346752 0x8c08407e35c05c04d70000000004403c0351000000000000000000 [176128,2148016128,37581107200,46170898432] fM83
def vL774 := FrontMap.home fM219
def vL775 := FrontMap.reuse 61218459705 0x8e28400230000000000000000004503c00115d75400171440c0005 [57,233472,8592064520,17194876944,61203283968] fM97
def vL776 := FrontMap.home fM194
def vL777 := FrontMap.home fM145
def c164 := cfg 12250030 7 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v164 : valid c164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h164 : SubLB 12250030 7 := bound v164 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h177 : SubLB 64440487680 7 := FrontMap.move 0x5c02d18c050020e80054024f840580290880 h164
def c220 := cfg 66588503936 8 0x7ffffffffffffffffffffffff 32 32 [(64440487680,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v220 : valid c220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h220 : SubLB 66588503936 8 := bound v220 (lc h177 sbn)
def c54 := cfg 16106188815 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v54 : valid c54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h54 : SubLB 16106188815 6 := bound v54 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h60 : SubLB 49392312366 6 := FrontMap.move 0x8607e30000000000000000000003ce3510000000000000c2045 h54
def c173 := cfg 49404370990 7 0xffffffffffffffff 32 32 [(49392312366,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v173 : valid c173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h173 : SubLB 49404370990 7 := bound v173 (lc h60 sbn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h175 : SubLB 57996438912 7 := FrontMap.move 0x4c01cd7c00000000005c02d18c050020e800000000000580290880 h173
def c176 := cfg 64440483900 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v176 : valid c176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h176 : SubLB 64440483900 7 := bound v176 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h165 : SubLB 14380470 7 := FrontMap.move 0x4c11cd0000000000005c52d100050220e000000000000584290000 h176
def c217 := cfg 57996438966 8 0x7ffffffffffffffffffffffff 2080 2080 [(57996438912,8),(14380470,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v217 : valid c217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h217 : SubLB 57996438966 8 := bound v217 (lc h175 (lc h165 sbn))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h219 : SubLB 66588500030 8 := FrontMap.move 0x4c100d7c00000000005c50118c050200e80054300f840584010880 h217
def c162 := cfg 7722845 7 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v162 : valid c162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h162 : SubLB 7722845 7 := bound v162 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h166 : SubLB 15978300 7 := FrontMap.move 0x165540170103ce01100a24800b0040c2005 h162
def c210 := cfg 16510910 8 0xffffffffffffffffffffffff 32 32 [(15978300,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v210 : valid c210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h210 : SubLB 16510910 8 := bound v210 (lc h166 sbn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h218 : SubLB 64440487740 8 := FrontMap.move 0x5c52d18c050220e80054324f840584290880 h210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h216 : SubLB 49404373934 8 := FrontMap.move 0x4c11cd7c00000000005c52d18c050220e80054324f840000000000 h220
def c163 := cfg 7989150 7 0xffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v163 : valid c163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h163 : SubLB 7989150 7 := bound v163 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h144 : SubLB 64424759100 7 := FrontMap.move 0x52d18c000220e80000324f840004290880 h163
def c174 := cfg 49404373888 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v174 : valid c174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h174 : SubLB 49404373888 7 := bound v174 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h141 : SubLB 49392315310 7 := FrontMap.move 0x52d18c000220e80000324f8400011cd7c0 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h172 : SubLB 32220243840 7 := FrontMap.move 0x165544c00103ce34000a2481c00228607c0 h163
def c58 := cfg 31138633536 6 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v58 : valid c58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h58 : SubLB 31138633536 6 := bound v58 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h64 : SubLB 64424759040 6 := FrontMap.move 0x228600230000000000000000000103ce01100a24800b000000000 h58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h63 : SubLB 64424755260 6 := FrontMap.move 0x8608a30000000000000000000003ce4110000000000000c2105 h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h61 : SubLB 49392315264 6 := FrontMap.move 0x1f86002300000000000000000000d3ce01100724800b000000000 h58
def c90 := cfg 47256354860 6 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v90 : valid c90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h90 : SubLB 47256354860 6 := bound v90 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h91 : SubLB 47256357632 6 := FrontMap.move 0x8c08600000000000005c05540004403ce0000000000002c0248000 h90
def c47 := cfg 249660 6 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v47 : valid c47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h47 : SubLB 249660 6 := bound v47 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h89 : SubLB 30072227584 6 := FrontMap.move 0x52020e00056124f0005a2290000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h88 : SubLB 23628178816 6 := FrontMap.move 0x1cd7d300000000000000000000020e814000000000000290896 h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h87 : SubLB 15036113792 6 := FrontMap.move 0x1f1cd01300000000000000000002020e01402124f015000000000 h58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h84 : SubLB 14380416 6 := FrontMap.move 0x4c01cd0000000000005c02d100050020e000000000000580290000 h90
set_option maxRecDepth 100000 in
def s237 : Chart := ⟨66588503998,0xfffffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820,0x8e38e38e38e38e38a28a28a28a28a28a2861861861,[(66588503936,9),(66588500030,9),(64440487740,9),(57996438966,9),(49404373934,9),(16510910,9),(64440487680,8),(64440483900,8),(64424759100,8),(57996438912,8),(49404373888,8),(49404370990,8),(49392315310,8),(32220243840,8),(15978300,8),(14380470,8),(12250030,8),(7989150,8),(64424759040,7),(64424755260,7),(49392315264,7),(49392312366,7),(47256357632,7),(47256354860,7),(30072227584,7),(23628178816,7),(15036113792,7),(14380416,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s237W : List W := [word 62 16777215 0x7007007007007007007007007007007007007 0x41041001001001000000040001040001000000001 0,word 3968 0xffffffffffff000000 0x8008008008008008008008008008008008008 0x40040040000000000040000040000000040 0,word 253952 0xffffff000000000000000000 0x70070070070070070070070070070070070070 0 0,word 16252928 0xffffffffffff000000000000000000000000 0x80080080080080080080080080080080080080 0x41041000000001000001000000000000 0,word 2148016258 68702699520 0x191191191191191191191191191191191191191 0x1041000041000001000000001041000001000 0,word 4296032516 0xfff000fff000000000000000000 0x20a20a20a20a20a20a20a20a20a20a20a20a20a 0 0,word 8592065032 0xfff000000fff000000000000000fff000000fff 0x20020020020020020020020020020020020020 0x40040000000000000040000000040000000040000 0,word 34368260128 0xfff000000000fff000fff000000000fff000 0x800800800800800800800800800800800800800 0x1041000000000040000040000000000000000000 0,word 66571993088 0xfff000000000000000000000000000000000000 0xf00f00f00f00f00f00f00f00f00f00f00f00f00 0x40000000000000041041000000000000040000000 0,word 17184130064 0xfff000000000000000fff000000000000 0x444444444444444444444444444444444444444 0x1000041041000001000001041000000001000000 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s237S := state s237W [0x861820861861820862861821861820820861820820,0x821820861861820821820821861820820821820820,0x820821861820861820821820820821861820821820,0x860820820820820861861820820820820860820820,0x820820820861861820820821820821820820820820,0x861861821821821820820860821860821820820821,0x820820820820820820820820820820820820820820,0x8618618208208208a1861860820820820860820820,0x821861820861861860820861820821820820820820,0x821861820820820860820860820820820820820820,0x821861860860860860820860860820860820820860,0x8628a28218218218608208a0821860821820820821,0x8218208618a2861821820822861821820821820820,0x8218208a18a18608218208218a1820860821820860,0x862861862862821821820861862860821821820821,0x8a08608208208208618a1820820860820860860820,0x860860820861861820860821820861820820860820,0x860860820820820820860820820860820820860820,0x860860860860860820860820860860860820860860,0x8a18a18218218218208608608218a0821820860821,0x820820860860860820820820860820860820820860,0x860821861820861861862820820821861860821820,0x8208218618618a2820821821820822861820821820,0x8208218a18608a18208218208608218a1820821860,0x861862862821862820821860821861862820821821]
def s237g1L := childList s237 9 (s237S 0x71851030810220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g1 : Safe s237 10 (s237S 0x71851030810220) := childSafe (show SafeList s237 9 s237g1L from (show SafeList s237 9 (s237g1L.drop 0) from (group [vL234,vL235,vL236,vL237,vL238,vL239] (group [Z,vL240,vL241,vL242,vL243,vL244,vL245,vL246,vL247,Z] (group [Z,Z] (done))))))
def s237g2L := childList s237 9 (s237S 0x1c61442030810261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g2 : Safe s237 10 (s237S 0x1c61442030810261) := childSafe (show SafeList s237 9 s237g2L from (show SafeList s237 9 (s237g2L.drop 0) from (group [Z,vL248,Z,vL184,vL185,vL249,Z,vL186,vL187,vL250] (group [Z,Z,vL251,Z,Z,vL252,Z,Z,Z] (done)))))
def s237g3L := childList s237 9 (s237S 0x1c91852030810262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g3 : Safe s237 10 (s237S 0x1c91852030810262) := childSafe (show SafeList s237 9 s237g3L from (show SafeList s237 9 (s237g3L.drop 0) from (group [vL196,vL197,vL198,vL199,Z,Z,Z,vL200] (group [vL201,Z,Z,vL258,Z,Z,Z,Z,Z] (done)))))
def s237g4L := childList s237 9 (s237S 0x1c91851030810263)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g4 : Safe s237 10 (s237S 0x1c91851030810263) := childSafe (show SafeList s237 9 s237g4L from (show SafeList s237 9 (s237g4L.drop 0) from (group [vL142,Z,Z,Z,Z,Z,vL259,vL143] (group [Z,Z,Z,Z,Z,Z,vL260,Z,Z] (done)))))
def s237g5L := childList s237 9 (s237S 0x1c91851080810264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g5 : Safe s237 10 (s237S 0x1c91851080810264) := childSafe (show SafeList s237 9 s237g5L from (show SafeList s237 9 (s237g5L.drop 0) from (group [Z,Z,Z,Z,Z,Z,vL213] (group [vL261,Z,Z,Z] (done)))))
def s237g6L := childList s237 9 (s237S 0x1c91851080c20665)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g6 : Safe s237 10 (s237S 0x1c91851080c20665) := childSafe (show SafeList s237 9 s237g6L from (show SafeList s237 9 (s237g6L.drop 0) from (group [vL262,Z,Z,vL215,vL263,Z,Z,Z,Z] (group [Z,Z,Z,vL218,Z,Z,Z,Z,Z,Z] (done)))))
def s237g7L := childList s237 9 (s237S 0x724614420308102a6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g7 : Safe s237 10 (s237S 0x724614420308102a6) := childSafe (show SafeList s237 9 s237g7L from (show SafeList s237 9 (s237g7L.drop 0) from (group [vL110,vL151,vL264,Z,Z,Z,vL265,vL219,Z,Z,Z,Z,vL220] (group [vL221,vL116,vL222,Z,Z,Z,Z,vL224,Z,vL225,Z,Z,Z,Z,Z,Z,Z,Z] (done)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s237g0L : List St := [s237S 0x91851030810227,s237S 0x91851080810228,s237S 0x91851080c10229,s237S 0x91851080c2022a,s237S 0x91851080c2062b,s237S 0x2461442030810269,s237S 0x71851030810220,s237S 0x7185108081022c,s237S 0x71851080c10221,s237S 0x71851080c2022d,s237S 0x71851080c2062e,s237S 0x1c61442030810261,s237S 0x7245103081022f,s237S 0x72451080810230,s237S 0x72451080c10231,s237S 0x72451080c20232,s237S 0x72451080c20633,s237S 0x1c91442030810271,s237S 0x72461030810223,s237S 0x72461080810224,s237S 0x72461080c10226,s237S 0x72461080c20234,s237S 0x72461080c20625,s237S 0x1c91842030810266,s237S 0x72461430810235,s237S 0x72461480810236,s237S 0x72461480c10222,s237S 0x72461480c20237,s237S 0x72461480c20638,s237S 0x1c91852030810262,s237S 0x1c91851030810263,s237S 0x1c91851080810264,s237S 0x1c91851080c10266,s237S 0x1c91851080c20274,s237S 0x1c91851080c20665,s237S 0x724614420308102a6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s237g0 : SafeList s237 10 s237g0L := (show SafeList s237 10 (s237g0L.drop 0) from (group [vL226] (group [vL227,vL228,vL229,vL125] (group [Br [Z,vL230,vL231,Z,vL232,Z,vL233,Z,Z,Z,Z]] (one s237g1 (group [vL179,vL61,vL180] (group [vL181] (one s237g2 (group [vL253,vL188,vL70,vL189,vL134] (group [vL135,vL74,vL254,vL255,vL76,vL77,vL256] (group [vL192] (group [vL257,vL81,vL194] (group [vL195] (one s237g3 (one s237g4 (one s237g5 (group [vL100,vL214] (one s237g6 (one s237g7 (done))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h237 : SubLB 66588503998 10 := rootsBound s237g0 (lc h220 (lc h219 (lc h218 (lc h217 (lc h216 (lc h210 (lc h177 (lc h176 (lc h144 (lc h175 (lc h174 (lc h173 (lc h141 (lc h172 (lc h166 (lc h165 (lc h164 (lc h163 (lc h64 (lc h63 (lc h61 (lc h60 (lc h91 (lc h90 (lc h89 (lc h88 (lc h87 (lc h84 sbn))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h236 : SubLB 33294251999 10 := FrontMap.move 0x7a28607c00000000004965544c03103ce34018a2481c00040c2040 h237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h214 : SubLB 33294250015 8 := FrontMap.move 0x4c100d7c000000000048000c78050200e80054300f840584010880 h217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h170 : SubLB 31146233885 7 := FrontMap.move 0x7a28600000000000004965540003103ce0000000000000040c2000 h176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h167 : SubLB 16110120975 7 := FrontMap.move 0x7808607c00000000004805544c03003ce3400000000000000c2040 h173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h57 : SubLB 31138631709 6 := FrontMap.move 0x86089e0000000000000000000003ce40c0000000000000c2100 h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h85 : SubLB 13962104845 6 := FrontMap.move 0x7808600000000000004805540003003ce0000000000000000c2000 h90
def c27 := cfg 47983017984 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v27 : valid c27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h27 : SubLB 47983017984 5 := bound v27 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h25 : SubLB 47244820524 5 := FrontMap.move 0x8c08600001400c20000000000004403ce000000000000000000000 h27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h36 : SubLB 13958696973 5 := FrontMap.move 0x7808600000000c20000000000003003ce000000000000000000000 h27
def c188 := cfg 67645993023 7 0x1fffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v188 : valid c188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h188 : SubLB 67645993023 7 := bound v188 sbn
def c225 := cfg 65514491965 7 0xffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v225 : valid c225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h225 : SubLB 65514491965 7 := bound v225 sbn
def c224 := cfg 63366475835 7 0xfffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v224 : valid c224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h224 : SubLB 63366475835 7 := bound v224 sbn
def c223 := cfg 50478379055 7 0x7ffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v223 : valid c223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h223 : SubLB 50478379055 7 := bound v223 sbn
def c133 := cfg 66588499968 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v133 : valid c133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h133 : SubLB 66588499968 6 := bound v133 sbn
def c132 := cfg 66572247102 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v132 : valid c132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h132 : SubLB 66572247102 6 := bound v132 sbn
def c113 := cfg 65498501181 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v113 : valid c113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h113 : SubLB 65498501181 6 := bound v113 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h131 : SubLB 63366475776 6 := FrontMap.move 0x8e285e7c00000000005d65524c04503cc340000000000000000000 h133
def c181 := cfg 57996217782 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v181 : valid c181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h181 : SubLB 57996217782 6 := bound v181 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h184 : SubLB 62292467770 6 := FrontMap.move 0x4c101f3400000000005430213c00000000005c5023440584022400 h181
def c158 := cfg 62159818809 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v158 : valid c158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h158 : SubLB 62159818809 6 := bound v158 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h183 : SubLB 61218459705 6 := FrontMap.move 0x8e284001e5d65400120000000004503c000c0000000001440c0000 h158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h108 : SubLB 50466058287 6 := FrontMap.move 0x8df86001e00000000000000000044d3ce00c0000000001410c2000 h113
def c182 := cfg 48330362925 6 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v182 : valid c182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h182 : SubLB 48330362925 6 := bound v182 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h130 : SubLB 33294249984 6 := FrontMap.move 0x82285e7c00000000005165524c03903cc340000000000000000000 h133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h129 : SubLB 33286123551 6 := FrontMap.move 0x7a28607c00000000000000000003103ce3400000000000040c2040 h132
set_option maxRecDepth 100000 in
def s230 : Chart := ⟨67662508095,0xffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820,0x8a28a28a28a28a28618618e38a28a28a2861861820,[(66588500030,9),(33294250015,9),(64440483900,8),(49404370990,8),(31146233885,8),(16110120975,8),(64424755260,7),(49392312366,7),(47256354860,7),(31138631709,7),(16106188815,7),(13962104845,7),(47244820524,6),(13958696973,6),(67645993023,8),(65514491965,8),(63366475835,8),(50478379055,8),(66588499968,7),(66572247102,7),(65498501181,7),(63366475776,7),(62292467770,7),(61218459705,7),(50466058287,7),(48330362925,7),(33294249984,7),(33286123551,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s230W : List W := [word 63 68719476735 0x7007007007007007007007007007007007 0x1000000040001000000000000000000000000000 0,word 258048 0xfffffffff000000000 0x38038038038038038038038038038038038 0 0,word 16515072 0xfffffffffffffff000000000000000000 0x40040040040040040040040040040040040 0x40001000001040000001041001040041000000000 0,word 67645734912 0xfff000000000000000000000000000000000 0xf80f80f80f80f80f80f80f80f80f80f80f80 0 0,word 2148016130 0 0x149149149149149149149149149149149149 0x40040001000000040041040041001001001000 0,word 4296032260 0xfff000000fff000000000000 0x202202202202202202202202202202202202 0x41040000001000000000000000000000000 0,word 8592064520 0xfff000000fff000000000000000000fff000 0x10010010010010010010010010010010010 0 0,word 17184129040 0xfff000000000000000000000000000 0x424424424424424424424424424424424424 0x41000000000040000041041001040040040000 0]
def s230S := state s230W [0x861820821820861820820820820820820820820820,0x8a18218218218a1820821861821860861820820820,0x862820821860862820820820820820820820820820]
def s230g1L := childList s230 8 (s230S 0x71851030810220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s230g1 : Safe s230 9 (s230S 0x71851030810220) := childSafe (show SafeList s230 8 s230g1L from (show SafeList s230 8 (s230g1L.drop 0) from (group [Z,Z,vL37,vL38,Z,Z,Z] (group [Z,vL39,Z,Z,vL40,Z,Z,Z,Z] (done)))))
def s230g0L : List St := [s230S 499265260552672,s230S 499265264746977,s230S 499265264812512,s230S 499265264813538,s230S 0x71851030810220]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s230g0 : SafeList s230 9 s230g0L := (show SafeList s230 9 (s230g0L.drop 0) from (group [vL33] (group [vL34,vL35,vL36] (one s230g1 (done)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h230 : SubLB 67662508095 9 := rootsBound s230g0 (lc h219 (lc h214 (lc h176 (lc h173 (lc h170 (lc h167 (lc h63 (lc h60 (lc h90 (lc h57 (lc h54 (lc h85 (lc h25 (lc h36 (lc h188 (lc h225 (lc h224 (lc h223 (lc h133 (lc h132 (lc h113 (lc h131 (lc h184 (lc h183 (lc h108 (lc h182 (lc h130 (lc h129 sbn))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h138 : SubLB 31138633565 7 := FrontMap.move 0x18c78000220e80000324f840004290880 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h45 : SubLB 120669 6 := FrontMap.move 0x3103ce00018a2480000040c2000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26 : SubLB 47244823296 5 := FrontMap.move 0x8c08600002c02480000000000004403ce000000000000000000000 h27
def c37 := cfg 116508 5 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v37 : valid c37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h37 : SubLB 116508 5 := bound v37 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : SubLB 30064887552 5 := FrontMap.move 0x103ce00000a248000022860000 h37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : SubLB 13958697792 5 := FrontMap.move 0x7808600001802480000000000003003ce000000000000000000000 h27
def c115 := cfg 66521911296 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v115 : valid c115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h115 : SubLB 66521911296 6 := bound v115 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h114 : SubLB 65498505024 6 := FrontMap.move 0x8e286001e2ca2480060000000004503ce00c000000000000000000 h115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h156 : SubLB 61203521145 6 := FrontMap.move 0x8e284001e2ca2400060000000004503c000c0000000001440c0000 h158
def c154 := cfg 49073544000 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v154 : valid c154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h154 : SubLB 49073544000 6 := bound v154 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h152 : SubLB 48318569325 6 := FrontMap.move 0x8c086001e2c02480060000000004403ce00c1400c2000000000000 h154
def c199 := cfg 65498505085 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684085662547580960 [(64424759100,8),(31138633565,8),(64424759040,7),(64424755260,7),(31138633536,7),(31138631709,7),(249660,7),(120669,7),(47244823296,6),(47244820524,6),(30064887552,6),(13958697792,6),(13958696973,6),(116508,6),(65498505024,7),(65498501181,7),(61203521145,7),(48318569325,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v199 : valid c199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h199 : SubLB 65498505085 8 := bound v199 (lc h144 (lc h138 (lc h64 (lc h63 (lc h58 (lc h57 (lc h47 (lc h45 (lc h26 (lc h25 (lc h23 (lc h20 (lc h36 (lc h37 (lc h114 (lc h113 (lc h156 (lc h152 sbn))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h213 : SubLB 31146235741 8 := FrontMap.move 0x48018c78050220e80054324f840584290880 h210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h171 : SubLB 31146235712 7 := FrontMap.move 0x48018c78050020e80054024f840580290880 h164
def s235 : Chart := ⟨65514495869,0xffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820,0x8a28a28a28a1861861861860820,[(65498505085,9),(64440487740,9),(31146235741,9),(64440487680,8),(64440483900,8),(64424759100,8),(31146235712,8),(31146233885,8),(31138633565,8),(15978300,8),(7722845,8),(64424759040,7),(64424755260,7),(47256357632,7),(47256354860,7),(31138633536,7),(31138631709,7),(30072227584,7)]⟩
set_option maxRecDepth 100000 in
def s235W : List W := [word 61 134217727 0x180c06030180c06030180c06030180c0603 0x40040040040000001000040000 0,word 3904 0x7ffffffff8000000 0x20100804020100804020100804020100804 0x1001001000000040001000000 0,word 249856 0x3ffffff8000000000000000 0xc06030180c06030180c06030180c0603018 0 0,word 65498251264 0xff8000000000000000000000000000000000 0xf0783c1e0f0783c1e0f0783c1e0f0783c1e0 0x1040000000000000 0,word 4296032516 0xff80001ff000000000000000000 0x229148a45229148a45229148a45229148a45 0 0,word 8592065032 0xff80001ff0000000000000001ff00003fe00 0x40201008040201008040201008040201008 0 0,word 17184130064 0x3fe0000000000000003fe00000000000 0x492492492492492492492492492492492492 0x1040000000000000000000 0]
def s235S := state s235W [0x861860821860821820860820820]
def s235g0L : List St := [s235S 427779556442592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s235g0 : SafeList s235 9 s235g0L := (show SafeList s235 9 (s235g0L.drop 0) from (group [vL34] (done)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h235 : SubLB 65514495869 9 := rootsBound s235g0 (lc h199 (lc h218 (lc h213 (lc h177 (lc h176 (lc h144 (lc h171 (lc h170 (lc h138 (lc h166 (lc h162 (lc h64 (lc h63 (lc h91 (lc h90 (lc h58 (lc h57 (lc h89 sbn))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h212 : SubLB 24702186967 8 := FrontMap.move 0x7a20207c00000000004960144c031000e34018a0081c0004002040 h217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h161 : SubLB 6125015 7 := FrontMap.move 0x4c11cd00000000000048018c00050220e000000000000584290000 h176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h81 : SubLB 6124992 6 := FrontMap.move 0x4c01cd00000000000048018c00050020e000000000000580290000 h90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h80 : SubLB 5858710 6 := FrontMap.move 0x1cd05300000000000000000000020e094000000000000290116 h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h43 : SubLB 5858688 5 := FrontMap.move 0x40038d000580513000000000000280207000000000000000000000 h27
def c123 := cfg 14646720 6 0xfffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v123 : valid c123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h123 : SubLB 14646720 6 := bound v123 sbn
def c122 := cfg 14421495 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v122 : valid c122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h122 : SubLB 14421495 6 := bound v122 sbn
def c97 := cfg 14159286 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v97 : valid c97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h97 : SubLB 14159286 5 := bound v97 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h96 : SubLB 6030807 5 := FrontMap.move 0x4960144c000000000018a0081c0004002040 h97
def c42 := cfg 10119552 4 0x3ffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v42 : valid c42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h42 : SubLB 10119552 4 := bound v42 sbn
def c41 := cfg 5768598 4 0xfffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v41 : valid c41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h41 : SubLB 5768598 4 := bound v41 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h40 : SubLB 1864128 4 := FrontMap.move 0x4800144c030000e3401800081c0000000000 h42
def c19 := cfg 224640 4 0x7fff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v19 : valid c19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : SubLB 224640 4 := bound v19 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : SubLB 95680 4 := FrontMap.move 0x31000e34018a0081c0000000000 h19
def c16 := cfg 9963904 3 0xff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v16 : valid c16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : SubLB 9963904 3 := bound v16 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : SubLB 5768576 3 := FrontMap.move 0x5800144c00000000002800081c0000000000 h16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : SubLB 5326080 3 := FrontMap.move 0x58000a400000000000500008380000000000 h16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : SubLB 1835456 3 := FrontMap.move 0x4800144c00000000001800081c0000000000 h16
def c9 := cfg 91520 3 0x1ff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v9 : valid c9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : SubLB 91520 3 := bound v9 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : SubLB 1597824 3 := FrontMap.move 0x13007340014008380000000000 h9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : SubLB 216320 3 := FrontMap.move 0x44000e4000000000002c0008280000000000 h16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : SubLB 158080 3 := FrontMap.move 0x44000e3400000000002c00081c0000000000 h16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : SubLB 87360 3 := FrontMap.move 0x30000e400000000000180008280000000000 h16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : SubLB 29120 3 := FrontMap.move 0x30000e3400000000001800081c0000000000 h16
def c0 := cfg 24960 2 0xf 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v0 : valid c0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : SubLB 24960 2 := bound v0 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : SubLB 1573248 2 := FrontMap.move 0x144c00000081c0000000000 h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : SubLB 83200 2 := FrontMap.move 0xe400000008280000000000 h0
def c121 := cfg 14643255 5 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v121 : valid c121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h121 : SubLB 14643255 5 := bound v121 sbn
def c179 := cfg 14114165 5 0xffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v179 : valid c179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h179 : SubLB 14114165 5 := bound v179 sbn
def c178 := cfg 10385895 5 0x7fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v178 : valid c178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h178 : SubLB 10385895 5 := bound v178 sbn
def c120 := cfg 228855 5 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v120 : valid c120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h120 : SubLB 228855 5 := bound v120 sbn
def c95 := cfg 14377014 4 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v95 : valid c95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h95 : SubLB 14377014 4 := bound v95 sbn
def c94 := cfg 13847860 4 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v94 : valid c94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h94 : SubLB 13847860 4 := bound v94 sbn
def c93 := cfg 10385856 4 0x7ffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v93 : valid c93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h93 : SubLB 10385856 4 := bound v93 sbn
def c92 := cfg 10226151 4 0xffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v92 : valid c92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h92 : SubLB 10226151 4 := bound v92 sbn
set_option maxRecDepth 100000 in
def s209 : Chart := ⟨14646775,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820,0x8e38e38a28a29659649249249249249238e38e38a28618a1861820,[(14380470,8),(6125015,8),(14380416,7),(6124992,7),(5858710,7),(5858688,6),(14646720,7),(14421495,7),(14159286,6),(6030807,6),(10119552,5),(5768598,5),(1864128,5),(224640,5),(95680,5),(9963904,4),(5768576,4),(5326080,4),(1835456,4),(1597824,4),(216320,4),(158080,4),(91520,4),(87360,4),(29120,4),(1573248,3),(83200,3),(24960,3),(14643255,6),(14114165,6),(10385895,6),(228855,6),(14377014,5),(13847860,5),(10385856,5),(10226151,5)]⟩
set_option maxRecDepth 100000 in
def s209W : List W := [word 55 16383 0x70e1c3870e1c3870e1c387 0x1000000000041041041041041041041041001000001040041000 0,word 3520 4398046494720 0x8102040810204081020408 0x1000001000000000000000000000000000000000000000000 0,word 225280 0x7ffffc0000000000 0x3060c183060c183060c1830 0x40000000000000040000000001001040000040041040000000000 0,word 14417920 0x7ffffff8000000000000000 0x40810204081020408102040 0x40000041001041041000000001040000000000000000000 0,word 532610 266338304 0x51a3468d1a3468d1a3468d1 0x40000040001000040001000040000000000000000000000000 0,word 1065220 0x1fc000fe000000000000 0xa142850a142850a142850a 0 0,word 4260880 0xfe00000000007f0000000 0x24489122448912244891224 0x41000001000040041000040041000040001001000000000000000 0]
def s209S := state s209W [0x8618a28618618a28a18628618a18a28618618a1861820861820820,0x8618a28a18618e38a28a38a28a18a28628a18a1861820861820820,0x8a18a28618618a28e18628618a28a38a18618e18a2860861820820,0x8618a38618628a28a18628618a18a28618618a1861820861820820,0x8628a28618618e38e28a38a28e28e38a28a28a28618218a1861820]
def s209g1L := childList s209 7 (s209S 427779556442592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s209g1 : Safe s209 8 (s209S 427779556442592) := childSafe (show SafeList s209 7 s209g1L from (show SafeList s209 7 (s209g1L.drop 0) from (group [Z,Z,Z,Z,Z,vL17,Z,vL18,vL19,Z,vL20,Z,Z,Z,Z] (group [vL21,vL22,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z] (done)))))
def s209g0L : List St := [s209S 6684051308961,s209S 6684055503266,s209S 6684055568803,s209S 6684055569828,s209S 427779556442592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s209g0 : SafeList s209 8 s209g0L := (show SafeList s209 8 (s209g0L.drop 0) from (group [vL13,vL14] (group [vL15] (group [vL16] (one s209g1 (done))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h209 : SubLB 14646775 8 := rootsBound s209g0 (lc h165 (lc h161 (lc h84 (lc h81 (lc h80 (lc h43 (lc h123 (lc h122 (lc h97 (lc h96 (lc h42 (lc h41 (lc h40 (lc h19 (lc h18 (lc h16 (lc h15 (lc h14 (lc h13 (lc h12 (lc h11 (lc h10 (lc h9 (lc h8 (lc h7 (lc h2 (lc h1 (lc h0 (lc h121 (lc h179 (lc h178 (lc h120 (lc h95 (lc h94 (lc h93 (lc h92 sbn))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h169 : SubLB 24702186944 7 := FrontMap.move 0x4c01cd7c000000000048018c78050020e800000000000580290880 h173
def c222 := cfg 59070447040 7 0x7ffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v222 : valid c222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h222 : SubLB 59070447040 7 := bound v222 sbn
def c221 := cfg 59070221815 7 0xfffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v221 : valid c221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h221 : SubLB 59070221815 7 := bound v221 sbn
def c128 := cfg 55848422708 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v128 : valid c128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h128 : SubLB 55848422708 6 := bound v128 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h127 : SubLB 40812308902 6 := FrontMap.move 0x4c11cd7c00000000005c52d18c050220e800000000000000000000 h133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h180 : SubLB 24702092759 6 := FrontMap.move 0x7a20207c00000000004960144c000000000018a0081c0004002040 h181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h126 : SubLB 23628178838 6 := FrontMap.move 0x4df1cd04000000000000000000052020e0800000000005a2290100 h132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h125 : SubLB 22554170709 6 := FrontMap.move 0x7a202000000000000049601400031000e00018a008000004002000 h128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h124 : SubLB 7518056903 6 := FrontMap.move 0x4c11cd7c000000000048018c78050220e800000000000000000000 h133
def c68 := cfg 7633662400 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v68 : valid c68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h68 : SubLB 7633662400 5 := bound v68 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h102 : SubLB 55834791220 5 := FrontMap.move 0x2282300000408500000000000000a20b000010391000000000 h68
def c101 := cfg 40812308864 5 0xfffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v101 : valid c101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h101 : SubLB 40812308864 5 := bound v101 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h100 : SubLB 40812153254 5 := FrontMap.move 0x207e30000020450000000000000144d70000081cb000000000 h68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h99 : SubLB 40802347430 5 := FrontMap.move 0x207e300000204500000000000000e3510000081cb000000000 h68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h98 : SubLB 22548665685 5 := FrontMap.move 0x2281e00000408000000000000000a20600001038c000000000 h68
set_option maxRecDepth 100000 in
def s234 : Chart := ⟨59070447095,0xfffffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820,0x8e38e38e28a28a28a28a28618e28a28a1861860820,[(57996438966,9),(24702186967,9),(14646775,9),(57996438912,8),(24702186944,8),(14380470,8),(6125015,8),(23628178816,7),(14380416,7),(6124992,7),(5858710,7),(5858688,6),(59070447040,8),(59070221815,8),(57996217782,7),(55848422708,7),(40812308902,7),(24702092759,7),(23628178838,7),(22554170709,7),(7518056903,7),(14646720,7),(14421495,7),(55834791220,6),(40812308864,6),(40812153254,6),(40802347430,6),(22548665685,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s234W : List W := [word 55 16777215 0x7007007007007007007007007007007007007 0x1000040000000000001040041040001040000 0,word 3520 0xffffffffffff000000 0x8008008008008008008008008008008008008 0 0,word 225280 0xfffffffff000000000000000000 0x30030030030030030030030030030030030030 0x40001000000040001040000000000000000000 0,word 14417920 0xffffffffffff000000000000000000000000000 0x40040040040040040040040040040040040040 0x41000040000000000000000000000000000000000 0,word 2148016258 0xfff000000000 0x151151151151151151151151151151151151151 0x40000040000040000040000000000000000000000 0,word 4296032516 0xfff000000fff000000000000000000000 0x20a20a20a20a20a20a20a20a20a20a20a20a20a 0 0,word 17184130064 0xfff000000000000000000fff000000000000 0x424424424424424424424424424424424424424 0x1041000001000001000000000000000000000000 0]
def s234S := state s234W [0x8618618618618628618618208a2861861860820820]
def s234g1L := childList s234 8 (s234S 427779556442592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s234g1 : Safe s234 9 (s234S 427779556442592) := childSafe (show SafeList s234 8 s234g1L from (show SafeList s234 8 (s234g1L.drop 0) from (group [vL160] (group [Z,vL161] (group [Z,vL162,vL163,vL164,vL165,vL166] (group [vL167,vL168,vL169,vL170,vL171,Z,vL172,vL173] (group [vL174,vL162,vL175,Z,Z,Z,vL176,Z,Z,Z,vL162] (group [Z,Z,Z,Z,Z,Z,Z,Z,Z,vL177,Z] (done)))))))))
def s234g0L : List St := [s234S 427779556442592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s234g0 : SafeList s234 9 s234g0L := (show SafeList s234 9 (s234g0L.drop 0) from (one s234g1 (done)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h234 : SubLB 59070447095 9 := rootsBound s234g0 (lc h217 (lc h212 (lc h209 (lc h175 (lc h169 (lc h165 (lc h161 (lc h88 (lc h84 (lc h81 (lc h80 (lc h43 (lc h222 (lc h221 (lc h181 (lc h128 (lc h127 (lc h180 (lc h126 (lc h125 (lc h124 (lc h123 (lc h122 (lc h102 (lc h101 (lc h100 (lc h99 (lc h98 sbn))))))))))))))))))))))))))))
def c229 := cfg 16777215 9 0xffffffffffffffffffffffffffffffff 2080 2080 [(16510910,9),(14646775,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v229 : valid c229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h229 : SubLB 16777215 9 := bound v229 (lc h210 (lc h209 sbn))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h196 : SubLB 50466061295 8 := FrontMap.move 0x8df86001e00000000000000000044d3ce00c2c72480061410c2000 h199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h215 : SubLB 33294251968 8 := FrontMap.move 0x7a28607c00000000004965544c03103ce34018a2481c0000000000 h220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h211 : SubLB 16110121935 8 := FrontMap.move 0x4c11cd7c000000000048018c78050220e80054324f840000000000 h220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h208 : SubLB 8255455 8 := FrontMap.move 0x4965544c03103ce34018a2481c00040c2040 h210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h168 : SubLB 16110121920 7 := FrontMap.move 0x7808607c00000000004805544c03003ce3401802481c0000000000 h174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h135 : SubLB 16106189775 7 := FrontMap.move 0x18c78000220e80000324f8400011cd7c0 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h160 : SubLB 3994575 7 := FrontMap.move 0x4805544c03003ce3401802481c00000c2040 h164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h55 : SubLB 16106189760 6 := FrontMap.move 0x1f86001e00000000000000000000d3ce00c007248006000000000 h58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h86 : SubLB 13962105664 6 := FrontMap.move 0x7808600000000000004805540003003ce000000000000180248000 h90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h83 : SubLB 12249984 6 := FrontMap.move 0x4c01cd0000000000005c02d100050020e00000000000054024f000 h90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h82 : SubLB 7456540 6 := FrontMap.move 0x50220e00054324f000584290000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h79 : SubLB 3994560 6 := FrontMap.move 0x4c01cd00000000000048018c00050020e00000000000054024f000 h90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s239 : Chart := ⟨67662512127,0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0x9249249249249249249249249249249238e38e38e38e38e38e38e38e38e38e38e28a28a28a28a28a28a28a2861861820,[(66588503998,11),(33294251999,11),(67662508095,10),(65514495869,10),(59070447095,10),(16777215,10),(66588503936,9),(66588500030,9),(65498505085,9),(64440487740,9),(57996438966,9),(50466061295,9),(49404373934,9),(33294251968,9),(33294250015,9),(31146235741,9),(24702186967,9),(16110121935,9),(16510910,9),(14646775,9),(8255455,9),(64440487680,8),(64440483900,8),(64424759100,8),(57996438912,8),(49404373888,8),(49404370990,8),(49392315310,8),(32220243840,8),(31146235712,8),(31146233885,8),(31138633565,8),(24702186944,8),(16110121920,8),(16110120975,8),(16106189775,8),(15978300,8),(14380470,8),(12250030,8),(7989150,8),(7722845,8),(6125015,8),(3994575,8),(64424759040,7),(64424755260,7),(49392315264,7),(49392312366,7),(47256357632,7),(47256354860,7),(31138633536,7),(31138631709,7),(30072227584,7),(23628178816,7),(16106189760,7),(16106188815,7),(15036113792,7),(13962105664,7),(13962104845,7),(14380416,7),(12249984,7),(7456540,7),(6124992,7),(5858710,7),(3994560,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s239W : List W := [word 63 549755813887 0x7003801c00e007003801c00e007003801c00e007003801c00e007 0x40040041001040041040040040040040000000000000041000041000041000040000000000040000000001000000000 0,word 4032 0xffffffffffffffff8000000000 0x80040020010008004002001000800400200100080040020010008 0x40001000001001001001000000000000001000001000001000001000000000001000000000040000001000 0,word 258048 0x7fffffffff00000000000000000000000000 0x7003801c00e007003801c00e007003801c00e007003801c00e0070 0 0,word 16515072 0xffffffffffffffff800000000000000000000000000000000000 0x800400200100080040020010008004002001000800400200100080 0x1040001040001041040000000000040000040000040000040000000000000000040001000000000000 0,word 2148016258 0x1fff0000000000000 0x2911488a445222911488a445222911488a445222911488a44522291 0x1000041000000041041040001040001000001000000041040000000041040000000040000000041000000040000 0,word 4296032516 0x1fff0000003ffe00000000000000000000000000000 0x40a205102881440a205102881440a205102881440a205102881440a 0 0,word 8592065032 0x1fff0000003ffe00000000000000000000003ffe0000000003ffe000 0x200100080040020010008004002001000800400200100080040020 0x1040001000000001000000000000000040000040000001000000000001000000040001000000001000000001000000 0,word 17184130064 0x7ffc00000000000000000000007ffc0000000000000000000 0x8444222111088844422211108884442221110888444222111088844 0x40000040041041040000001041040001000001000041040000000041040000000000040000001040000000000000000 0,word 8592065087 0x1fff0000003ffe00000000000000000000003ffe0000007fffffffff 0x27013809c04e027013809c04e027013809c04e027013809c04e027 0x40001000000001000000000000000000000000000001000000000001000000000000000000000000000000000000 0,word 8592068552 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x2801400a005002801400a005002801400a005002801400a0050028 0 0,word 4296274180 0x1fff0007fffffffff00000000000000000000000000 0x47a23d11e88f447a23d11e88f447a23d11e88f447a23d11e88f447a 0 0,word 8606482952 0x1fffffffffffffffffff80000000000000003ffe0000000003ffe000 0xa005002801400a005002801400a005002801400a005002801400a0 0 0,word 67645734912 0x1fff0000000000000000000000000000000000000000000000000000 0x1f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00 0x41041041000000000000000000000001041041041000000000000000000000001041000000000000000000040000000 0,word 8592068607 0x1fff0000003ffe0000000000000000ffffffffffffffffffffffffff 0x2f01780bc05e02f01780bc05e02f01780bc05e02f01780bc05e02f 0 0,word 67647868872 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x1f28f947ca3e51f28f947ca3e51f28f947ca3e51f28f947ca3e51f28 0 0,word 67648401354 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x1fb9fdcfee7f73fb9fdcfee7f73fb9fdcfee7f73fb9fdcfee7f73fb9 0 0,word 10740084682 0x1fff0000003ffe0000000000000000ffffffffffffffff8003ffe000 0x2b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b9 0 0,word 67646267522 0x1fff000000000000000000000000000000000001fff0000000000000 0x1f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91 0x1000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000 0,word 67646267583 0x1fff000000000000000000000000000000000001fff0007fffffffff 0x1f97fcbfe5ff2ff97fcbfe5ff2ff97fcbfe5ff2ff97fcbfe5ff2ff97 0 0,word 16244605 0xfffffffffffffffffffffffffffffffffffe000fffffffffffff 0x6e03701b80dc06e03701b80dc06e03701b80dc06e03701b80dc06e 0 0x1000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000,word 19332146322 0x7ffc00000000000000000000007ffc001fff0000000000000 0xad556aab555aaad556aab555aaad556aab555aaad556aab555aaad5 0x41000000000001040000000000000000000000000000000000000000000000000000000000000000000000 0,word 59070443575 0xffffffc001ffffffffffffffff00000000000000007ffc001fff 0x1fd7febff5ffaffd7febff5ffaffd7febff5ffaffd7febff5ffaffd7 0 0,word 12888309708 0x1fff0000003ffffff0007fffffffffffffffffffffffff8003ffe000 0x47a23d11e88f447a23d11e88f447a23d11e88f447a23d11e88f447a 0 0,word 25776197592 0x1fff0007fffffe0000000000000000ffffffffffffffff8003ffe000 0x86c43621b10d886c43621b10d886c43621b10d886c43621b10d886c 0 0,word 67646800132 0x1fff0000000001fff0000003ffe00000000000000000000000000000 0x1f0af857c2be15f0af857c2be15f0af857c2be15f0af857c2be15f0a 0 0,word 67649995792 0x1fff0007ffc00000000000000000000007ffc0000000000000000000 0x1f44fa27d13e89f44fa27d13e89f44fa27d13e89f44fa27d13e89f44 0x40000040000000000000000000000001000001000000000000000000000000000000000000000000000000000000000 0,word 16773120 0xffffffffffffffffffffffffff00000000000000000000000000 0xf007803c01e00f007803c01e00f007803c01e00f007803c01e00f0 0 0,word 4311499012 0xffffffffffffffff8003ffe00000000000000000000000000000 0x48a245122891448a245122891448a245122891448a245122891448a 0 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s239S := state s239W [0x8a38a38a28618a18628a18618618618628a28e28a2861861861862861861861862862861861861821860861860820820,0x8628628618618a28a28a28a18628a28a18618a18618a18618a18628a18618a1861821861861861861861861820820820,0x8228228208608628618628618228628618618a18618a18208a18218a18208a1821821861861821861861860820820820,0x8628618618618a28a28a28a18628a28a18608a18608a18618a18628a18618a1861821861861861861861861820820820,0x8228628218208618628a28a08218628a08618a08618608218a18628608218a1861821821861860821861861820820820,0x8628628618a18a28628a28628628628618618a18618628618628628628618628618218618628618218608a1820821820,0x8a28a28a28628e18a38e18a18a18a18a18618a18618618a28618a38618a28618a18218618618a1821860862820820820,0x8628628618618a18628a18618618618618618a1861861861861862861861861861821861861861821860861820820820]
def s239g2L := childList s239 9 (s239S 498148300628416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g2 : Safe s239 10 (s239S 498148300628416) := childSafe (show SafeList s239 9 s239g2L from (show SafeList s239 9 (s239g2L.drop 0) from (group [vL268,Z,vL559,vL270,Z,vL560,Z,vL272,Z] (group [Z,Z] (done)))))
def s239g3L := childList s239 9 (s239S 498148300563904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g3 : Safe s239 10 (s239S 498148300563904) := childSafe (show SafeList s239 9 s239g3L from (show SafeList s239 9 (s239g3L.drop 0) from (group [vL275,vL561,vL562,vL563,vL564,vL565] (group [Z] (group [vL279,vL280,vL566,Z,Z,vL567] (group [Z,Z,vL284,Z,vL566,Z] (done)))))))
def s239g4L := childList s239 9 (s239S 0x71840c10022a00)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g4 : Safe s239 10 (s239S 0x71840c10022a00) := childSafe (show SafeList s239 9 s239g4L from (show SafeList s239 9 (s239g4L.drop 0) from (group [vL288,vL289,Z,Z] (group [vL295] (group [vL570,Z,Z,Z] (done))))))
def s239g5L := childList s239 9 (s239S 498148027936192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g5 : Safe s239 10 (s239S 498148027936192) := childSafe (show SafeList s239 9 s239g5L from (show SafeList s239 9 (s239g5L.drop 0) from (group [vL571,vL572,vL573,vL574,vL304,vL575,vL576,vL577,vL578] (group [Z,vL579,vL580,Z,Z,vL581,Z] (group [vL579,vL582] (done))))))
def s239g1L := childList s239 10 (s239S 0x71851030810220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g1 : Safe s239 11 (s239S 0x71851030810220) := childSafe (show SafeList s239 10 s239g1L from (show SafeList s239 10 (s239g1L.drop 0) from (group [vL555,vL556,vL266] (group [vL557,vL558] (group [vL267,vL287] (one s239g2 (group [vL557,vL273,vL274] (one s239g3 (group [vL568,vL569] (one s239g4 (group [Z] (one s239g5 (group [vL312,vL314,vL583,Z,vL584] (group [Z,Z,vL287] (done)))))))))))))))
def s239g8L := childList s239 8 (s239S 0x71443020093602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g8 : Safe s239 9 (s239S 0x71443020093602) := childSafe (show SafeList s239 8 s239g8L from (show SafeList s239 8 (s239g8L.drop 0) from (group [vL594,vL595,Z,vL596,vL596,vL597,Z,vL598,vL598,vL599,Z,Z,Z,Z] (group [Z,Z,Z,vL600] (done)))))
def s239g10L := childList s239 7 (s239S 7783018216833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g10 : Safe s239 8 (s239S 7783018216833) := childSafe (show SafeList s239 7 s239g10L from (show SafeList s239 7 (s239g10L.drop 0) from (group [Z,Z,vL604,Z,vL605,Z,Z,Z] (group [Z,vL606,Z,vL607,vL604] (done)))))
def s239g9L := childList s239 8 (s239S 498148024334785)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g9 : Safe s239 9 (s239S 498148024334785) := childSafe (show SafeList s239 8 s239g9L from (show SafeList s239 8 (s239g9L.drop 0) from (group [Z,vL595,vL598,vL603,Z,Z] (one s239g10 (group [Z,vL603,Z,Z,vL608] (group [vL609,vL603,Z,vL607,vL610] (done)))))))
def s239g12L := childList s239 7 (s239S 7783018216833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g12 : Safe s239 8 (s239S 7783018216833) := childSafe (show SafeList s239 7 s239g12L from (show SafeList s239 7 (s239g12L.drop 0) from (group [Z,Z,vL604,Z,vL605,Z,Z,Z] (group [vL612,vL606,Z,vL607,Z] (done)))))
def s239g11L := childList s239 8 (s239S 498285463290305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g11 : Safe s239 9 (s239S 498285463290305) := childSafe (show SafeList s239 8 s239g11L from (show SafeList s239 8 (s239g11L.drop 0) from (group [Z,vL599] (group [vL611,Z] (one s239g12 (group [Z,vL613,vL614,Z,Z] (group [vL615,vL616,Z,vL617,vL618,vL619,vL620] (group [vL616,vL616,Z,Z,vL621,vL599,Z,vL622,Z,Z] (group [Z,vL623,Z,vL607,vL624] (group [vL600,vL625,vL626] (done)))))))))))
def s239g14L := childList s239 7 (s239S 7783018216833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g14 : Safe s239 8 (s239S 7783018216833) := childSafe (show SafeList s239 7 s239g14L from (show SafeList s239 7 (s239g14L.drop 0) from (group [Z,Z,vL604,Z,vL605,Z,Z,Z] (group [Z,Z,Z,vL607,vL604] (done)))))
def s239g15L := childList s239 7 (s239S 7783056492931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g15 : Safe s239 8 (s239S 7783056492931) := childSafe (show SafeList s239 7 s239g15L from (show SafeList s239 7 (s239g15L.drop 0) from (group [vL634,vL635,Z,Z,Z,Z,Z,Z,Z] (group [Z,Z,Z,vL636,Z] (done)))))
def s239g16L := childList s239 7 (s239S 7783018220931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g16 : Safe s239 8 (s239S 7783018220931) := childSafe (show SafeList s239 7 s239g16L from (show SafeList s239 7 (s239g16L.drop 0) from (group [vL635,Z,Z,Z,Z,vL637,Z,Z,Z,Z,Z,Z,Z,Z,Z] (group [Z,Z,Z,Z] (done)))))
def s239g13L := childList s239 8 (s239S 7783018218881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g13 : Safe s239 9 (s239S 7783018218881) := childSafe (show SafeList s239 8 s239g13L from (show SafeList s239 8 (s239g13L.drop 0) from (one s239g14 (group [Z] (one s239g15 (group [Z,Z] (group [Z,Z,Z] (group [Z,Z] (one s239g16 (group [Z,Z,vL638] (done)))))))))))
def s239g17L := childList s239 8 (s239S 365072258388420)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g17 : Safe s239 9 (s239S 365072258388420) := childSafe (show SafeList s239 8 s239g17L from (show SafeList s239 8 (s239g17L.drop 0) from (group [Z,Z,vL639,Z,Z,vL640,Z,Z,Z,Z,Z,Z] (done))))
def s239g18L := childList s239 8 (s239S 0x71443020095601)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g18 : Safe s239 9 (s239S 0x71443020095601) := childSafe (show SafeList s239 8 s239g18L from (show SafeList s239 8 (s239g18L.drop 0) from (group [vL643,vL603,Z,vL644,vL645,vL646,vL603,Z,Z,Z,Z] (group [Br [Z,Z,Z,Z,vL606,Z,vL647,Z,vL648,Z,Z],Z,Z] (group [vL649] (done))))))
def s239g7L := childList s239 9 (s239S 498150716483009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g7 : Safe s239 10 (s239S 498150716483009) := childSafe (show SafeList s239 9 s239g7L from (show SafeList s239 9 (s239g7L.drop 0) from (group [vL592] (group [vL593] (one s239g8 (group [vL601,vL602] (one s239g9 (one s239g11 (group [vL627] (group [vL628] (group [vL629] (group [vL630] (group [Br [vL631,vL631,Z,vL632,Z,Z,Z,Z,Z,Z,Z,Z],Z,vL633] (group [Z] (one s239g13 (one s239g17 (group [Z] (group [Z,vL641] (group [vL642] (one s239g18 (group [Z,Z,vL601] (group [vL650,vL627,vL651] (done)))))))))))))))))))))))
def s239g20L := childList s239 8 (s239S 7768526954881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g20 : Safe s239 9 (s239S 7768526954881) := childSafe (show SafeList s239 8 s239g20L from (show SafeList s239 8 (s239g20L.drop 0) from (group [Z,Z,Z,Z,Z] (group [Z,Z,Z,Z,Z,Z] (done)))))
def s239g22L := childList s239 7 (s239S 497185456740801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g22 : Safe s239 8 (s239S 497185456740801) := childSafe (show SafeList s239 7 s239g22L from (show SafeList s239 7 (s239g22L.drop 0) from (group [Z,Z,vL657,Z,Z,Z,Z,Z,Z,Z] (group [Z,Z,Z,Z,Z] (done)))))
def s239g23L := childList s239 7 (s239S 7765343418753)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g23 : Safe s239 8 (s239S 7765343418753) := childSafe (show SafeList s239 7 s239g23L from (show SafeList s239 7 (s239g23L.drop 0) from (group [vL659,Z,vL660,Z,Z,Z,vL660,Z,Z,vL660,Z,Z] (done))))
def s239g24L := childList s239 7 (s239S 4604247498113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g24 : Safe s239 8 (s239S 4604247498113) := childSafe (show SafeList s239 7 s239g24L from (show SafeList s239 7 (s239g24L.drop 0) from (group [Z,Z,vL662,vL663,Z,Z] (group [Z,Z,Z,vL660,vL659,vL664,Z,Z] (done)))))
def s239g25L := childList s239 7 (s239S 120301634881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g25 : Safe s239 8 (s239S 120301634881) := childSafe (show SafeList s239 7 s239g25L from (show SafeList s239 7 (s239g25L.drop 0) from (group [Z,vL660,Z,Z] (group [Z,Z] (group [Z,Z,Z,Z] (done))))))
def s239g21L := childList s239 8 (s239S 7768522761601)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g21 : Safe s239 9 (s239S 7768522761601) := childSafe (show SafeList s239 8 s239g21L from (show SafeList s239 8 (s239g21L.drop 0) from (group [vL656] (one s239g22 (group [vL658] (group [Z] (group [Z] (one s239g23 (group [vL661] (one s239g24 (group [Z] (group [Z] (group [Z,Z] (one s239g25 (group [vL665] (group [Z] (group [vL656,vL666,Z,Z,vL667] (done))))))))))))))))))
def s239g19L := childList s239 9 (s239S 499250223917505)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g19 : Safe s239 10 (s239S 499250223917505) := childSafe (show SafeList s239 9 s239g19L from (show SafeList s239 9 (s239g19L.drop 0) from (group [Z] (group [Z,Z] (one s239g20 (group [Z] (one s239g21 (group [Z] (group [Z] (group [Z] (group [vL668,vL669,vL666,Z,Z,vL667] (done))))))))))))
def s239g27L := childList s239 8 (s239S 499264720554435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g27 : Safe s239 9 (s239S 499264720554435) := childSafe (show SafeList s239 8 s239g27L from (show SafeList s239 8 (s239g27L.drop 0) from (group [Z,Z,Z,Z,Z,Z,Z,Z,vL671] (group [Z] (done)))))
def s239g26L := childList s239 9 (s239S 499264719439297)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g26 : Safe s239 10 (s239S 499264719439297) := childSafe (show SafeList s239 9 s239g26L from (show SafeList s239 9 (s239g26L.drop 0) from (one s239g27 (group [Z,Z] (group [Z,Z,Z] (group [Z,Z] (group [Z] (group [Z,Z,vL672] (done)))))))))
def s239g6L := childList s239 10 (s239S 0x718510c0810221)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g6 : Safe s239 11 (s239S 0x718510c0810221) := childSafe (show SafeList s239 10 s239g6L from (show SafeList s239 10 (s239g6L.drop 0) from (group [vL585,vL586] (group [vL13,vL587,Z,vL588] (group [vL589] (group [vL590] (group [vL591] (one s239g7 (group [vL652] (group [vL653] (group [vL654,vL655] (one s239g19 (group [vL13,vL34] (group [vL13,vL670] (one s239g26 (group [vL673,vL674,vL675,vL676] (group [vL677,vL588,vL678,Z,Br [vL655,Z,vL655,Z],vL655] (group [vL679,vL588,vL680] (done)))))))))))))))))))
def s239g29L := childList s239 9 (s239S 499247812207045)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g29 : Safe s239 10 (s239S 499247812207045) := childSafe (show SafeList s239 9 s239g29L from (show SafeList s239 9 (s239g29L.drop 0) from (group [Z,vL689,vL690,vL691,Z,vL692,Z] (group [Z,Z,Z,vL693] (group [Z] (done))))))
def s239g28L := childList s239 10 (s239S 0x718510c0c20225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g28 : Safe s239 11 (s239S 0x718510c0c20225) := childSafe (show SafeList s239 10 s239g28L from (show SafeList s239 10 (s239g28L.drop 0) from (group [vL682] (group [vL683] (group [vL684,vL685,Z,vL381,vL417] (group [vL382,vL685] (group [vL683] (group [vL387,vL686,vL389] (group [vL406,vL687] (group [vL688] (one s239g29 (group [vL406,vL407,vL409,vL694,Z,vL695,vL696] (group [vL416,vL388] (done))))))))))))))
def s239g32L := childList s239 8 (s239S 7765842682246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g32 : Safe s239 9 (s239S 7765842682246) := childSafe (show SafeList s239 8 s239g32L from (show SafeList s239 8 (s239g32L.drop 0) from (group [vL709,vL710,vL711,Z,Z,vL712,Z] (group [Z,Z,Z,vL709,Z,Z] (done)))))
def s239g31L := childList s239 9 (s239S 498150716550598)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g31 : Safe s239 10 (s239S 498150716550598) := childSafe (show SafeList s239 9 s239g31L from (show SafeList s239 9 (s239g31L.drop 0) from (group [vL701,vL702,vL703] (group [Z,vL704,vL705,vL706] (group [vL707] (group [vL708] (one s239g32 (group [Z] (group [Br [Z,vL713,vL713,vL713,vL713,vL713,Z,Z,vL713,vL714,Z],vL715] (group [vL716,vL717,vL714,vL718,vL719,vL720] (done)))))))))))
def s239g33L := childList s239 9 (s239S 499264992134598)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g33 : Safe s239 10 (s239S 499264992134598) := childSafe (show SafeList s239 9 s239g33L from (show SafeList s239 9 (s239g33L.drop 0) from (group [vL721,Z,Z,vL722,Z,Z,Z] (group [vL723,Z,Z] (done)))))
def s239g34L := childList s239 9 (s239S 499247812272582)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g34 : Safe s239 10 (s239S 499247812272582) := childSafe (show SafeList s239 9 s239g34L from (show SafeList s239 9 (s239g34L.drop 0) from (group [Z,vL439,vL724,Z,Z,Z] (group [Z,Z,Z,Z] (done)))))
def s239g35L := childList s239 9 (s239S 427779556468166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g35 : Safe s239 10 (s239S 427779556468166) := childSafe (show SafeList s239 9 s239g35L from (show SafeList s239 9 (s239g35L.drop 0) from (group [vL455,Z,Z,vL725] (group [Z,Z,vL459,Z,Z] (done)))))
def s239g30L := childList s239 10 (s239S 0x718510c0c20626)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g30 : Safe s239 11 (s239S 0x718510c0c20626) := childSafe (show SafeList s239 10 s239g30L from (show SafeList s239 10 (s239g30L.drop 0) from (group [vL419,vL697] (group [vL421] (group [vL16,vL424,vL698] (group [vL426] (group [Br [Z,Z,Z,vL699,vL700,Z,Z]] (one s239g31 (one s239g33 (one s239g34 (group [Z] (one s239g35 (group [vL462,vL464,vL467,vL460,vL726,vL470] (group [vL727] (done)))))))))))))))
def s239g38L := childList s239 8 (s239S 0x71443030893607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g38 : Safe s239 9 (s239S 0x71443030893607) := childSafe (show SafeList s239 8 s239g38L from (show SafeList s239 8 (s239g38L.drop 0) from (group [vL482,vL480,vL733,Z,vL734,vL482,vL482,vL735,vL735,Z,Z,vL484,vL485,vL486,vL736,Z] (group [Z,vL482,Z,Z,vL737] (done)))))
def s239g39L := childList s239 8 (s239S 0x71440c20093a07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g39 : Safe s239 9 (s239S 0x71440c20093a07) := childSafe (show SafeList s239 8 s239g39L from (show SafeList s239 8 (s239g39L.drop 0) from (group [Z,Z,Z,Z,Z,Z,Z] (group [Z,Z,Z,Z,Z] (done)))))
def s239g40L := childList s239 8 (s239S 498130844468679)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g40 : Safe s239 9 (s239S 498130844468679) := childSafe (show SafeList s239 8 s239g40L from (show SafeList s239 8 (s239g40L.drop 0) from (group [Z,vL739,vL739,vL500,Z,vL501,Z,Z,vL739] (group [Z,vL740] (done)))))
def s239g37L := childList s239 9 (s239S 0x71443030802607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g37 : Safe s239 10 (s239S 0x71443030802607) := childSafe (show SafeList s239 9 s239g37L from (show SafeList s239 9 (s239g37L.drop 0) from (group [vL732] (one s239g38 (group [vL738,Z,vL488,Z,vL489,vL601] (one s239g39 (group [vL494,vL495,vL496,vL497,Z,Z] (group [Z] (one s239g40 (group [Z] (group [Z] (group [vL502,vL503,Z,Z,vL741,vL504] (done)))))))))))))
def s239g41L := childList s239 9 (s239S 0x1c61443010026a47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g41 : Safe s239 10 (s239S 0x1c61443010026a47) := childSafe (show SafeList s239 9 s239g41L from (show SafeList s239 9 (s239g41L.drop 0) from (group [Z,Z,Z,vL742] (group [vL743,Z,vL744,Z,Z,Z] (done)))))
def s239g43L := childList s239 8 (s239S 497186220156359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g43 : Safe s239 9 (s239S 497186220156359) := childSafe (show SafeList s239 8 s239g43L from (show SafeList s239 8 (s239g43L.drop 0) from (group [vL747,vL748] (group [Z] (group [vL749,vL749,vL750,Z,vL751,vL752,Z] (group [Z,Z,vL753,vL754,vL755,Z] (done)))))))
def s239g42L := childList s239 9 (s239S 0x71843030402a07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g42 : Safe s239 10 (s239S 0x71843030402a07) := childSafe (show SafeList s239 9 s239g42L from (show SafeList s239 9 (s239g42L.drop 0) from (group [vL745,Z,Z,Z] (group [vL746] (one s239g43 (group [Z,Z,Z,vL524,Z] (done)))))))
def s239g44L := childList s239 9 (s239S 0x1c610c0c10022a47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g44 : Safe s239 10 (s239S 0x1c610c0c10022a47) := childSafe (show SafeList s239 9 s239g44L from (show SafeList s239 9 (s239g44L.drop 0) from (group [Z,Z,Z] (group [Z,Z] (group [vL756,Z,Z,Z] (done))))))
def s239g45L := childList s239 9 (s239S 0x1c610c0c10052a47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g45 : Safe s239 10 (s239S 0x1c610c0c10052a47) := childSafe (show SafeList s239 9 s239g45L from (show SafeList s239 9 (s239g45L.drop 0) from (group [Z,Z] (group [Z] (group [Z,vL757,vL758,Z,Z] (done))))))
def s239g46L := childList s239 9 (s239S 0x71843020406e07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g46 : Safe s239 10 (s239S 0x71843020406e07) := childSafe (show SafeList s239 9 s239g46L from (show SafeList s239 9 (s239g46L.drop 0) from (group [vL759,vL514,Z,Z,vL760,Z,Z,Z,Z,Z,vL761,Z,Z] (done))))
def s239g47L := childList s239 9 (s239S 0x1c610c0810056e47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g47 : Safe s239 10 (s239S 0x1c610c0810056e47) := childSafe (show SafeList s239 9 s239g47L from (show SafeList s239 9 (s239g47L.drop 0) from (group [vL762,vL763,vL764,vL765,Z,Z,Z,Z,Z] (done))))
def s239g48L := childList s239 9 (s239S 0x71443020402e07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g48 : Safe s239 10 (s239S 0x71443020402e07) := childSafe (show SafeList s239 9 s239g48L from (show SafeList s239 9 (s239g48L.drop 0) from (group [vL766,vL767,Z] (group [Z,vL768,vL163,vL769,Z] (group [Z,vL770,vL762,Z] (group [Z,Z] (group [vL771] (group [vL287,Z,Z] (group [Z,vL772,vL773,Z,Z,Z,vL774] (done))))))))))
def s239g49L := childList s239 9 (s239S 0x71850c20404607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g49 : Safe s239 10 (s239S 0x71850c20404607) := childSafe (show SafeList s239 9 s239g49L from (show SafeList s239 9 (s239g49L.drop 0) from (group [Z,vL543,Z,vL544,Z,Z,Z,Z,vL776] (done))))
def s239g36L := childList s239 10 (s239S 0x1c61443030810267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g36 : Safe s239 11 (s239S 0x1c61443030810267) := childSafe (show SafeList s239 10 s239g36L from (show SafeList s239 10 (s239g36L.drop 0) from (group [vL728] (group [vL32,vL318] (group [vL729] (group [Z,vL730,vL731] (group [Z] (group [Z,vL477] (group [vL478,vL479] (one s239g37 (group [vL512] (one s239g41 (group [Z,vL514] (one s239g42 (one s239g44 (one s239g45 (one s239g46 (one s239g47 (one s239g48 (group [vL775] (one s239g49 (group [Br [vL777,Z,vL545,vL546,Z,vL547,Z,Z,Z,Z]] (group [Z,Z] (group [vL549,vL554] (group [Z,Z,Z,Z] (done))))))))))))))))))))))))))
def s239g0L : List St := [s239S 0x71851030810220,s239S 0x718510c0810221,s239S 0x718510c0c10227,s239S 0x718510c0c20225,s239S 0x718510c0c20626,s239S 0x1c61443030810267]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s239g0 : SafeList s239 11 s239g0L := (show SafeList s239 11 (s239g0L.drop 0) from (one s239g1 (one s239g6 (group [vL681] (one s239g28 (one s239g30 (one s239g36 (done))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h239 : SubLB 67662512127 11 := rootsBound s239g0 (lc h237 (lc h236 (lc h230 (lc h235 (lc h234 (lc h229 (lc h220 (lc h219 (lc h199 (lc h218 (lc h217 (lc h196 (lc h216 (lc h215 (lc h214 (lc h213 (lc h212 (lc h211 (lc h210 (lc h209 (lc h208 (lc h177 (lc h176 (lc h144 (lc h175 (lc h174 (lc h173 (lc h141 (lc h172 (lc h171 (lc h170 (lc h138 (lc h169 (lc h168 (lc h167 (lc h135 (lc h166 (lc h165 (lc h164 (lc h163 (lc h162 (lc h161 (lc h160 (lc h64 (lc h63 (lc h61 (lc h60 (lc h91 (lc h90 (lc h58 (lc h57 (lc h89 (lc h88 (lc h55 (lc h54 (lc h87 (lc h86 (lc h85 (lc h84 (lc h83 (lc h82 (lc h81 (lc h80 (lc h79 sbn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def c103 := cfg 33806217216 7 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v103 : valid c103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h103 : SubLB 33806217216 7 := bound v103 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h104 : SubLB 67612434432 7 := FrontMap.move 0x228607e301c6da65d0000000000103ce351000000000000000000 h103
def c202 := cfg 67612438400 8 0xfffffffffffffffffffffffff 32 32 [(67612434432,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v202 : valid c202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h202 : SubLB 67612438400 8 := bound v202 (lc h104 sbn)
def c193 := cfg 33806217247 8 0xffffffffffffffffffffffff 32 32 [(33806217216,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v193 : valid c193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h193 : SubLB 33806217247 8 := bound v193 (lc h103 sbn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h201 : SubLB 67612434494 8 := FrontMap.move 0x228607e301c6da65d0000000000103ce3510000000000040c2045 h193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h145 : SubLB 65431388220 7 := FrontMap.move 0x57518c000268e8000036cf840004710880 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h65 : SubLB 65431388160 6 := FrontMap.move 0x228600230000000000000000000103ce01101c6da01d000000000 h58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h53 : SubLB 1006878780 6 := FrontMap.move 0x4503ce00075c6da0001440c2000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : SubLB 30534647808 5 := FrontMap.move 0x103ce00001c6da000022860000 h37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h38 : SubLB 469876764 5 := FrontMap.move 0x103ce00001c6da0000040c2000 h37
def c148 := cfg 31625172800 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v148 : valid c148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h148 : SubLB 31625172800 6 := bound v148 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h155 : SubLB 65431392000 6 := FrontMap.move 0x2286002301c6da01d0000000000103ce01100a24800b000000000 h148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h112 : SubLB 61069299256 6 := FrontMap.move 0x7450118cb0000000006c300f84970401088a h122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h111 : SubLB 56707206452 6 := FrontMap.move 0x68238880000000000074544b8c070440a880000000000000000000 h133
def c107 := cfg 30534649628 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v107 : valid c107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h107 : SubLB 30534649628 6 := bound v107 sbn
def c198 := cfg 65431392060 8 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 169985909366204684090060594092064 [(65431388220,8),(64424759100,8),(65431388160,7),(64424759040,7),(64424755260,7),(1006878780,7),(249660,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(469876764,6),(116508,6),(65431392000,7),(61069299256,7),(56707206452,7),(30534649628,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v198 : valid c198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h198 : SubLB 65431392060 8 := bound v198 (lc h145 (lc h144 (lc h65 (lc h64 (lc h63 (lc h53 (lc h47 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h38 (lc h37 (lc h155 (lc h112 (lc h111 (lc h107 sbn))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h136 : SubLB 16357848000 7 := FrontMap.move 0x1818c78001a20e80001b24f8400191cd7c0 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h56 : SubLB 16357847040 6 := FrontMap.move 0x8607de0000000000000000000003ce34c0000000000006da658 h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h48 : SubLB 251720640 6 := FrontMap.move 0x30d3ce0001872480006196da000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h44 : SubLB 62415 6 := FrontMap.move 0x30d3ce0001872480000010c2000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : SubLB 15032443776 5 := FrontMap.move 0xd3ce00000724800001f860000 h37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : SubLB 14176800768 5 := FrontMap.move 0x7808600006006da0000000000003003ce000000000000000000000 h27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h35 : SubLB 234939264 5 := FrontMap.move 0xd3ce0000072480000196da000 h37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h34 : SubLB 58254 5 := FrontMap.move 0xd3ce0000072480000010c2000 h37
def c150 := cfg 50164064302 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v150 : valid c150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h150 : SubLB 50164064302 6 := bound v150 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h147 : SubLB 16357847055 6 := FrontMap.move 0x7808607c06006da6400000000003003ce3400000000000000c2040 h150
def c146 := cfg 251720655 6 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v146 : valid c146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h146 : SubLB 251720655 6 := bound v146 sbn
def c75 := cfg 15267324800 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v75 : valid c75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h75 : SubLB 15267324800 5 := bound v75 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h74 : SubLB 15032443790 5 := FrontMap.move 0x8607c00000c20400000000000003ce3400002481c0000000000 h75
def c73 := cfg 14176801600 5 0x7ffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v73 : valid c73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h73 : SubLB 14176801600 5 := bound v73 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h72 : SubLB 14176800781 5 := FrontMap.move 0x86001e0006da0180000000000003ce00c0000c2000000000000 h73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h71 : SubLB 13958697805 5 := FrontMap.move 0x86001e0002480060000000000003ce00c0000c2000000000000 h73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h70 : SubLB 11995755200 5 := FrontMap.move 0x25b0213c000000000019801e3001d901f340 h97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h69 : SubLB 11811205835 5 := FrontMap.move 0x2430213c000000000018001e3001c101f340 h97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h67 : SubLB 7516221895 5 := FrontMap.move 0x207de00000204000000000000000e34c0000081c6000000000 h68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h66 : SubLB 234939278 5 := FrontMap.move 0x6da6400000c20400000000000003ce3400002481c0000000000 h75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h33 : SubLB 11995754496 4 := FrontMap.move 0x1b0213c000000000001801e30001901f340 h41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h32 : SubLB 11811205131 4 := FrontMap.move 0x30213c000000000000001e30000101f340 h41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h31 : SubLB 7516221888 4 := FrontMap.move 0xc00e3400000000000060081c001e0207c0 h41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h30 : SubLB 218157888 4 := FrontMap.move 0x60001b68018000920030000f380000000000 h42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h29 : SubLB 218157069 4 := FrontMap.move 0x60001b68000000308030000f380000000000 h42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : SubLB 62400 4 := FrontMap.move 0x30f00e3401890081c0000000000 h19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h28 : SubLB 54093 4 := FrontMap.move 0x18000920000000308030000f380000000000 h42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : SubLB 13958696960 3 := FrontMap.move 0x2002178000e00f300000000000 h9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : SubLB 13086277632 3 := FrontMap.move 0x2000e68002100f6c0000000000 h9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : SubLB 12884951808 3 := FrontMap.move 0x2000e20002100f240000000000 h9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : SubLB 12884951052 3 := FrontMap.move 0x2000e08002100f0c0000000000 h9
set_option maxRecDepth 100000 in
def c191 := cfg 16357848015 8 0xfffffffffffffffffffffffff 53491957672917936100529791839324664034994334171707485081554782240 60178452282396142630745095001327621910956525310160834675224221728 [(16357848000,8),(16106189775,8),(16357847040,7),(16106189760,7),(16106188815,7),(251720640,7),(62415,7),(15032443776,6),(14176800768,6),(13958697792,6),(13958696973,6),(234939264,6),(58254,6),(16357847055,7),(251720655,7),(15267324800,6),(15032443790,6),(14176801600,6),(14176800781,6),(13958697805,6),(11995755200,6),(11811205835,6),(7633662400,6),(7516221895,6),(234939278,6),(11995754496,5),(11811205131,5),(7516221888,5),(218157888,5),(218157069,5),(62400,5),(54093,5),(13958696960,4),(13086277632,4),(12884951808,4),(12884951052,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v191 : valid c191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h191 : SubLB 16357848015 8 := bound v191 (lc h136 (lc h135 (lc h56 (lc h55 (lc h54 (lc h48 (lc h44 (lc h22 (lc h21 (lc h20 (lc h36 (lc h35 (lc h34 (lc h147 (lc h146 (lc h75 (lc h74 (lc h73 (lc h72 (lc h71 (lc h70 (lc h69 (lc h68 (lc h67 (lc h66 (lc h33 (lc h32 (lc h31 (lc h30 (lc h29 (lc h17 (lc h28 (lc h6 (lc h5 (lc h4 (lc h3 sbn))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h195 : SubLB 50164067246 8 := FrontMap.move 0x8607e30006da65d0000000000003ce3510002481cb0000c2045 h191
def c140 := cfg 32715696000 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v140 : valid c140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h140 : SubLB 32715696000 7 := bound v140 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h134 : SubLB 503441310 7 := FrontMap.move 0x40c204001c6da6400000000000103ce34000a2481c0000000000 h140
def c189 := cfg 520222687 8 0x7ffffffffffffffffffffffff 32 32 [(503441310,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v189 : valid c189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h189 : SubLB 520222687 8 := bound v189 (lc h134 sbn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h190 : SubLB 1040445374 8 := FrontMap.move 0x1c6da65d0000000000103ce35100a2481cb0040c2045 h189
def c137 := cfg 25082033600 7 0x7fffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v137 : valid c137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h137 : SubLB 25082033600 7 := bound v137 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h143 : SubLB 58888252800 7 := FrontMap.move 0x220207e301c01a65d00000000001000e35100a0081cb000000000 h137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h142 : SubLB 50164067200 7 := FrontMap.move 0x1d2d18c001a20e80001b24f8400191cd7c0 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h62 : SubLB 50164064256 6 := FrontMap.move 0x8607e30000000000000000000003ce3510000000000006da65d h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h52 : SubLB 906194304 6 := FrontMap.move 0x44d40e0002c728800075971a000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h51 : SubLB 771943296 6 := FrontMap.move 0x44d3ce0002c72480007596da000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h46 : SubLB 191406 6 := FrontMap.move 0x44d3ce0002c72480001410c2000 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h39 : SubLB 369190272 5 := FrontMap.move 0xd40e00000728800001971a000 h37
def c207 := cfg 66572251070 7 0x7ffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v207 : valid c207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h207 : SubLB 66572251070 7 := bound v207 sbn
set_option maxRecDepth 100000 in
def s233 : Chart := ⟨67612438462,0xfffffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820,0x8a49249249249249248e38e38e38e38e38e28a28a28a28a1861861,[(67612438400,9),(67612434494,9),(65431392060,9),(50164067246,9),(1040445374,9),(67612434432,8),(65431388220,8),(64424759100,8),(58888252800,8),(50164067200,8),(49392315310,8),(32715696000,8),(503441310,8),(65431388160,7),(64424759040,7),(64424755260,7),(50164064256,7),(49392315264,7),(49392312366,7),(1006878780,7),(906194304,7),(771943296,7),(249660,7),(191406,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(15032443776,6),(469876764,6),(369190272,6),(234939264,6),(116508,6),(58254,6),(66572251070,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s233W : List W := [word 62 67108863 0x3801c00e007003801c00e007003801c00e007 0x1040041040041000041000041001040040041000040000001 0,word 3968 0x3ffffffffffffc000000 0x4002001000800400200100080040020010008 0x1000041001000000041001040040000000001040000040 0,word 253952 0xffffffc0000000000000000000 0x3801c00e007003801c00e007003801c00e0070 0 0,word 1040187392 0x7fffffffff00000000000000000000000000 0xc006003001800c006003001800c00600300180 0x41040000041001040041000001040041000001000040000000000 0,word 66571993088 0xfff800000000000000000000000000000000000 0xf007803c01e00f007803c01e00f007803c01e00 0x1041041000000000041041040000000001000000000001000000 0,word 2181046402 549688705024 0x1488a445222911488a445222911488a44522291 0x40001001041041001000040000041040000000041000001000 0,word 4362092804 0x7ffc0000000000000000000 0x2851428a1450a2851428a1450a2851428a1450a 0 0,word 8724185608 0xfff8000001fff0000000000000fff8000001fff 0x10008004002001000800400200100080040020 0x40000000000000001000000000000000001000000000000 0,word 17448371216 0x3ffe0000000000001fff0000000000000 0x422211108884442221110888444222111088844 0x1001000040001041040040001041000000001040000000040000 0,word 34896742432 0x7ffc000000fff8003ffe0000000003ffe000 0x800400200100080040020010008004002001000 0x1041041041040000000000000000000001040000000000000000 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s233S := state s233W [0x861861861861860820820820820820820821860820820820820820,0x861821820860821861860860821861820820821860820820860820,0x860860821821861861821820860820861860820820861820821820,0x861861861820820820861861860820820821820820820821820820,0x8a1860820861821860861820821860861820821820860820820820,0x860821860861860861820861820861821860860861820860820821,0x860820820820820820820820820820820820820820820820820820,0x8628a28a2861860820861861860820820822860820820821820820,0x8a28a18618a2861860861820821860861821861820860820820820,0x8618618628618a1821820820861821860861860820821860820860,0x8618628a18a28a08618208618208618218618a0861820860820821,0x8628628618608218618a18a1861861820821821860820821860820,0x8a28618208a18228a18a18608228a1861820822860860820860820,0x861821821860862862860860862862860860821860821860860860,0x8618228608a18618a28608a18218a28218608618a1820860860821,0x8618618a1820820820861862860820820821820821820821820820,0x8a1860860861821860861821821860861820821821860820820820,0x860820860820820820820821820820820820820821820820820820,0x860820861820861821820821861821860860820821821860820860,0x8608218a0861860861820862820861821860860862820860820821,0x860820821820861821820820861821860860820820821860820860,0x8618a18628218618618628618a0820861861820820861821821820,0x8a18a08218628628a18628208618608a28608218208a1820821820,0x8608608228218a28628218208a18218a18a0820820862860821860,0x8608618618628a18a28218618608618628a0860861861860821821]
def s233g1L := childList s233 9 (s233S 0x2071851030810260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g1 : Safe s233 10 (s233S 0x2071851030810260) := childSafe (show SafeList s233 9 s233g1L from (show SafeList s233 9 (s233g1L.drop 0) from (group [Z,Z,Z,Z] (group [Z,Z,Z,Z,Z] (group [Z] (done))))))
def s233g2L := childList s233 9 (s233S 0x2471851030810261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g2 : Safe s233 10 (s233S 0x2471851030810261) := childSafe (show SafeList s233 9 s233g2L from (show SafeList s233 9 (s233g2L.drop 0) from (group [vL129,Z,Z,Z,vL130,Z,Z] (group [Z,vL64,vL65,vL67,Z,Z,Z,Z,Z,Z,Z] (done)))))
def s233g3L := childList s233 9 (s233S 0x2481c61030810262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g3 : Safe s233 10 (s233S 0x2481c61030810262) := childSafe (show SafeList s233 9 s233g3L from (show SafeList s233 9 (s233g3L.drop 0) from (group [vL140,Z,vL85,vL141,Z,Z] (group [Z,vL87,vL88,Z,Z] (group [Z,Z,Z,Z,Z,Z,Z] (done))))))
def s233g4L := childList s233 9 (s233S 0x2481c61430810263)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g4 : Safe s233 10 (s233S 0x2481c61430810263) := childSafe (show SafeList s233 9 s233g4L from (show SafeList s233 9 (s233g4L.drop 0) from (group [vL142,Z,Z,Z,Z,Z,vL143,Z,Z,Z] (group [Z,Z,Z,vL144,Z,Z,Z] (done)))))
def s233g5L := childList s233 9 (s233S 0x2481c61440810264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g5 : Safe s233 10 (s233S 0x2481c61440810264) := childSafe (show SafeList s233 9 s233g5L from (show SafeList s233 9 (s233g5L.drop 0) from (group [Z,Z,Z,Z,Z,Z,Z,Z,vL145] (group [Z,vL99,Z,Z,Z,Z,Z,Z,Z,Z] (done)))))
def s233g6L := childList s233 9 (s233S 0x2481c61440c20665)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g6 : Safe s233 10 (s233S 0x2481c61440c20665) := childSafe (show SafeList s233 9 s233g6L from (show SafeList s233 9 (s233g6L.drop 0) from (group [vL105,Z,Z,vL148,Z,Z,Z,vL108,Z,vL149,Z] (group [Z,Z,vL150,Z,Z,Z,Z,Z,Z,Z] (done)))))
def s233g7L := childList s233 9 (s233S 0x920718510308102a6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g7 : Safe s233 10 (s233S 0x920718510308102a6) := childSafe (show SafeList s233 9 s233g7L from (show SafeList s233 9 (s233g7L.drop 0) from (group [vL110,vL151,Z,vL152,Z,Z,Z,vL153,Z,Z] (group [vL154,Z,vL155,Z,vL156,vL116,vL157] (group [Z,vL158,Z,Z,vL119,vL159,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z] (done))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s233g0L : List St := [s233S 0x81c61430810227,s233S 0x81c61440810228,s233S 0x81c61440c10220,s233S 0x81c61440c20229,s233S 0x81c61440c2062a,s233S 0x2071851030810260,s233S 0x91c6143081022b,s233S 0x91c6144081022c,s233S 0x91c61440c10221,s233S 0x91c61440c2022d,s233S 0x91c61440c2062e,s233S 0x2471851030810261,s233S 0x9206143081022f,s233S 0x92061440810230,s233S 0x92061440c10231,s233S 0x92061440c20232,s233S 0x92061440c20633,s233S 0x2481851030810271,s233S 0x92071430810223,s233S 0x92071440810224,s233S 0x92071440c10226,s233S 0x92071440c20234,s233S 0x92071440c20625,s233S 0x2481c51030810266,s233S 0x92071830810235,s233S 0x92071840810236,s233S 0x92071840c10222,s233S 0x92071840c20237,s233S 0x92071840c20638,s233S 0x2481c61030810262,s233S 0x2481c61430810263,s233S 0x2481c61440810264,s233S 0x2481c61440c10266,s233S 0x2481c61440c20274,s233S 0x2481c61440c20665,s233S 0x920718510308102a6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s233g0 : SafeList s233 10 s233g0L := (show SafeList s233 10 (s233g0L.drop 0) from (group [vL121] (group [vL122,vL123,vL124,vL125] (one s233g1 (group [vL59] (group [vL126,vL61,vL127] (group [vL128] (one s233g2 (group [vL131,vL132,Z,vL133,vL134] (group [vL135,vL74,vL75,Z,vL76,vL77,vL78] (group [vL136] (group [vL137] (group [vL81,vL138] (group [vL139] (one s233g3 (one s233g4 (one s233g5 (group [vL100] (group [Br [Z,Z,Z,Z,Z,vL103,Z,Z,vL146,Z,Z,vL147,Z,Z,Z,Z]] (one s233g6 (one s233g7 (done))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h233 : SubLB 67612438462 10 := rootsBound s233g0 (lc h202 (lc h201 (lc h198 (lc h195 (lc h190 (lc h104 (lc h145 (lc h144 (lc h143 (lc h142 (lc h141 (lc h140 (lc h134 (lc h65 (lc h64 (lc h63 (lc h62 (lc h61 (lc h60 (lc h53 (lc h52 (lc h51 (lc h47 (lc h46 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h22 (lc h38 (lc h39 (lc h35 (lc h37 (lc h34 (lc h207 sbn))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h232 : SubLB 33806219231 10 := FrontMap.move 0x7a28607c061c6da6400000000003103ce34018a2481c00040c2040 h233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h197 : SubLB 51254590400 8 := FrontMap.move 0x8df86001e00000000000000000044d3ce00c2c72480067596da018 h199
def c228 := cfg 68702961600 9 0x7fffffffffffffffffffffffffffffffffff 2080 2080 [(67612438400,9),(51254590400,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v228 : valid c228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h228 : SubLB 68702961600 9 := bound v228 (lc h202 (lc h197 sbn))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h200 : SubLB 66521911357 8 := FrontMap.move 0x8e286001e0000000000000000004503ce00c75c6da0181440c2000 h199
def c227 := cfg 68702957631 9 0x7fffffffffffffffffffffffffffffffffff 2080 2080 [(67612434494,9),(66521911357,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v227 : valid c227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h227 : SubLB 68702957631 9 := bound v227 (lc h201 (lc h200 sbn))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h192 : SubLB 31625172829 8 := FrontMap.move 0x7a286000061c6da0000000000003103ce00018a2480000040c2000 h198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h139 : SubLB 31625170973 7 := FrontMap.move 0x60c78000268e8000036cf840004710880 h163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h59 : SubLB 31625170944 6 := FrontMap.move 0x2286001e0000000000000000000103ce00c01c6da018000000000 h58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h50 : SubLB 486658077 6 := FrontMap.move 0x3103ce00061c6da0000040c2000 h47
def c206 := cfg 66521915200 7 0xffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v206 : valid c206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h206 : SubLB 66521915200 7 := bound v206 sbn
def c205 := cfg 62159822457 7 0xfffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v205 : valid c205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h205 : SubLB 62159822457 7 := bound v205 sbn
def c204 := cfg 1023663997 7 0xfffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v204 : valid c204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h204 : SubLB 1023663997 7 := bound v204 sbn
set_option maxRecDepth 100000 in
def s231 : Chart := ⟨66521915261,0x3fffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820,0x8a28a28a18618e38e38e38e38e38a28a28a28a28a2861861820820,[(66521911357,9),(65498505085,9),(65431392060,9),(31625172829,9),(65431388220,8),(64424759100,8),(31625170973,8),(31138633565,8),(65431388160,7),(64424759040,7),(64424755260,7),(31625170944,7),(31138633536,7),(31138631709,7),(1006878780,7),(486658077,7),(249660,7),(120669,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(14176800768,6),(13958697792,6),(13958696973,6),(469876764,6),(116508,6),(66521915200,8),(62159822457,8),(1023663997,8),(66521911296,7),(65498505024,7),(65498501181,7),(65431392000,7),(62159818809,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s231W : List W := [word 61 1073741823 0x300c0300c0300c0300c0300c0300c0300c03 0x1001040001000001041040041000000001040041000000000000 0,word 249856 0xfffffffc00000000000000000 0x1806018060180601806018060180601806018 0 0,word 65498251264 0x3ff00000000000000000000000000000000000 0x3c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0 0x1000041000000000000041041000000000000000000000 0,word 4362092804 0x3ff00000000000000000000 0xa5294a5294a5294a5294a5294a5294a5294a5 0x40000000040000000000000000000000000000000000000000000 0,word 8724185608 0x3ff00000ffc000000000000003ff00000ffc00 0x802008020080200802008020080200802008 0 0,word 17448371216 0x3ff000000000000000ffc000000000000 0x11244912449124491244912449124491244912 0x41040001041000000000000000000000000000 0,word 249917 0xfffffffc0000000003fffffff 0x1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b 0 0,word 4362326276 0xfffffffc00000000000000000 0xbd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd 0 0,word 65565376772 0x3ff0000000000003ff00000000000000000000 0x3e5f97e5f97e5f97e5f97e5f97e5f97e5f97e5 0 0]
def s231S := state s231W [0x8618a18608208a28a18628a28618618618a1862861861861820820]
def s231g2L := childList s231 7 (s231S 5567091382656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s231g2 : Safe s231 8 (s231S 5567091382656) := childSafe (show SafeList s231 7 s231g2L from (show SafeList s231 7 (s231g2L.drop 0) from (group [Z,Z,vL41,Z,vL42,Z,Z,vL43,Z] (group [Z,Z,vL44,vL45,Z,Z,Z,Z,Z,Z] (done)))))
def s231g3L := childList s231 7 (s231S 5566814559616)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s231g3 : Safe s231 8 (s231S 5566814559616) := childSafe (show SafeList s231 7 s231g3L from (show SafeList s231 7 (s231g3L.drop 0) from (group [Z,Z,Z,Z,Z,Z,Z,Z,vL48] (group [Z,Z,Z] (group [Z,vL49,Z,Z,Z,Z,Z,Z] (group [Z,Z] (done)))))))
def s231g4L := childList s231 7 (s231S 86977290560)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s231g4 : Safe s231 8 (s231S 86977290560) := childSafe (show SafeList s231 7 s231g4L from (show SafeList s231 7 (s231g4L.drop 0) from (group [Z,vL53,Z,Z,vL54,vL55,Z,Z,Z] (group [Z,Z,Z,Z] (done)))))
def s231g1L := childList s231 8 (s231S 5567091376544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s231g1 : Safe s231 9 (s231S 5567091376544) := childSafe (show SafeList s231 8 s231g1L from (show SafeList s231 8 (s231g1L.drop 0) from (one s231g2 (group [Z] (group [vL46] (group [vL47] (one s231g3 (group [vL50] (group [vL51] (group [vL52] (one s231g4 (group [Z,vL56,vL57] (group [Z,vL58,vL58,Z,Z] (group [Z,Z,vL52] (done)))))))))))))))
def s231g0L : List St := [s231S 5567091376544]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s231g0 : SafeList s231 9 s231g0L := (show SafeList s231 9 (s231g0L.drop 0) from (one s231g1 (done)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h231 : SubLB 66521915261 9 := rootsBound s231g0 (lc h200 (lc h199 (lc h198 (lc h192 (lc h145 (lc h144 (lc h139 (lc h138 (lc h65 (lc h64 (lc h63 (lc h59 (lc h58 (lc h57 (lc h53 (lc h50 (lc h47 (lc h45 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h21 (lc h20 (lc h36 (lc h38 (lc h37 (lc h206 (lc h205 (lc h204 (lc h115 (lc h114 (lc h113 (lc h155 (lc h158 sbn))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h49 : SubLB 385971648 6 := FrontMap.move 0x30d40e00018728800061971a000 h47
def c187 := cfg 1057226688 7 0xffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v187 : valid c187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h187 : SubLB 1057226688 7 := bound v187 sbn
def c186 := cfg 1057222719 7 0xffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v186 : valid c186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h186 : SubLB 1057222719 7 := bound v186 sbn
def c203 := cfg 922975735 7 0xffffffffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v203 : valid c203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h203 : SubLB 922975735 7 := bound v203 sbn
def c185 := cfg 262143 7 0x1fffffffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v185 : valid c185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h185 : SubLB 262143 7 := bound v185 sbn
def c119 := cfg 1040445312 6 0x3fffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v119 : valid c119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h119 : SubLB 1040445312 6 := bound v119 sbn
def c118 := cfg 1040441406 6 0xffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v118 : valid c118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h118 : SubLB 1040441406 6 := bound v118 sbn
def c117 := cfg 1023660093 6 0x3ffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v117 : valid c117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h117 : SubLB 1023660093 6 := bound v117 sbn
def c159 := cfg 1006882620 6 0xfffffffffffffff 0 0 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v159 : valid c159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h159 : SubLB 1006882620 6 := bound v159 sbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h116 : SubLB 922975680 6 := FrontMap.move 0x2c728800600000000044d40e00c00000000075971a018 h117
def s226 : Chart := ⟨1057226751,0x7fffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820,0x8a28a28a18618618e38e38e28a28a28a28a28a1820,[(1040445374,9),(520222687,9),(503441310,8),(1006878780,7),(906194304,7),(771943296,7),(486658077,7),(385971648,7),(251720640,7),(249660,7),(191406,7),(120669,7),(62415,7),(469876764,6),(369190272,6),(234939264,6),(116508,6),(58254,6),(1057226688,8),(1057222719,8),(1023663997,8),(922975735,8),(262143,8),(1040445312,7),(1040441406,7),(1023660093,7),(1006882620,7),(922975680,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s226W : List W := [word 4032 0xfffffffffff8000000 0x201008040201008040201008040201008 0x41000000040000000040000000001000040000 0,word 258048 0x7ffffff000000000000000000 0x1c0e070381c0e070381c0e070381c0e070 0 0,word 1056964608 0x7ffffffff8000000000000000000000000 0x6030180c06030180c06030180c06030180 0x1000000041000001041040000000000000 0,word 33562754 35115652612096 0x245229148a45229148a45229148a452291 0x1040000001000001000040040040001000040000 0,word 67125508 0x3fe00000000000000000000 0x42a150a8542a150a8542a150a8542a150a 0 0,word 134251016 0x1ff00000000000003fe0000003fe00 0x804020100804020100804020100804020 0x40000000040000000001000000000040001000000 0,word 268502032 0x3fe00000000000007fc0000000000000 0x1108844221108844221108844221108844 0x40040001001001000040000000 0,word 63 134217727 0x1c0e070381c0e070381c0e070381c0e07 0x40000040000001000041000000001040041000000 0]
def s226S := state s226W [0x8618218a08208218618a2860820821860861821820,0x821821860820820861861860820820820820821820,0x8218218618208208a2861861861860820820821820,0x8218628608208608618618a0820820821820861820]
def s226g1L := childList s226 8 (s226S 427779556442592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s226g1 : Safe s226 9 (s226S 427779556442592) := childSafe (show SafeList s226 8 s226g1L from (show SafeList s226 8 (s226g1L.drop 0) from (group [vL25,vL26,vL27,Z,Z,vL28,Z,Z,vL29,vL30,vL31,Z,vL32,Z,Z] (done))))
def s226g2L := childList s226 8 (s226S 0x61440c20401e21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s226g2 : Safe s226 9 (s226S 0x61440c20401e21) := childSafe (show SafeList s226 8 s226g2L from (show SafeList s226 8 (s226g2L.drop 0) from (group [Z,Z,Z,Z,Z,Z,Z] (group [Z,Z,Z,Z,Z,Z,Z] (group [Z] (done))))))
def s226g0L : List St := [s226S 427779552189922,s226S 427779556384225,s226S 427779556449763,s226S 427779556442592,s226S 0x61440c20401e21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s226g0 : SafeList s226 9 s226g0L := (show SafeList s226 9 (s226g0L.drop 0) from (group [vL23,Z] (group [vL24] (one s226g1 (one s226g2 (done))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h226 : SubLB 1057226751 9 := rootsBound s226g0 (lc h190 (lc h189 (lc h134 (lc h53 (lc h52 (lc h51 (lc h50 (lc h49 (lc h48 (lc h47 (lc h46 (lc h45 (lc h44 (lc h38 (lc h39 (lc h35 (lc h37 (lc h34 (lc h187 (lc h186 (lc h204 (lc h203 (lc h185 (lc h119 (lc h118 (lc h117 (lc h159 (lc h116 sbn))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h194 : SubLB 33806219200 8 := FrontMap.move 0x7a28607c061c6da6400000000003103ce34018a2481c0000000000 h202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s238 : Chart := ⟨68702961663,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0x9659659659659249249249249249249249249249249248e38e38e38e38e38e38e38a28a28a28a28a28a28a2861861820,[(67612438462,11),(33806219231,11),(68702961600,10),(68702957631,10),(66521915261,10),(1057226751,10),(67612438400,9),(67612434494,9),(66521911357,9),(65498505085,9),(65431392060,9),(51254590400,9),(50466061295,9),(50164067246,9),(33806219200,9),(33806217247,9),(31625172829,9),(16357848015,9),(1040445374,9),(520222687,9),(67612434432,8),(65431388220,8),(64424759100,8),(58888252800,8),(50164067200,8),(49392315310,8),(33806217216,8),(32715696000,8),(31625170973,8),(31138633565,8),(25082033600,8),(16357848000,8),(16106189775,8),(503441310,8),(65431388160,7),(64424759040,7),(64424755260,7),(50164064256,7),(49392315264,7),(49392312366,7),(31625170944,7),(31138633536,7),(31138631709,7),(16357847040,7),(16106189760,7),(16106188815,7),(1006878780,7),(906194304,7),(771943296,7),(486658077,7),(385971648,7),(251720640,7),(249660,7),(191406,7),(120669,7),(62415,7),(47983017984,6),(47244823296,6),(47244820524,6),(30534647808,6),(30064887552,6),(15032443776,6),(14176800768,6),(13958697792,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s238W : List W := [word 63 4398046511103 0x1c007001c007001c007001c007001c007001c007001c007001c007 0x41041040041000000041001040001040041001040041000041000041001040001000000001000040000001000001000 0,word 4032 0xfffffffffffffffffc0000000000 0x200080020008002000800200080020008002000800200080020008 0x1000041001000000000040001040041001040041001000000001001000000041000000040000000001040000040000 0,word 258048 0x3ffffffffff0000000000000000000000000000 0x1c007001c007001c007001c007001c007001c007001c007001c0070 0 0,word 1056964608 0x3fffffffffffffc00000000000000000000000000000000000000 0x6001800600180060018006001800600180060018006001800600180 0x40041001040041041000000000041001040041001040001000040000040001000000000000001000040000000000000 0,word 2181046402 0x3fff00000000000000 0x12444911244491124449112444911244491124449112444911244491 0x41001041041001001000040001000001041000001041000000041000000001040000001000000001041000001000000 0,word 4362092804 0xfffc0000000000000000000000000000000 0x242890a242890a242890a242890a242890a242890a242890a242890a 0 0,word 8724185608 0xfffc0000003fff000000000000000000000fffc0000000000fffc000 0x800200080020008002000800200080020008002000800200080020 0x1000040000000000000000000000001000000000040000000000000000000000000000000000 0,word 17448371216 0xfffc000000000000000000003fff000000000000000000000 0x41110444111044411104441110444111044411104441110444111044 0x41040001041040040040001000041040000041040000001040000000041000000000040000041040000000000000000 0,word 8724185663 0xfffc0000003fff000000000000000000000fffc0000003ffffffffff 0x9c027009c027009c027009c027009c027009c027009c027009c027 0x1000040000000000000000000000001000000000040000000000000000000000000000000000 0,word 8724189128 0xfffc0000003fff00000000000000fffffffffffffffffc000fffc000 0xa002800a002800a002800a002800a002800a002800a002800a0028 0 0,word 4362334468 0x3ffffffffff0000000000000000000000000000 0x25e897a25e897a25e897a25e897a25e897a25e897a25e897a25e897a 0 0,word 9646932488 0xfffffffffffffffffc00000000000000000fffc0000000000fffc000 0x6801a006801a006801a006801a006801a006801a006801a006801a0 0 0,word 67645734912 0xfffc0000000000000000000000000000000000000000000000000000 0xf803e00f803e00f803e00f803e00f803e00f803e00f803e00f803e00 0x41041041041041000000000000000000040000000000000000000041000000000000000000040000000 0,word 258111 0x3ffffffffff000000000000000003ffffffffff 0x1dc07701dc07701dc07701dc07701dc07701dc07701dc07701dc077 0 0,word 67679297666 0xfffc00000000000000000000000000000000003fff00000000000000 0xfa47e91fa47e91fa47e91fa47e91fa47e91fa47e91fa47e91fa47e91 0x1001000040001000000000000000000000000000000000000000000000000000000000000000000000 0,word 67712860420 0xfffc00000000000000000fffc0000000000000000000000000000000 0xfc2bf0afc2bf0afc2bf0afc2bf0afc2bf0afc2bf0afc2bf0afc2bf0a 0 0,word 67779985928 0xfffc0000003fff000000000000000000000fffc0000000000fffc000 0xf883e20f883e20f883e20f883e20f883e20f883e20f883e20f883e20 0x1000040000000000000000000000000000000000000000000000000000000000000000000000 0,word 1057222656 0x3ffffffffffffffffffffffff0000000000000000000000000000 0x7c01f007c01f007c01f007c01f007c01f007c01f007c01f007c01f0 0 0,word 67914236944 0xfffc000fffc000000000000000000003fff000000000000000000000 0xf913e44f913e44f913e44f913e44f913e44f913e44f913e44f913e44 0x40040040001000000000000000000000000000000000000000000000000000000000000000000000000 0,word 8724189183 0xfffc0000003fff00000000000000ffffffffffffffffffffffffffff 0xbc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f 0 0,word 9646936008 0xfffffffffffffffffc0000000000fffffffffffffffffc000fffc000 0x6a01a806a01a806a01a806a01a806a01a806a01a806a01a806a01a8 0 0,word 18236900368 0x3fffffffffffffc00000000000003fff000000000000000000000 0x47111c447111c447111c447111c447111c447111c447111c447111c4 0x40040001040040040000000000041000000041000000001000000000040000000000000000001000000000000000000 0,word 8724410888 0xfffc0000003fff0003ffffffffff0000000fffc0000000000fffc000 0x1c007001c007001c007001c007001c007001c007001c007001c0070 0 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def s238S := state s238W [0x8618a28a18618a28a28a28a28a28618618618618618618e18618618a18618618618a2861861860821820861860820820,0x8618a28a18618a28a28a18a28628618618618618618618e18608618a18618218618a2861861860821820861860820820,0x8a18e38a28a18a28a28618618618a28628a18a28628a18a28618a18a18a1862861861861861861821860861820820820,0x8a18e38a28a18a28a28608618218a28628a18a28628a18a28608a18a18a1822861861861861861821860861820820820,0x8628a28e28628618618618a18628a18a28628a18a28628a18618628a28618618a28618618a18608218218a1820860820,0x8a28e38e18a28618618a28628a18628a18a28628a18a28a18a28618e28628a1862861861862860861820862820821820,0x8a28e38e18a28618618a18628618628a18a28628a18a28a18a18618e2862861862861861862860861820862820821820,0x8618a28a18618618618618618618618618618618618618a18618618a1861861861861861861860821820861820820820,0x8618a28a18618618618608618218618618618618618618a18608618a1861821861861861861860821820861820820820]
def s238g2L := childList s238 9 (s238S 498148300628416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g2 : Safe s238 10 (s238S 498148300628416) := childSafe (show SafeList s238 9 s238g2L from (show SafeList s238 9 (s238g2L.drop 0) from (group [vL268,Z,vL269,vL270,Z,vL271,Z,vL272,Z] (group [Z,Z] (done)))))
def s238g3L := childList s238 9 (s238S 498148300563904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g3 : Safe s238 10 (s238S 498148300563904) := childSafe (show SafeList s238 9 s238g3L from (show SafeList s238 9 (s238g3L.drop 0) from (group [vL275,vL276,vL277,vL278] (group [Z,vL279,vL280] (group [vL281,Z,vL282,vL283,vL276,vL284,Z,vL281,Z] (done))))))
def s238g4L := childList s238 9 (s238S 0x71840c10022a00)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g4 : Safe s238 10 (s238S 0x71840c10022a00) := childSafe (show SafeList s238 9 s238g4L from (show SafeList s238 9 (s238g4L.drop 0) from (group [vL288,vL289,vL290,Z,vL291,vL292,vL293] (group [Z,vL294] (group [vL295] (group [vL292] (group [vL296] (group [vL294,vL297,vL298,Z,Z,Z] (done)))))))))
def s238g5L := childList s238 9 (s238S 498148027936192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g5 : Safe s238 10 (s238S 498148027936192) := childSafe (show SafeList s238 9 s238g5L from (show SafeList s238 9 (s238g5L.drop 0) from (group [vL302,vL303,vL304,vL305,vL306,vL307,vL308] (group [Z,Z,vL309,vL162,vL310] (group [Z,vL311,Z] (done))))))
def s238g6L := childList s238 9 (s238S 0x71440810062e01)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g6 : Safe s238 10 (s238S 0x71440810062e01) := childSafe (show SafeList s238 9 s238g6L from (show SafeList s238 9 (s238g6L.drop 0) from (group [Z,Z,Z,Z,Z,Z,Z] (group [Z,Z,Z,Z] (group [Z,Z,Z] (done))))))
def s238g1L := childList s238 10 (s238S 0x71851030810220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g1 : Safe s238 11 (s238S 0x71851030810220) := childSafe (show SafeList s238 10 s238g1L from (show SafeList s238 10 (s238g1L.drop 0) from (group [vL266,vL267] (one s238g2 (group [Z] (group [vL273,vL274] (one s238g3 (group [vL285] (group [vL286,vL287] (one s238g4 (group [vL299] (group [vL300] (group [vL301] (one s238g5 (one s238g6 (group [vL312,vL313,vL314,vL315] (group [Z,Z] (group [vL316,vL317,Z,Z,Z,Z] (done)))))))))))))))))))
def s238g9L := childList s238 8 (s238S 498150717334978)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g9 : Safe s238 9 (s238S 498150717334978) := childSafe (show SafeList s238 8 s238g9L from (show SafeList s238 8 (s238g9L.drop 0) from (group [Z,vL327,Z,Z,Z,vL328,vL329,Z,vL330,Z] (group [Z,Z,Z,Z,Z,Z,Z] (done)))))
def s238g8L := childList s238 9 (s238S 0x718510c0423602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g8 : Safe s238 10 (s238S 0x718510c0423602) := childSafe (show SafeList s238 9 s238g8L from (show SafeList s238 9 (s238g8L.drop 0) from (group [vL318,Z,vL319,vL320,vL321,Z,vL322,vL323] (group [vL324,vL325,vL326] (one s238g9 (group [Z] (group [Br [vL331,vL332,Z,Z,vL333,Z,vL322,Z,Z,Z,Z,Z,Z,Z,Z,Z]] (group [Z,Z] (group [Z,Z,vL326,vL334,vL31,vL335,vL336,vL329,Z,Z,Z,vL337] (done))))))))))
def s238g10L := childList s238 9 (s238S 499264719436226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g10 : Safe s238 10 (s238S 499264719436226) := childSafe (show SafeList s238 9 s238g10L from (show SafeList s238 9 (s238g10L.drop 0) from (group [vL23,vL350,vL351,vL352] (group [vL353,Z,Z,vL354] (group [Z,vL355] (group [Z,Z] (done)))))))
def s238g11L := childList s238 9 (s238S 499247539568066)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g11 : Safe s238 10 (s238S 499247539568066) := childSafe (show SafeList s238 9 s238g11L from (show SafeList s238 9 (s238g11L.drop 0) from (group [vL356] (group [vL357,vL358,vL359,vL360] (group [vL361,vL362,vL363,vL364] (group [vL365] (group [Z,vL366,Z] (done))))))))
def s238g12L := childList s238 9 (s238S 0x71840810053e02)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g12 : Safe s238 10 (s238S 0x71840810053e02) := childSafe (show SafeList s238 9 s238g12L from (show SafeList s238 9 (s238g12L.drop 0) from (group [Z,Z,Z,vL353,Z,Z,Z] (group [Z,Z] (done)))))
def s238g13L := childList s238 9 (s238S 0x71440810064203)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g13 : Safe s238 10 (s238S 0x71440810064203) := childSafe (show SafeList s238 9 s238g13L from (show SafeList s238 9 (s238g13L.drop 0) from (group [Z,Z,vL362,Z,Z] (group [Z] (done)))))
def s238g7L := childList s238 10 (s238S 0x718510c0810222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g7 : Safe s238 11 (s238S 0x718510c0810222) := childSafe (show SafeList s238 10 s238g7L from (show SafeList s238 10 (s238g7L.drop 0) from (one s238g8 (group [vL338] (group [vL339] (group [vL340] (group [vL341] (group [vL342] (group [vL343] (group [vL344] (group [vL345] (group [vL346,vL347,vL348] (group [vL342] (group [vL349] (one s238g10 (one s238g11 (one s238g12 (one s238g13 (group [vL367,vL368,vL369,vL370,vL371] (group [vL372] (group [vL373] (group [Br [vL374,Z,Z],vL375,vL376] (group [vL377,vL378] (done))))))))))))))))))))))))
def s238g15L := childList s238 9 (s238S 0x718510c0024604)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g15 : Safe s238 10 (s238S 0x718510c0024604) := childSafe (show SafeList s238 9 s238g15L from (show SafeList s238 9 (s238g15L.drop 0) from (group [Z,Z,Z,Z,vL384,Z] (group [Z,vL385,Z] (group [Z,vL385,Z,Z] (group [Z,Z,vL385,vL386,Z,Z,Z,Z,Z] (group [Z,Z] (done))))))))
def s238g16L := childList s238 9 (s238S 499247812197828)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g16 : Safe s238 10 (s238S 499247812197828) := childSafe (show SafeList s238 9 s238g16L from (show SafeList s238 9 (s238g16L.drop 0) from (group [vL396,vL397,vL398,vL399] (group [Z,vL400,vL401,vL402,vL403] (group [vL404] (group [Z,vL405,Z] (done)))))))
def s238g14L := childList s238 10 (s238S 0x718510c0c20224)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g14 : Safe s238 11 (s238S 0x718510c0c20224) := childSafe (show SafeList s238 10 s238g14L from (show SafeList s238 10 (s238g14L.drop 0) from (group [vL380] (group [vL381] (group [vL382] (group [vL383] (one s238g15 (group [vL387,vL388,vL389] (group [vL390] (group [vL391] (group [vL392] (group [vL393] (group [vL394] (group [vL395] (one s238g16 (group [vL406,vL394] (group [vL407,vL408,vL409,vL410,vL411] (group [vL412,vL413,vL414] (group [vL415,vL416,vL417] (group [vL418] (done)))))))))))))))))))))
def s238g18L := childList s238 9 (s238S 499264992131525)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g18 : Safe s238 10 (s238S 499264992131525) := childSafe (show SafeList s238 9 s238g18L from (show SafeList s238 9 (s238g18L.drop 0) from (group [vL432,vL433,Z,vL434,Z,Z] (group [Z] (group [Z,Z,vL435] (group [vL436,vL437] (done)))))))
def s238g19L := childList s238 9 (s238S 499247812263365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g19 : Safe s238 10 (s238S 499247812263365) := childSafe (show SafeList s238 9 s238g19L from (show SafeList s238 9 (s238g19L.drop 0) from (group [vL438,vL439,vL440,vL441] (group [Z,vL442,vL443,vL444,vL445] (group [Z,Z] (group [Z,Z,Z] (done)))))))
def s238g20L := childList s238 9 (s238S 0x71840c20453e05)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g20 : Safe s238 10 (s238S 0x71840c20453e05) := childSafe (show SafeList s238 9 s238g20L from (show SafeList s238 9 (s238g20L.drop 0) from (group [vL446,Z,Z,Z,Z,vL447,vL448,Z] (group [vL449,Z] (done)))))
def s238g21L := childList s238 9 (s238S 0x71440c20464206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g21 : Safe s238 10 (s238S 0x71440c20464206) := childSafe (show SafeList s238 9 s238g21L from (show SafeList s238 9 (s238g21L.drop 0) from (group [Z,Z,vL450,Z,Z] (group [vL428,vL444,vL451,vL447,Br [vL327,Z,Z,Z,Z,vL452,Z,Z],Z,vL453] (group [vL428,vL454] (done))))))
def s238g22L := childList s238 9 (s238S 427779556460997)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g22 : Safe s238 10 (s238S 427779556460997) := childSafe (show SafeList s238 9 s238g22L from (show SafeList s238 9 (s238g22L.drop 0) from (group [vL455,vL456,Z,vL457] (group [vL458,Z,Br [vL327,Z,Z,Z,Z,vL452,Z,Z],Z,vL459] (group [vL460,vL461] (done))))))
def s238g17L := childList s238 10 (s238S 0x718510c0c20625)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g17 : Safe s238 11 (s238S 0x718510c0c20625) := childSafe (show SafeList s238 10 s238g17L from (show SafeList s238 10 (s238g17L.drop 0) from (group [vL419] (group [vL420] (group [vL421] (group [vL422] (group [vL423,vL424,vL425] (group [vL426] (group [vL427] (group [vL428,vL428] (group [vL429] (group [vL430] (group [vL431] (one s238g18 (one s238g19 (one s238g20 (one s238g21 (one s238g22 (group [vL462,vL463,vL464,vL465] (group [vL466,vL467,vL468] (group [Br [vL428,vL469,Z,vL425],vL428,vL470,vL425,vL471,vL428] (done))))))))))))))))))))))
def s238g24L := childList s238 9 (s238S 0x1c510c0c20462248)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g24 : Safe s238 10 (s238S 0x1c510c0c20462248) := childSafe (show SafeList s238 9 s238g24L from (show SafeList s238 9 (s238g24L.drop 0) from (group [vL474,Z,vL475,Z,Z,vL20,vL476,Z,Z,Z,Z,Z] (done))))
def s238g26L := childList s238 8 (s238S 0x71443030894e07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g26 : Safe s238 9 (s238S 0x71443030894e07) := childSafe (show SafeList s238 8 s238g26L from (show SafeList s238 8 (s238g26L.drop 0) from (group [vL480,vL481,Z,vL482,vL483,Z,Z,Z,vL484,vL485,vL486,vL487,Z,Z,Z,Z,Z,Z] (done))))
def s238g27L := childList s238 8 (s238S 0x71443020095207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g27 : Safe s238 9 (s238S 0x71443020095207) := childSafe (show SafeList s238 8 s238g27L from (show SafeList s238 8 (s238g27L.drop 0) from (group [vL490,Z,vL491,Z,Z,Z,vL492,vL493,Z,Z,Z,Z,Z,Z,Z,Z] (done))))
def s238g28L := childList s238 8 (s238S 356448463312327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g28 : Safe s238 9 (s238S 356448463312327) := childSafe (show SafeList s238 8 s238g28L from (show SafeList s238 8 (s238g28L.drop 0) from (group [vL491,Z,Z,Z] (group [Z,Z,Z,Z,Z,Z] (done)))))
def s238g25L := childList s238 9 (s238S 0x71443030802607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g25 : Safe s238 10 (s238S 0x71443030802607) := childSafe (show SafeList s238 9 s238g25L from (show SafeList s238 9 (s238g25L.drop 0) from (one s238g26 (group [vL488,Z,vL489] (one s238g27 (group [Z,vL494,vL495] (group [vL496,vL497,Z] (one s238g28 (group [Br [Z,vL498,vL499,vL500,Z,vL501,Z,Z,vL499,Z],Z] (group [Z,vL502,vL503,Z,Z,vL504] (done)))))))))))
def s238g29L := childList s238 9 (s238S 0x1c510c0c20062648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g29 : Safe s238 10 (s238S 0x1c510c0c20062648) := childSafe (show SafeList s238 9 s238g29L from (show SafeList s238 9 (s238g29L.drop 0) from (group [Z,vL505,Z,vL506,Z,vL20] (group [Z,vL507,vL508,Z,vL509,Z] (group [vL510,vL511,Z,Z,Z,Z,Z,Z] (done))))))
def s238g31L := childList s238 8 (s238S 497186220156359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g31 : Safe s238 9 (s238S 497186220156359) := childSafe (show SafeList s238 8 s238g31L from (show SafeList s238 8 (s238g31L.drop 0) from (group [vL517,vL518,vL519,vL519,vL520,vL519,vL519] (group [Z] (group [Z,Z,Z,vL521,vL522] (done))))))
def s238g30L := childList s238 9 (s238S 0x71843030402a07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g30 : Safe s238 10 (s238S 0x71843030402a07) := childSafe (show SafeList s238 9 s238g30L from (show SafeList s238 9 (s238g30L.drop 0) from (group [Z,vL515,Z,vL516] (one s238g31 (group [vL516,Z] (group [vL523] (group [vL516,Z,Z,Z] (group [Z,vL516,vL516,vL524,Z] (done)))))))))
def s238g32L := childList s238 9 (s238S 0x1c610c0c10022a47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g32 : Safe s238 10 (s238S 0x1c610c0c10022a47) := childSafe (show SafeList s238 9 s238g32L from (show SafeList s238 9 (s238g32L.drop 0) from (group [Z,vL525,Z,vL526] (group [Z] (group [vL527,Z,Z] (group [vL528,Z,Z,Z,Z,Z,Z] (done)))))))
def s238g33L := childList s238 9 (s238S 0x1c610c0c10052a47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g33 : Safe s238 10 (s238S 0x1c610c0c10052a47) := childSafe (show SafeList s238 9 s238g33L from (show SafeList s238 9 (s238g33L.drop 0) from (group [vL22,Z,vL22] (group [Z] (group [vL22,vL529,Z,vL22,vL530,Z,Z,Z,vL22,Z] (done))))))
def s238g34L := childList s238 9 (s238S 0x71443030401825a88)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g34 : Safe s238 10 (s238S 0x71443030401825a88) := childSafe (show SafeList s238 9 s238g34L from (show SafeList s238 9 (s238g34L.drop 0) from (group [Z,Z,vL532,Z,Z,Z,Z,Z,Z] (done))))
def s238g35L := childList s238 9 (s238S 0x71443020402e07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g35 : Safe s238 10 (s238S 0x71443020402e07) := childSafe (show SafeList s238 9 s238g35L from (show SafeList s238 9 (s238g35L.drop 0) from (group [Z] (group [vL534,vL163,Z,Z,Z,vL535] (group [Z,vL536,Z,Z,Z] (group [Z,vL537,vL538,Z,Z,Z] (done)))))))
def s238g36L := childList s238 9 (s238S 0x1c510c0810062e48)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g36 : Safe s238 10 (s238S 0x1c510c0810062e48) := childSafe (show SafeList s238 9 s238g36L from (show SafeList s238 9 (s238g36L.drop 0) from (group [vL539,vL540,Z,vL511,Z,Z,Z,vL541,vL20,Z,Z,Z,Z,Z,Z] (done))))
def s238g37L := childList s238 9 (s238S 0x71850c20403a07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g37 : Safe s238 10 (s238S 0x71850c20403a07) := childSafe (show SafeList s238 9 s238g37L from (show SafeList s238 9 (s238g37L.drop 0) from (group [Z,vL543,Z,vL544,Z,Z,Z,Z,Z] (group [Z] (done)))))
def s238g38L := childList s238 9 (s238S 0x71840c20403e07)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g38 : Safe s238 10 (s238S 0x71840c20403e07) := childSafe (show SafeList s238 9 s238g38L from (show SafeList s238 9 (s238g38L.drop 0) from (group [Z,vL545,vL546,Z,Z,vL547,Z,Z,vL548,Z] (group [Z] (done)))))
def s238g23L := childList s238 10 (s238S 0x1c61443030810267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g23 : Safe s238 11 (s238S 0x1c61443030810267) := childSafe (show SafeList s238 10 s238g23L from (show SafeList s238 10 (s238g23L.drop 0) from (group [vL472,vL473] (group [Z] (one s238g24 (group [vL477,vL478,vL479] (one s238g25 (one s238g29 (group [vL512,vL513,vL287,vL514] (one s238g30 (one s238g32 (one s238g33 (group [vL531] (one s238g34 (group [vL533] (one s238g35 (one s238g36 (group [vL542] (one s238g37 (one s238g38 (group [Z,Z] (group [Z] (group [vL549] (group [Br [vL506,vL550,Z,Z,Z,vL551,vL552,vL553,vL20,vL511,Z,Z,Z,Z,Z,Z],vL554] (group [Z,Z] (group [Z] (group [Z] (group [Z,Z,Z] (done)))))))))))))))))))))))))))))
def s238g0L : List St := [s238S 0x71851030810220,s238S 0x718510c0810222,s238S 0x718510c0c10227,s238S 0x718510c0c20224,s238S 0x718510c0c20625,s238S 0x1c61443030810267]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s238g0 : SafeList s238 11 s238g0L := (show SafeList s238 11 (s238g0L.drop 0) from (one s238g1 (one s238g7 (group [vL379] (one s238g14 (one s238g17 (one s238g23 (done))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h238 : SubLB 68702961663 11 := rootsBound s238g0 (lc h233 (lc h232 (lc h228 (lc h227 (lc h231 (lc h226 (lc h202 (lc h201 (lc h200 (lc h199 (lc h198 (lc h197 (lc h196 (lc h195 (lc h194 (lc h193 (lc h192 (lc h191 (lc h190 (lc h189 (lc h104 (lc h145 (lc h144 (lc h143 (lc h142 (lc h141 (lc h103 (lc h140 (lc h139 (lc h138 (lc h137 (lc h136 (lc h135 (lc h134 (lc h65 (lc h64 (lc h63 (lc h62 (lc h61 (lc h60 (lc h59 (lc h58 (lc h57 (lc h56 (lc h55 (lc h54 (lc h53 (lc h52 (lc h51 (lc h50 (lc h49 (lc h48 (lc h47 (lc h46 (lc h45 (lc h44 (lc h27 (lc h26 (lc h25 (lc h24 (lc h23 (lc h22 (lc h21 (lc h20 sbn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def c240 := cfg 68719476735 12 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 [(67662512127,12),(68702961663,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v240 : valid c240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h240 : SubLB 68719476735 12 := bound v240 (lc h239 (lc h238 sbn))

end PEqualNP.Outside.V_meta_124979__k13_aux
namespace PEqualNP.Outside.V_meta_124979__k13_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [0, 18]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [13, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [14, 23]⟩], 24⟩
theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem witnessBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 12 + j.val := by decide
  intro j hj
  exact h ⟨j, hj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem attainable : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9562382057 (6*i.val+j.val)) C := by
  refine ⟨witness, witnessFan, witnessBack, by decide, by decide, ?_⟩
  decide +kernel
end PEqualNP.Outside.V_meta_124979__k13_aux

open PEqualNP.Outside.V_meta_124979__k13_aux in
theorem PEqualNP.Outside.V_meta_124979__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9562382057 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9562382057 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨attainable, fun C hfan _ _ hrep => ?_⟩
  exact lower h240 C hfan hrep
