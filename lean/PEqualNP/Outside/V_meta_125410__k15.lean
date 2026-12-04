import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125410__k15_aux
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
def mkPairs0 (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * 37) % h.length) 0
def mkPre (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  mkPre (mkPairs0 M target cells) ++ mkPairs0 M target cells
lemma hdL_lt (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
  | [], s, h => by simp [hdL] at h
  | x :: l, s, h => by
    simp only [hdL, List.length_cons] at h ⊢
    cases hx : hdP x
    · rw [hx] at h; have := hdL_lt r l (s + 1) h; omega
    · rw [hx] at h
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := hdL_lt r l (s + 1) h; omega
lemma ixH_lt {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
  unfold ixH at h
  split_ifs at h with hl
  · simp at h
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    by_cases hb : t * 37 % (hdL P 0).length < (hdL P 0).length
    · rw [List.getD_eq_getElem _ _ hb]
      have := hdL_lt _ P 0 (List.getElem_mem hb); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma mkPre_length (P : List (ℕ × ℕ)) : (mkPre P).length = if P.length ≤ 64 then 0 else 64 := by
  unfold mkPre ixH; split_ifs <;> simp
lemma mkPre_mem {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ mkPre P) : x ∈ P := by
  unfold mkPre at h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  rw [List.getD_eq_getElem _ _ (ixH_lt hr)]
  exact List.getElem_mem _
lemma valid_mkPairs0 (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs0 M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  rcases List.mem_append.mp hpq with h | h
  · exact valid_mkPairs0 M target cells pq (mkPre_mem h)
  · exact valid_mkPairs0 M target cells pq h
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
def bOneK (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb : ℕ) (pre mid post : List W) (tt pz0 : ℕ) (z : W) (baseZ : ℕ) : Bool :=
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext))))
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    bOneK m60 guard d maxNext sz next a b sa sb pre mid post tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ baseZ)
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
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem stP_eq {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def qCovS (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def qForceFoldS (dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) ws

def fdN (a s : ℕ) : ℕ := Nat.lor a (Nat.shiftRight a s)

def rowT (L x : ℕ) : ℕ := Nat.lor (Nat.add (Nat.land x L) L) x

def colT (d x : ℕ) : ℕ :=
  fdN (fdN (fdN (fdN (fdN x (Nat.mul 16 d)) (Nat.mul 8 d)) (Nat.mul 4 d)) (Nat.mul 2 d)) (Nat.mul 1 d)
def kwForceM (d L H cm full : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qForceFoldS dup ws) fun a1 a2 => stT (Nat.land a1 full) fun x => stT (Nat.land a2 full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)
def kwTop (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (kwRowStarts d n) (Nat.pow 2 d)) 1
def kwFull (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def qFoldR (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
            (Nat.ble B p)) ws
def kwForceR (d L H cm full D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qFoldR (Nat.pow 2 D) dup ws) fun a1 a2 =>
    stT (Nat.land (Nat.shiftRight a1 D) full) fun x => stT (Nat.land (Nat.shiftRight a2 D) full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)

structure V where
  p : ℕ
  m : ℕ
  c : ℕ

def ndf (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)
def vCol (p m U : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ) 0 p (Nat.beq (Nat.land m U) 0))
    (Bool.rec (motive := fun _ => ℕ) m (Nat.lor p m) (Nat.beq (Nat.land m U) 0))
    (Nat.beq (Nat.land p U) 0)
def vMk (U p m : ℕ) : V := ⟨p, m, vCol p m U⟩
def vOf (D U : ℕ) (w : W) : V := vMk U (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)
def vAll (D U : ℕ) (k : List V → Bool) (ws : List W) : List V → Bool :=
  List.rec (motive := fun _ => List V → Bool) k (fun w _ ih acc => ih (vOf D U w :: acc)) ws
def vAcc (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) k
    (fun v _ ih a b c e => ih (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))) vs
def vFix (v : V) (z : ℕ) : V :=
  Bool.rec (motive := fun _ => V)
    (Bool.rec (motive := fun _ => V) ⟨0, 0, 0⟩ ⟨0, 0, Nat.land v.c v.p⟩ (Nat.beq (Nat.land z v.m) 0))
    (Bool.rec (motive := fun _ => V) ⟨0, 0, Nat.land v.c v.m⟩ v (Nat.beq (Nat.land z v.m) 0))
    (Nat.beq (Nat.land z v.p) 0)
def vUp1 (on : ℕ) (v : V) : V :=
  Bool.rec (motive := fun _ => V) (vFix v (Nat.land v.c on)) v (Nat.beq (Nat.land v.c on) 0)
def vUpd (on : ℕ) (k : List V → Bool) (vs : List V) : List V → Bool :=
  List.rec (motive := fun _ => List V → Bool) k (fun v _ ih acc => ih (vUp1 on v :: acc)) vs
def rowS (d L H cm x : ℕ) : ℕ := Nat.mul (Nat.shiftRight (Nat.land H (rowT L x)) (Nat.pred d)) cm
def colS (d cm RS x : ℕ) : ℕ := Nat.mul (Nat.land cm (colT d x)) RS
def vR4 (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (on A B C E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) (vUpd on (fun vs' => ih vs' A B C E) vs []) (ih vs A B C E) (Nat.beq on 0))
      (Nat.beq (Nat.land C E) 0))
    (Nat.beq (Nat.land A B) 0)
def vR3 (d L H cm RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b fp fn on : ℕ) : Bool :=
  vR4 ih vs on
    (Nat.lor A (rowS d L H cm (Nat.lor fp (ndf C b))))
    (Nat.lor B (rowS d L H cm (Nat.lor fn (ndf E a))))
    (Nat.lor C (colS d cm RS (Nat.lor fn (ndf A a))))
    (Nat.lor E (colS d cm RS (Nat.lor fp (ndf B b))))
def vR2 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m g : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (vR3 d L H cm RS ih vs A B C E a b (ndf full (Nat.lor m c1)) (ndf full (Nat.lor p c1)) (ndf full (Nat.lor g c2)))
    (Nat.beq (ndf full (Nat.lor g c1)) 0)
def vR1 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m : ℕ) : Bool :=
  vR2 d L H cm full RS ih vs A B C E a b c1 c2 p m (Nat.lor p m)
def vR0 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 : ℕ) : Bool :=
  vR1 d L H cm full RS ih vs A B C E a b c1 c2 (ndf a (Nat.lor B C)) (ndf b (Nat.lor A E))
def vRound (d L H cm full RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih vs A B C E => vAcc (vR0 d L H cm full RS ih vs A B C E) vs 0 0 0 0)
def qProp (fuel d L H cm full RS D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun u1 u2 =>
      vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => vRound d L H cm full RS fuel vs 0 0 0 0) ws []
def kwGuardQ (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwTop n d) fun H => stT (kwFull n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (kwRowStarts d n) fun RS => qProp 4 d L H cm full RS D ws) (Nat.ble 1 d))
       (kwForceR d L H cm full D ws))
    (Nat.beq k (Nat.succ (lenW ws)))
def kwGuardH (m60 cell target k : ℕ) (ws : List W) : Bool := kwGuardQ cell target k ws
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
            (fun k2 _ ls pz ws => kwGuardH m60 cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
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
  unfold bOne bOneL bOneG bOneK kidsBOne rOfW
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
  change !(kwGuardH m60 cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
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
    (q : Q2Fact (mkPairs0 M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs0 M t cells) lanes v) :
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
theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · have h1 : Nat.beq a 0 = false := by
      cases hh : Nat.beq a 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [h1]; symm; simpa using h
theorem qCovS_eq (ws : List W) : qCovS ws = qUnsignedCovers ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qCovS (w :: ws) = stP (qCovS ws)
      (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qUnsignedCovers]
    rfl
theorem qForceFoldS_eq (dup : ℕ) (ws : List W) : qForceFoldS dup ws = qForceFold dup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qForceFoldS dup (w :: ws) = stP (qForceFoldS dup ws)
      (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qForceFold, qSignedMasks, qPairOr, nbeq0]
    generalize qForceFold dup ws = tail
    obtain ⟨t1, t2⟩ := tail
    have e1 : Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0 = (w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 := rfl
    have e2 : Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)
        = (w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) := rfl
    simp only [e1, e2]
    by_cases hp : ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) = 0
    · simp [hp]
    · by_cases hq : ((w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)) = 0
      · simp [hp, hq]
        cases ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 == 0) <;> rfl
      · simp [hp, hq]
        rw [beq_false_of_ne hp, beq_false_of_ne hq]
theorem fdN_bit {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
  have h' : (a ||| (a >>> s)).testBit r = true := h
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
  exact h'
theorem fdN_ex {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
    ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
  intro r h
  rcases fdN_bit h with h | h
  · exact ha r h
  · obtain ⟨t, ht⟩ := ha _ h
    refine ⟨c + t, ?_⟩
    have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
      show r + (c + t) * d = r + c * d + t * d
      rw [Nat.add_mul]; omega
    rw [e]; exact ht
theorem colT_bit {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
  fdN_ex (fdN_ex (fdN_ex (fdN_ex (fdN_ex (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem rowT_bit {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
    (h : (rowT L x).testBit (i * d + (d - 1)) = true) : ∃ j < d, x.testBit (i * d + j) = true := by
  by_contra hc
  have hz : ∀ j < d, x.testBit (i * d + j) = false := by
    intro j hj
    cases hx : x.testBit (i * d + j)
    · rfl
    · exact absurd ⟨j, hj, hx⟩ hc
  have h' : (((x &&& L) + L) ||| x).testBit (i * d + (d - 1)) = true := h
  rw [Nat.testBit_lor, hz (d - 1) (by omega), Bool.or_false] at h'
  generalize hm : i * d = m at *
  have hA : ∀ r, m ≤ r → ((x &&& L) % 2 ^ (m + d)).testBit r = false := by
    intro r hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
    by_cases hr2 : r < m + d
    · have := hz (r - m) (by omega)
      rw [show m + (r - m) = r by omega] at this
      simp [this]
    · simp [hr2]
  have hB : L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    rw [Nat.testBit_mod_two_pow]
    by_cases hr2 : r < m + d
    · rw [show r = m + (d - 1) by omega, ← hm, hL i hi]; simp
    · simp [hr2]
  have key : (x &&& L) % 2 ^ (m + d) + L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have hm0 : m = 0 := by rw [← hm, h0]; simp
      have : (x &&& L) % 2 ^ (m + d) < 2 ^ 0 := Nat.lt_pow_two_of_testBit _ (fun r hr => hA r (by omega))
      have e : (2:ℕ) ^ 0 = 1 := rfl
      omega
    · have hprev : L.testBit (m - 1) = false := by
        have := hL (i - 1) (by omega)
        have e : (i - 1) * d + (d - 1) = m - 1 := by
          rw [Nat.sub_mul, hm]; have : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
          omega
        rwa [e] at this
      have hmd : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
      have hA' : (x &&& L) % 2 ^ (m + d) < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        by_cases e : r = m - 1
        · rw [e, Nat.testBit_mod_two_pow, Nat.testBit_land, hprev]; simp
        · exact hA r (by omega)
      have hlo : (L % 2 ^ (m + d)) % 2 ^ m < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases e : r = m - 1
        · rw [e, hprev]; simp
        · have : ¬ r < m := by omega
          simp [this]
      have hhi : (L % 2 ^ (m + d)) / 2 ^ m < 2 ^ (d - 1) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]; exact hB
      have hdm := Nat.div_add_mod (L % 2 ^ (m + d)) (2 ^ m)
      have e2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ]
        omega
      have hmul : 2 ^ m * ((L % 2 ^ (m + d)) / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hhi
      rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
      omega
  have hlt : ((x &&& L) + L) % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rw [Nat.add_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) key
  have hf := Nat.testBit_lt_two_pow hlt
  rw [Nat.testBit_mod_two_pow] at hf
  have : m + (d - 1) < m + d := by omega
  simp [this, h'] at hf
theorem kwTop_bit {n d r : ℕ} : (kwTop n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
  have e : kwTop n d = (kwRowStarts d n * 2 ^ d) >>> 1 := rfl
  rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, kwRowStarts_bit]
  constructor
  · rintro ⟨h1, i, hi, h2⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at h2
    · exact ⟨i, hi, h0, by omega⟩
  · rintro ⟨i, hi, h0, h⟩
    exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (kwFull n d).testBit r = true ↔ r < n * d := by
  have e : kwFull n d = 2 ^ (n * d) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem kwForceM_of {n d : ℕ} {ws : List W} (h : kwForce n d (kwRowStarts d n) ws = true) :
    kwForceM d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) ws = true := by
  unfold kwForceM
  simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq]
  unfold kwForce qForceMasks at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hr, hc⟩ := h
  generalize (qForceFold (qUnsignedCovers ws).2 ws).1 = a1 at *
  generalize (qForceFold (qUnsignedCovers ws).2 ws).2 = a2 at *
  have hfull : ∀ a q : ℕ, (Nat.land a (kwFull n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
    intro a q hq
    have hq' : (a &&& kwFull n d).testBit q = true := hq
    rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at hq'
    exact hq'
  have hrow : Nat.land (kwTop n d) (Nat.land (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)))
      (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : (kwTop n d &&& (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)) &&&
      rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at hne'
    obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := hne'
    have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
      intro i hi
      have e : (Nat.xor (kwFull n d) (kwTop n d)) = kwFull n d ^^^ kwTop n d := rfl
      have hlt : i * d + (d - 1) < n * d := by
        have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
        rw [Nat.add_mul] at this; omega
      rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
    obtain ⟨j1, hj1, hx⟩ := rowT_bit hd hL hi h1
    obtain ⟨j2, hj2, hy⟩ := rowT_bit hd hL hi h2
    have b : (kwRowBits (kwRowStarts d n) d a1 &&& kwRowBits (kwRowStarts d n) d a2).testBit (i * d) = true := by
      simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one]
      exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (hfull _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (hfull _ _ hy).1⟩
    rw [hr] at b; simp at b
  have hcol : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (kwFull n d))) (colT d (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (kwFull n d)) &&& colT d (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hne'
    obtain ⟨hrd, h1, h2⟩ := hne'
    obtain ⟨t1, hx⟩ := colT_bit h1
    obtain ⟨t2, hy⟩ := colT_bit h2
    have tn : ∀ t, r + t * d < n * d → t < n := by
      intro t ht
      exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
    have b : (kwColBits n d a1 &&& kwColBits n d a2).testBit r = true := by
      simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit]
      exact ⟨⟨hrd, t1, tn _ (hfull _ _ hx).2, (hfull _ _ hx).1⟩, hrd, t2, tn _ (hfull _ _ hy).2, (hfull _ _ hy).1⟩
    rw [hc] at b; simp at b
  rw [hrow, hcol]
  cases Nat.beq (Nat.land a1 (kwFull n d)) 0 <;> cases Nat.beq (Nat.land a2 (kwFull n d)) 0 <;> rfl
theorem shW_eq (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
    (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e, ih]; rfl
theorem preD_eq (M t : ℕ) (cells : List ℕ) :
    preD (kwPos M t cells).length (kwNeg M t cells).length = (mkPre (mkPairs0 M t cells)).length := by
  have e : mkPairs0 M t cells = kwPairs (kwPos M t cells) (kwNeg M t cells) := rfl
  rw [mkPre_length, e, kwPairs_length]
  unfold preD
  cases h : Nat.ble (Nat.mul (kwPos M t cells).length (kwNeg M t cells).length) 64
  · have : ¬ (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := fun hh => by
      rw [← Nat.ble_eq] at hh
      exact Bool.false_ne_true (h.symm.trans hh)
    rw [if_neg this]
  · have hh : (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := Nat.ble_eq.mp h
    rw [if_pos hh]
theorem loOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_loOf, testBit_loOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]
theorem hiOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]
theorem WWF_shift {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
    WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
  sub := h.sub
  hlo := by show w.lo >>> A.length = _; rw [h.hlo, loOf_shift]
  hhi := by show w.hi >>> A.length = _; rw [h.hhi, hiOf_shift]
  hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
  hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
  ha := h.ha
  hb := h.hb
  hc := h.hc
theorem qForce_shift {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length)
      (shW (preD (kwPos M t cells).length (kwNeg M t cells).length) ws) = true := by
  rw [preD_eq, shW_eq]
  have e : (ws.map fun w => (⟨w.tt, w.lo >>> (mkPre (mkPairs0 M t cells)).length, w.hi >>> (mkPre (mkPairs0 M t cells)).length,
      w.s0 >>> (mkPre (mkPairs0 M t cells)).length, w.s1 >>> (mkPre (mkPairs0 M t cells)).length, w.a, w.b, w.c⟩ : W)).map W.tt
      = ws.map W.tt := by
    rw [List.map_map]; rfl
  refine qForce_mkPairs (lanes := lanes) ?_ ?_
  · rw [e]
    exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact WWF_shift (hf u hu)
theorem bleS (D p : ℕ) : Nat.ble (Nat.pow 2 D) p = !Nat.beq (Nat.shiftRight p D) 0 := by
  have e : Nat.shiftRight p D = p / 2 ^ D := Nat.shiftRight_eq_div_pow p D
  rw [e]
  cases h : Nat.ble (Nat.pow 2 D) p
  · have h1 : ¬ 2 ^ D ≤ p := fun hh => by
      have := Nat.ble_eq.mpr hh
      exact Bool.false_ne_true (h.symm.trans this)
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · have h1 : 2 ^ D ≤ p := Nat.ble_eq.mp h
    have h2 : 0 < p / 2 ^ D := Nat.div_pos h1 (Nat.two_pow_pos D)
    cases h3 : Nat.beq (p / 2 ^ D) 0
    · rfl
    · have := Nat.beq_eq.mp h3; omega
theorem qCovS_sh (D : ℕ) (ws : List W) :
    qCovS (shW D ws) = (Nat.shiftRight (qCovS ws).1 D, Nat.shiftRight (qCovS ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e1 : ∀ (v : W) (vs : List W), qCovS (v :: vs) =
        (v.s1 ||| (qCovS vs).1, (v.s1 &&& (qCovS vs).1) ||| (qCovS vs).2) := by
      intro v vs
      have h : qCovS (v :: vs) = stP (qCovS vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
        (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
      rw [h]; simp only [stP_eq, stT_eq]; rfl
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e2, e1, e1, ih]
    refine Prod.ext ?_ ?_
    · exact (Nat.shiftRight_or_distrib).symm
    · change ((w.s1 >>> D) &&& ((qCovS ws).1 >>> D)) ||| ((qCovS ws).2 >>> D) = ((w.s1 &&& (qCovS ws).1) ||| (qCovS ws).2) >>> D
      rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem qFoldR_sh (D dup : ℕ) (ws : List W) :
    qForceFoldS (Nat.shiftRight dup D) (shW D ws) =
      (Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), qForceFoldS dp (v :: vs) =
        stP (qForceFoldS dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
    have f2 : ∀ (v : W) (vs : List W), qFoldR (Nat.pow 2 D) dup (v :: vs) =
        stP (qFoldR (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
            (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
    rw [e2, f1, f2, ih]
    simp only [stP_eq, stT_eq, bleS]
    have eu : Nat.xor (Nat.shiftRight w.s1 D) (Nat.land (Nat.shiftRight w.s1 D) (Nat.shiftRight dup D)) =
        Nat.shiftRight (Nat.xor w.s1 (Nat.land w.s1 dup)) D := by
      change (w.s1 >>> D) ^^^ ((w.s1 >>> D) &&& (dup >>> D)) = (w.s1 ^^^ (w.s1 &&& dup)) >>> D
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib]
    rw [eu]
    generalize Nat.xor w.s1 (Nat.land w.s1 dup) = u
    have ep : Nat.land (Nat.shiftRight u D) (Nat.shiftRight w.s0 D) = Nat.shiftRight (Nat.land u w.s0) D := by
      change (u >>> D) &&& (w.s0 >>> D) = (u &&& w.s0) >>> D
      rw [Nat.shiftRight_and_distrib]
    rw [ep]
    generalize Nat.land u w.s0 = p
    have eq : Nat.xor (Nat.shiftRight u D) (Nat.shiftRight p D) = Nat.shiftRight (Nat.xor u p) D := by
      change (u >>> D) ^^^ (p >>> D) = (u ^^^ p) >>> D
      rw [Nat.shiftRight_xor_distrib]
    rw [eq]
    generalize Nat.xor u p = q
    have eo : ∀ a b : ℕ, Nat.lor (Nat.shiftRight a D) (Nat.shiftRight b D) = Nat.shiftRight (Nat.lor a b) D := by
      intro a b
      change (a >>> D) ||| (b >>> D) = (a ||| b) >>> D
      rw [Nat.shiftRight_or_distrib]
    rw [eo, eo]
    cases Nat.beq (Nat.shiftRight p D) 0 <;> cases Nat.beq (Nat.shiftRight q D) 0 <;> rfl
theorem kwForceR_eq (d L H cm full D : ℕ) (ws : List W) :
    kwForceR d L H cm full D ws = kwForceM d L H cm full (shW D ws) := by
  unfold kwForceR kwForceM
  simp only [stP_eq, stT_eq]
  rw [qCovS_sh]
  simp only [qFoldR_sh]

def pickM (I : List W) : ℕ → List W :=
  List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
    (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def rootM (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (pickM I m)), pickM I m⟩
theorem all_of_eq {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
  subst e; exact h
theorem tb_ndf (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
  have e : ndf x y = x ^^^ (x &&& y) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_land]
  cases x.testBit r <;> cases y.testBit r <;> rfl
theorem tb_lor (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem tb_land (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem tb_xor (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem tb_shr (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
  apply Nat.exists_testBit_of_ne_zero
  intro e; subst e; exact Bool.noConfusion h
theorem mulRow {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
    ∀ r, (z * (2 ^ d - 1)).testBit r = true → z.testBit (r / d * d) = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hk r hr
    by_cases z0 : z = 0
    · subst z0; simp at hr
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hz; omega
      · exact h
    have hlow : z % 2 ^ d ≤ 1 := by
      have : z % 2 ^ d < 2 ^ 1 := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_mod_two_pow]
        by_cases h1 : i < d
        · cases hb : z.testBit i
          · simp
          · have := hk i hb; rw [Nat.mod_eq_of_lt h1] at this; omega
        · simp [h1]
      omega
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hb : z % 2 ^ d * (2 ^ d - 1) < 2 ^ d := by
      calc _ ≤ 1 * (2 ^ d - 1) := Nat.mul_le_mul_right _ hlow
        _ < 2 ^ d := by omega
    have e : z * (2 ^ d - 1) = 2 ^ d * (z / 2 ^ d * (2 ^ d - 1)) + z % 2 ^ d * (2 ^ d - 1) := by
      conv_lhs => rw [← Nat.div_add_mod z (2 ^ d)]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.testBit_two_pow_mul_add _ hb] at hr
    by_cases h : r < d
    · rw [ite_eq_left h] at hr
      rw [Nat.div_eq_of_lt h, Nat.zero_mul]
      have : z % 2 ^ d = 1 := by
        rcases Nat.lt_or_ge (z % 2 ^ d) 1 with h0 | h0
        · have : z % 2 ^ d = 0 := by omega
          rw [this, Nat.zero_mul, Nat.zero_testBit] at hr; exact Bool.noConfusion hr
        · omega
      have h2 : (z % 2 ^ d).testBit 0 = true := by rw [this]; rfl
      rw [Nat.testBit_mod_two_pow] at h2
      simpa [hd] using h2
    · rw [ite_eq_right h] at hr
      have hlt : z / 2 ^ d < 2 ^ (n - d) := by
        by_cases hdn : d ≤ n
        · rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add]; rwa [Nat.sub_add_cancel hdn]
        · have : z < 2 ^ d := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.div_eq_of_lt this]; exact Nat.two_pow_pos _
      have h3 := ih (n - d) (by omega) (z / 2 ^ d) hlt (by
        intro k hk2
        rw [Nat.testBit_div_two_pow] at hk2
        have := hk _ hk2
        rwa [Nat.add_mod_right] at this) (r - d) hr
      rw [Nat.testBit_div_two_pow] at h3
      have e2 : (r - d) / d * d + d = r / d * d := by
        have : r / d = (r - d) / d + 1 := by
          conv_lhs => rw [show r = (r - d) + d by omega]
          exact Nat.add_div_right _ hd
        rw [this, Nat.add_mul, Nat.one_mul]
      rwa [e2] at h3
theorem rowS_bit {n d x r : ℕ} (hd : 0 < d)
    (h : (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
    r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
  have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
    intro i hi
    have hlt : i * d + (d - 1) < n * d := by
      have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
      rw [Nat.add_mul] at this; omega
    rw [tb_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  generalize hz : Nat.shiftRight (Nat.land (kwTop n d) (rowT (Nat.xor (kwFull n d) (kwTop n d)) x)) (Nat.pred d) = z at *
  have hzb : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
    intro k hk
    rw [← hz, tb_shr, tb_land, Bool.and_eq_true, kwTop_bit] at hk
    obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
    have e' : d - 1 + k = i * d + (d - 1) := e
    refine ⟨i, hi, by omega, ?_⟩
    have h2' : (rowT (Nat.xor (kwFull n d) (kwTop n d)) x).testBit (d - 1 + k) = true := h2
    rw [e'] at h2'
    exact rowT_bit hd hL hi h2'
  have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
  have h1 := mulRow hd z z Nat.lt_two_pow_self (fun k hk => by
    obtain ⟨i, _, e, _⟩ := hzb k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
  obtain ⟨i, hi, e, j, hj, hx⟩ := hzb _ h1
  have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
  refine ⟨?_, i * d + j, ?_, hx⟩
  · rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
  · rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem mulCol {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * kwRowStarts d n < 2 ^ (n * d) ∧
    ∀ r, (c * kwRowStarts d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
  intro n
  induction n with
  | zero => exact ⟨by simp [kwRowStarts], fun r h => by simp [kwRowStarts] at h⟩
  | succ n ih =>
    have hlt : kwRowStarts d n < 2 ^ (n * d) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases hb : (kwRowStarts d n).testBit i
      · rfl
      · obtain ⟨j, hj, e⟩ := (kwRowStarts_bit d n i).mp hb
        have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
        omega
    have e0 : kwRowStarts d (n + 1) = 2 ^ (n * d) * 1 + kwRowStarts d n := by
      rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
    have e : c * kwRowStarts d (n + 1) = 2 ^ (n * d) * c + c * kwRowStarts d n := by
      rw [e0, Nat.mul_add, Nat.mul_one, Nat.mul_comm c]
    constructor
    · rw [e, Nat.add_mul, Nat.one_mul, Nat.pow_add]
      calc _ < 2 ^ (n * d) * c + 2 ^ (n * d) := Nat.add_lt_add_left ih.1 _
        _ = 2 ^ (n * d) * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    · intro r hr
      rw [e, Nat.testBit_two_pow_mul_add _ ih.1] at hr
      by_cases h : r < n * d
      · rw [ite_eq_left h] at hr
        obtain ⟨h1, h2⟩ := ih.2 r hr
        exact ⟨by rw [Nat.add_mul]; omega, h2⟩
      · rw [ite_eq_right h] at hr
        have hrd : r - n * d < d := by
          by_contra hge
          have : c < 2 ^ (r - n * d) := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow this] at hr; exact Bool.noConfusion hr
        refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
        have : r % d = r - n * d := by
          conv_lhs => rw [show r = (r - n * d) + n * d by omega]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrd]
        rwa [this]
theorem colS_bit {n d x r : ℕ} (hd : 0 < d)
    (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) x).testBit r = true) :
    r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
  have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [tb_land]
    have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
      have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
      rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [this]; rfl
  obtain ⟨h1, h2⟩ := (mulCol hd hc n).2 r h
  refine ⟨h1, ?_⟩
  rw [tb_land, Bool.and_eq_true] at h2
  obtain ⟨t, ht⟩ := colT_bit h2.2
  exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem vAll_eq (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
  induction ws with
  | nil => intro acc; rfl
  | cons w ws ih =>
    intro acc
    have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
    rw [e, ih]; simp
theorem vUpd_eq (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
  induction vs with
  | nil => intro acc; rfl
  | cons v vs ih =>
    intro acc
    have e : vUpd on k (v :: vs) acc = vUpd on k vs (vUp1 on v :: acc) := rfl
    rw [e, ih]; simp
def orF (f : V → ℕ) : List V → ℕ → ℕ
  | [], a => a
  | v :: vs, a => orF f vs (Nat.lor a (f v))
def dupF : List V → ℕ → ℕ → ℕ
  | [], _, e => e
  | v :: vs, c, e => dupF vs (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))
theorem vAcc_eq (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
    vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
  induction vs with
  | nil => intros; rfl
  | cons v vs ih =>
    intro a b c e
    have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
    rw [h, ih]; rfl
theorem orF_bit (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
    (orF f vs a).testBit r = true := by
  induction vs with
  | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
  | cons v vs ih =>
    intro a h
    apply ih
    rw [tb_lor, Bool.or_eq_true]
    rcases h with h | ⟨u, hu, hb⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨u, hu, hb⟩

theorem dupF_bit {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
    e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
    ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
  induction L with
  | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
  | cons z L ih =>
    intro c e h
    obtain ⟨h1, h2, h3⟩ := ih _ _ h
    rw [tb_lor, tb_land, Bool.or_eq_false_iff] at h1
    rw [tb_lor, Bool.or_eq_true] at h2
    have hz : c.testBit r = true → z.1.c.testBit r = false := by
      intro hc; have := h1.2; rw [hc, Bool.true_and] at this; exact this
    refine ⟨h1.1, ?_, ?_⟩
    · intro hc x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hz hc
      · exact h2 (Or.inl hc) x hx
    · intro x hx y hy bx by'
      rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp hy with ey | my
      · rw [ex, ey]
      · rw [ex] at bx; rw [h2 (Or.inr bx) y my] at by'; exact Bool.noConfusion by'
      · rw [ey] at by'; rw [h2 (Or.inr by') x mx] at bx; exact Bool.noConfusion bx
      · exact h3 x mx y my bx by'

structure QD (N d : ℕ) (T : List ℕ) where
  row : ℕ → Bool
  col : ℕ → Bool
  kap : ℕ → Option Bool
  sp : ℕ → ℕ → Bool
  sm : ℕ → ℕ → Bool
  h1 : ∀ r < N, row (r / d) = true → col (r % d) = false → ∃ t ∈ T, kap t = none ∧ sp t r = true
  h2 : ∀ r < N, row (r / d) = false → col (r % d) = true → ∃ t ∈ T, kap t = none ∧ sm t r = true
  h3 : ∀ r < N, row (r / d) = col (r % d) → ∃ t ∈ T, (kap t = some true ∧ sp t r = true) ∨ (kap t = some false ∧ sm t r = true)
  hx : ∀ t r, sp t r = true → sm t r = true → False
def VOk {N d : ℕ} {T : List ℕ} (q : QD N d T) (v : V) (t : ℕ) : Prop :=
  ((∀ r < N, v.p.testBit r = q.sp t r ∧ v.m.testBit r = q.sm t r) ∨ ((∀ r, v.p.testBit r = false ∧ v.m.testBit r = false) ∧ q.kap t ≠ none)) ∧
  (q.kap t = some true → ∀ r < N, q.sp t r = true → v.c.testBit r = true) ∧
  (q.kap t = some false → ∀ r < N, q.sm t r = true → v.c.testBit r = true)
theorem vUp1_ok {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
    (hon : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
      ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
    VOk q (vUp1 on v) t := by
  unfold vUp1
  cases hz : Nat.beq (Nat.land v.c on) 0
  · show VOk q (vFix v (Nat.land v.c on)) t
    unfold vFix
    have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
      intro r hr
      rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨hc, ho⟩, hp⟩ := hr
      obtain ⟨hN, hk⟩ := hon r ho hc
      rcases hv.1 with he | ⟨he, _⟩
      · refine ⟨?_, fun r hr => (he r hr).1⟩
        rcases hk with hk | hk
        · exact hk.1
        · have := (he r hN).1; rw [hp] at this
          exact (q.hx t r this.symm hk.2).elim
      · rw [(he r).1] at hp; exact Bool.noConfusion hp
    have um : ∀ r, (Nat.land (Nat.land v.c on) v.m).testBit r = true → q.kap t = some false ∧ ∀ r < N, v.m.testBit r = q.sm t r := by
      intro r hr
      rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨hc, ho⟩, hp⟩ := hr
      obtain ⟨hN, hk⟩ := hon r ho hc
      rcases hv.1 with he | ⟨he, _⟩
      · refine ⟨?_, fun r hr => (he r hr).2⟩
        rcases hk with hk | hk
        · have := (he r hN).2; rw [hp] at this
          exact (q.hx t r hk.2 this.symm).elim
        · exact hk.1
      · rw [(he r).2] at hp; exact Bool.noConfusion hp
    cases hp : Nat.beq (Nat.land (Nat.land v.c on) v.p) 0 <;> cases hm : Nat.beq (Nat.land (Nat.land v.c on) v.m) 0
    · obtain ⟨r, hr⟩ := bne0 hp
      obtain ⟨r', hr'⟩ := bne0 hm
      have a := (up r hr).1; have b := (um r' hr').1
      rw [a] at b; exact Bool.noConfusion (Option.some.inj b)
    · obtain ⟨r, hr⟩ := bne0 hp
      obtain ⟨a, b⟩ := up r hr
      refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
      · intro hk r hr hs
        show (Nat.land v.c v.p).testBit r = true
        rw [tb_land, hv.2.1 hk r hr hs, b r hr, hs]; rfl
      · intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
    · obtain ⟨r, hr⟩ := bne0 hm
      obtain ⟨a, b⟩ := um r hr
      refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
      · intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
      · intro hk r hr hs
        show (Nat.land v.c v.m).testBit r = true
        rw [tb_land, hv.2.2 hk r hr hs, b r hr, hs]; rfl
    · exact hv
  · exact hv
theorem vRound_sound {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
    (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
    (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
    (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
    (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
    (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
    vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      fuel (L.map Prod.fst) A B C E = true := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro L A B C E hL hT hA hB hC hE
    have e : vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      (vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
    rw [e, vAcc_eq]
    have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
    have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1 h2
      obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
      obtain ⟨x, hx, rfl⟩ := hT t ht
      rcases (hL x hx).1 with he | ⟨_, he⟩
      · exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
      · exact (he hk).elim
    have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1 h2
      obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
      obtain ⟨x, hx, rfl⟩ := hT t ht
      rcases (hL x hx).1 with he | ⟨_, he⟩
      · exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
      · exact (he hk).elim
    have gc0 : ∀ r < n * d, q.row (r / d) = q.col (r % d) → ∃ x ∈ L, x.1.c.testBit r = true ∧
        ((q.kap x.2 = some true ∧ q.sp x.2 r = true) ∨ (q.kap x.2 = some false ∧ q.sm x.2 r = true)) := by
      intro r hr h1
      obtain ⟨t, ht, hk⟩ := q.h3 r hr h1
      obtain ⟨x, hx, rfl⟩ := hT t ht
      refine ⟨x, hx, ?_, hk⟩
      rcases hk with hk | hk
      · exact (hL x hx).2.1 hk.1 r hr hk.2
      · exact (hL x hx).2.2 hk.1 r hr hk.2
    have gc : ∀ r < n * d, q.row (r / d) = q.col (r % d) → (orF V.c (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1
      obtain ⟨x, hx, hb, _⟩ := gc0 r hr h1
      exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
    have gu := fun r => dupF_bit (r := r) L 0 0
    generalize orF V.p (L.map Prod.fst) 0 = a at *
    generalize orF V.m (L.map Prod.fst) 0 = b at *
    generalize orF V.c (L.map Prod.fst) 0 = c1 at *
    generalize dupF (L.map Prod.fst) 0 0 = c2 at *
    unfold vR0 vR1 vR2
    have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
      intro r hr h1 h2
      rw [tb_ndf, tb_lor, ga r hr h1 h2]
      cases hb : B.testBit r
      · cases hc : C.testBit r
        · rfl
        · rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
      · rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
    have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
      intro r hr h1 h2
      rw [tb_ndf, tb_lor, gb r hr h1 h2]
      cases hb : A.testBit r
      · cases hc : E.testBit r
        · rfl
        · rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
      · rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
    generalize ndf a (Nat.lor B C) = p at *
    generalize ndf b (Nat.lor A E) = m at *
    have cov : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
      cases h : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
        obtain ⟨hN, hr⟩ := hr
        cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
        · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
        · rw [gm r hN h1 h2] at hr; simp at hr
        · rw [gp r hN h1 h2] at hr; simp at hr
        · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · rfl
    rw [cov]
    show vR3 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) _ _ A B C E a b _ _ _ = true
    have ffp : ∀ r, (ndf (kwFull n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
      intro r hr
      rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · rw [gm r hN h1 h2] at hr; simp at hr
      · exact ⟨rfl, rfl⟩
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    have ffn : ∀ r, (ndf (kwFull n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
      intro r hr
      rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · exact ⟨rfl, rfl⟩
      · rw [gp r hN h1 h2] at hr; simp at hr
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    have fon : ∀ r, (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
      intro r hr
      rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases hc : c2.testBit r
      · refine ⟨?_, rfl⟩
        cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
        · rfl
        · rw [gm r hN h1 h2] at hr; simp at hr
        · rw [gp r hN h1 h2] at hr; simp at hr
        · rfl
      · rw [hc] at hr; simp at hr
    generalize ndf (kwFull n d) (Nat.lor m c1) = fp at *
    generalize ndf (kwFull n d) (Nat.lor p c1) = fn at *
    generalize ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2) = on at *
    unfold vR3
    have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
        r < n * d ∧ q.row (r / d) = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hA r hr
      · obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffp r' hx).2.1
        · obtain ⟨hN', hcol⟩ := hC r' hx
          cases h1 : q.row (r' / d)
          · rw [gb r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
          · rfl
    have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
        r < n * d ∧ q.row (r / d) = false := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hB r hr
      · obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffn r' hx).2.1
        · obtain ⟨hN', hcol⟩ := hE r' hx
          cases h1 : q.row (r' / d)
          · rfl
          · rw [ga r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
    have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a)))).testBit r = true →
        r < n * d ∧ q.col (r % d) = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hC r hr
      · obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffn r' hx).2.2
        · obtain ⟨hN', hrow⟩ := hA r' hx
          cases h1 : q.col (r' % d)
          · rw [ga r' hN' hrow h1] at hb; exact Bool.noConfusion hb
          · rfl
    have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b)))).testBit r = true →
        r < n * d ∧ q.col (r % d) = false := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hE r hr
      · obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffp r' hx).2.2
        · obtain ⟨hN', hrow⟩ := hB r' hx
          cases h1 : q.col (r' % d)
          · rfl
          · rw [gb r' hN' hrow h1] at hb; exact Bool.noConfusion hb
    generalize Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
    generalize Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
    generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a))) = C' at *
    generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b))) = E' at *
    unfold vR4
    have z1 : Nat.beq (Nat.land A' B') 0 = true := by
      cases h : Nat.beq (Nat.land A' B') 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_land, Bool.and_eq_true] at hr
        have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
      · rfl
    have z2 : Nat.beq (Nat.land C' E') 0 = true := by
      cases h : Nat.beq (Nat.land C' E') 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_land, Bool.and_eq_true] at hr
        have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
      · rfl
    rw [z1, z2]
    cases hon : Nat.beq on 0
    · show vUpd on _ (L.map Prod.fst) [] = true
      rw [vUpd_eq, List.append_nil]
      have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
        rw [List.map_reverse, List.map_map, List.map_map]; rfl
      rw [e2]
      apply ih
      · intro y hy
        rw [List.mem_reverse, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        apply vUp1_ok (hL x hx)
        intro r ho hc
        obtain ⟨hN, heq, hd2⟩ := fon r ho
        obtain ⟨y, hy, hyc, hyk⟩ := gc0 r hN heq
        have := (gu r hd2).2.2 x hx y hy hc hyc
        subst this
        exact ⟨hN, hyk⟩
      · intro t ht
        obtain ⟨x, hx, e⟩ := hT t ht
        exact ⟨(vUp1 on x.1, x.2), by rw [List.mem_reverse, List.mem_map]; exact ⟨x, hx, rfl⟩, e⟩
      · exact nA
      · exact nB
      · exact nC
      · exact nE
    · exact ih L A' B' C' E' hL hT nA nB nC nE
def qdOf {ps ns T : List ℕ} (q : Q2Fact (kwPairs ps ns) T.toFinset) : QD (ps.length * ns.length) ns.length T where
  row i := q.word.testBit (ps.getD i 0)
  col j := q.word.testBit (ns.getD j 0)
  kap := q.color
  sp t r := t.testBit (ps.getD (r / ns.length) 0) && !t.testBit (ns.getD (r % ns.length) 0)
  sm t r := !t.testBit (ps.getD (r / ns.length) 0) && t.testBit (ns.getD (r % ns.length) 0)
  h1 := by
    intro r _ h1 h2
    obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h1, h2⟩
    exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
  h2 := by
    intro r _ h1 h2
    obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h2, h1⟩
    exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
  h3 := by
    intro r hr he
    have hd : 0 < ns.length := by
      rcases Nat.eq_zero_or_pos ns.length with h | h
      · rw [h] at hr; simp at hr
      · exact h
    have h1 : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have h2 : r % ns.length < ns.length := Nat.mod_lt _ hd
    have hm : (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∈ kwPairs ps ns := by
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      unfold kwPairs
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, List.mem_map.mpr ⟨_, List.getElem_mem h2, rfl⟩⟩
    rcases q.covers _ _ hm with h | ⟨w, hw, dd, hc, a, b⟩
    · exact (h he).elim
    · refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      cases dd
      · exact Or.inr ⟨hc, by rw [a, b]; rfl⟩
      · exact Or.inl ⟨hc, by rw [a, b]; rfl⟩
  hx := by
    intro t r h1 h2
    cases h : t.testBit (ps.getD (r / ns.length) 0)
    · rw [h] at h1; exact Bool.noConfusion h1
    · rw [h] at h2; exact Bool.noConfusion h2
theorem qProp_sound {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset)
    (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (kwPairs ps ns).length then
      (w.tt.testBit (kwPairs ps ns)[r].1 != w.tt.testBit (kwPairs ps ns)[r].2) else false)
    (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (kwPairs ps ns).length then
      (w.tt.testBit (kwPairs ps ns)[r].1 && !w.tt.testBit (kwPairs ps ns)[r].2) else false) :
    qProp fuel ns.length (Nat.xor (kwFull ps.length ns.length) (kwTop ps.length ns.length)) (kwTop ps.length ns.length)
      (Nat.sub (Nat.pow 2 ns.length) 1) (kwFull ps.length ns.length) (kwRowStarts ns.length ps.length) D ws = true := by
  have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (kwPairs ps ns).length,
      (kwPairs ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
    intro r hr
    have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have b : r % ns.length < ns.length := Nat.mod_lt _ hd
    have e := kwPairs_get a b
    have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
    refine ⟨by rw [kwPairs_length]; exact hr, ?_⟩
    rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
    congr 1; exact er.symm
  have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
    intro w hw r hr
    rw [tb_shr, h0 w hw] at hr
    by_contra hc
    rw [dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
    intro w hw r hr
    rw [tb_shr, tb_xor, h0 w hw, h1 w hw] at hr
    by_contra hc
    rw [dite_eq_right (by rw [kwPairs_length]; exact hc), dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
    intro w hw r hr
    obtain ⟨h, e⟩ := hpair r hr
    rw [tb_shr, h0 w hw, dite_eq_left h, e]; rfl
  have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
    intro w hw r hr
    obtain ⟨h, e⟩ := hpair r hr
    rw [tb_shr, tb_xor, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
    show _ = (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0))
    cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> rfl
  have es : ∀ w ∈ ws, ∀ r, ((qdOf q).sp w.tt r = true ∨ (qdOf q).sm w.tt r = true) → r < ps.length * ns.length → w.s1.testBit (D + r) = true := by
    intro w hw r hr hN
    obtain ⟨h, e⟩ := hpair r hN
    rw [h1 w hw, dite_eq_left h, e]
    rcases hr with hr | hr
    · have hr' : (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
      revert hr'
      cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
    · have hr' : (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
      revert hr'
      cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
  unfold qProp
  rw [stP_eq, vAll_eq, qCovS_eq, List.append_nil]

  have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
      (Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D).testBit r = true →
      (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
        ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
    intro w hw r hN hs hU
    rw [tb_shr, tb_ndf, Bool.and_eq_true] at hU
    have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
      intro t ht hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      by_contra hne
      have := qCover_double hu hw (fun e => hne (by rw [e])) (es u hu r hb hN) hs
      rw [this] at hU; simp at hU
    cases a : (qdOf q).row (r / ns.length) <;> cases b : (qdOf q).col (r % ns.length)
    · obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
      rcases hk with hk | hk
      · have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
      · have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
    · obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h2 r hN a b
      have := un t ht (Or.inr hh); subst this; exact Or.inl hk
    · obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h1 r hN a b
      have := un t ht (Or.inl hh); subst this; exact Or.inl hk
    · obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
      rcases hk with hk | hk
      · have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
      · have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
  generalize Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D = U at *
  have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map]; rfl
  rw [eL]
  apply vRound_sound hd (qdOf q)
  · intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨Or.inl fun r hr => ⟨ep w hw r hr, em w hw r hr⟩, ?_, ?_⟩
    · intro hk r hr hs
      show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
      have hp := (ep w hw r hr).trans hs
      have hm : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 = true := by
        cases h : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
        · obtain ⟨r', hr'⟩ := bne0 h
          rw [tb_land, Bool.and_eq_true] at hr'
          have hN := bm w hw r' hr'.1
          have hsm := (em w hw r' hN).symm.trans hr'.1
          rcases uq w hw r' hN (es w hw r' (Or.inr hsm) hN) hr'.2 with hh | hh | hh
          · rw [hk] at hh; exact absurd hh (by simp)
          · exact ((qdOf q).hx _ _ hh.2 hsm).elim
          · rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
        · rfl
      unfold vCol
      rw [hm]
      cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
      · exact hp
      · show (Nat.lor _ _).testBit r = true
        rw [tb_lor, hp]; rfl
    · intro hk r hr hs
      show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
      have hp := (em w hw r hr).trans hs
      have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
        cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
        · obtain ⟨r', hr'⟩ := bne0 h
          rw [tb_land, Bool.and_eq_true] at hr'
          have hN := bp w hw r' hr'.1
          have hsm := (ep w hw r' hN).symm.trans hr'.1
          rcases uq w hw r' hN (es w hw r' (Or.inl hsm) hN) hr'.2 with hh | hh | hh
          · rw [hk] at hh; exact absurd hh (by simp)
          · rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
          · exact ((qdOf q).hx _ _ hsm hh.2).elim
        · rfl
      unfold vCol
      rw [hm]
      cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
      · exact hp
      · show (Nat.lor _ _).testBit r = true
        rw [tb_lor, hp, Bool.or_true]
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
  all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem kwGuardQ_of {M target k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (hf : ∀ v ∈ ws, WWF M (mkPairs M target (List.range 36)) lanes v)
    (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (mkPairs M target (List.range 36)) (ws.map W.tt).toFinset)) :
    kwGuardQ M target k ws = true := by
  unfold kwGuardQ
  simp only [stT_eq]
  cases hb : Nat.beq k (Nat.succ (lenW ws))
  · rfl
  · obtain ⟨q⟩ := h hb
    have e1 : kwForceR (kwNeg M target (List.range 36)).length
        (Nat.xor (kwFull (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) (kwTop (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length))
        (kwTop (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) (Nat.sub (Nat.pow 2 (kwNeg M target (List.range 36)).length) 1)
        (kwFull (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length)
        (preD (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) ws = true := by
      rw [kwForceR_eq]; exact kwForceM_of (qForce_shift q hf)
    rw [e1]
    cases hd : Nat.ble 1 (kwNeg M target (List.range 36)).length
    · rfl
    replace hd := Nat.ble_eq.mp hd
    show qProp 4 _ _ _ _ _ _ _ ws = true
    have e0 : mkPairs0 M target (List.range 36) = kwPairs (kwPos M target (List.range 36)) (kwNeg M target (List.range 36)) := rfl
    have q' : Q2Fact (kwPairs (kwPos M target (List.range 36)) (kwNeg M target (List.range 36))) (ws.map W.tt).toFinset :=
      ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
    refine qProp_sound (ps := kwPos M target (List.range 36)) (ns := kwNeg M target (List.range 36)) hd 4 q' ?_ ?_
    · intro w hw r
      have := WWF_testBit_s1 (WWF_shift (hf w hw)) r
      rw [Nat.testBit_shiftRight, ← preD_eq] at this
      exact this
    · intro w hw r
      have := WWF_testBit_s0 (WWF_shift (hf w hw)) r
      rw [Nat.testBit_shiftRight, ← preD_eq] at this
      exact this
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 36))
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
        change (kwGuardH (2 ^ pairs.length - 1) M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · have hcard : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          show kwGuardQ M target (k + 3) ws = true
          apply kwGuardQ_of (hpLayout ▸ hwf)
          intro hq
          rw [lenW_eq, Nat.beq_eq] at hq
          obtain ⟨q⟩ := q2_of_trace hp (livePor_to_trace hpor) (by omega)
          exact ⟨hpLayout ▸ q⟩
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
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 12109555877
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
lemma hGOAL_eq : enc (allCells.map (fun p => (12109555877 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
          simp only [pairs, mkPairs, List.mem_append]
          right
          simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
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
def swF (i j w : ℕ) : ℕ :=
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
    (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem swF_eq (i j w : ℕ) : swF i j w = swapGateWord i j w := by
  have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
    intro a
    change 1 &&& (w >>> a) = _
    rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  unfold swF swapGateWord
  rw [key i, key j]
  cases w.testBit i <;> cases w.testBit j <;> rfl
theorem pgF_eq (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = permGateWord xs w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, j⟩ := p
    change swF i j (pgF xs w) = swapGateWord i j (permGateWord xs w)
    rw [swF_eq, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
  !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
  Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
  Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
    A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem transportB (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hc : tbC xs M M' A A' = true) (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  simp only [tbC, Bool.and_eq_true, Nat.beq_eq, pgF_eq, List.all_eq_true] at hc
  obtain ⟨⟨hM, hT⟩, hA⟩ := hc
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  have hT' : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M' := hT
  rw [hM, hT'] at hb'
  refine h (build_subset hb' ?_)
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
  have hw := hA a ha
  have e0 : Nat.beq (Nat.land a M) 0 = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
  have e1 : Nat.beq (Nat.land a M) M = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
  rw [tbW, e0, e1, Bool.false_or, Bool.false_or, pgF_eq] at hw
  simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
  refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
  · intro h'
    have : Nat.beq (permGateWord xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
    rw [p0] at this; exact Bool.noConfusion this
  · intro h'
    have : Nat.beq (permGateWord xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
    rw [p1] at this; exact Bool.noConfusion this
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
lemma tbNat (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
  show (w.testBit i).toNat = (w >>> i) &&& 1
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def loOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) pairs
def hiOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) pairs
theorem loOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : loOfS pairs w = loOf pairs w := by
  unfold loOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : loOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (loOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl
theorem hiOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : hiOfS pairs w = hiOf pairs w := by
  unfold hiOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : hiOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (hiOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl
def mkWS (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOfS pairs w
  let hi := hiOfS pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem mkWS_eq (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS pairs lanes = mkW pairs lanes := by
  funext w; unfold mkWS mkW; simp only [loOfS_eq, hiOfS_eq]
def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWS pairs lanes)
theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA; simp only [mkWS_eq]
theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwF M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeS hchk hL (by rw [← mkInpwF_eq]; exact hRoots)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)
abbrev X (m a k : ℕ) := SubRefuteFrom m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := RootFree m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (m60 : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
  List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
    (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60))
    (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem rq_nil (m60 : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq m60 [] acc X out =
    Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60) := rfl
theorem rq_cons (m60 : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq m60 (w :: rem) acc X out =
    rq m60 rem acc X (rq m60 rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
  have h : rq m60 (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
    (fun Y => rq m60 rem acc X (rq m60 rem (w :: acc) Y out)) := rfl
  rw [h, stT_eq]
theorem rq_out (m60 : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
    l ∈ out → l ∈ rq m60 rem acc X out
  | [], acc, X, out, h => by
    rw [rq_nil]
    cases Nat.beq (Nat.land X m60) m60
    · exact h
    · exact List.mem_cons_of_mem _ h
  | w :: rem, acc, X, out, h => by
    rw [rq_cons]
    exact rq_out m60 l rem _ _ _ (rq_out m60 l rem _ _ _ h)
theorem rq_mem (m60 : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
    (∀ b, m60.testBit b = true → X.testBit b = true ∨ ∃ w ∈ t, (w.s0 ||| w.s1).testBit b = true) →
    t.reverse ++ acc ∈ rq m60 rem acc X out := by
  induction h with
  | slnil =>
    intro acc X out cov
    have e : Nat.land X m60 = m60 := by
      apply Nat.eq_of_testBit_eq; intro b
      have e1 : (Nat.land X m60).testBit b = (X.testBit b && m60.testBit b) := Nat.testBit_land X m60 b
      rw [e1]
      cases hb : m60.testBit b
      · exact Bool.and_false _
      · rcases cov b hb with h | ⟨w, hw, _⟩
        · rw [h]; rfl
        · exact absurd hw List.not_mem_nil
    rw [rq_nil, Nat.beq_eq.mpr e]
    exact List.mem_cons_self
  | cons a _ ih =>
    intro acc X out cov
    rw [rq_cons]
    exact ih acc X _ cov
  | cons_cons a _ ih =>
    intro acc X out cov
    rw [rq_cons, List.reverse_cons, List.append_assoc]
    refine rq_out m60 _ _ _ _ _ (ih (a :: acc) _ out ?_)
    intro b hb
    have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
      Nat.testBit_lor X (a.s0 ||| a.s1) b
    rw [e1]
    rcases cov b hb with h | ⟨w, hw, h⟩
    · left; rw [h]; rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · left; rw [h, Bool.or_true]
      · exact Or.inr ⟨w, hw, h⟩
theorem ncuts_bit (d : Bool) (b : ℕ) : ∀ l : List W, (ncuts d l).testBit b = true →
    ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
  | [], h => by
    have e : ncuts d [] = 0 := rfl
    rw [e, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | w :: l, h => by
    have e : ncuts d (w :: l) = wsep d w ||| ncuts d l := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨w, List.mem_cons_self, ?_⟩
      rw [Nat.testBit_lor]
      cases d
      · have h' : w.s0.testBit b = true := h
        rw [h']; rfl
      · have h' : w.s1.testBit b = true := h
        rw [h', Bool.or_true]
    · obtain ⟨v, hv, h2⟩ := ncuts_bit d b l h
      exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def rootsQ (m60 : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq m60 I.reverse [] 0 []).filter p
theorem rootsQ_all {M m60 guard binit K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
    (h : ((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true) :
    ((I.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true := by
  rw [List.all_eq_true] at h ⊢
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
  refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, hl2⟩, rfl⟩)
  have hsub : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
  have hok : okRoot m60 guard binit K l = true := by
    rw [Bool.and_eq_true] at hl2; exact hl2.2
  have hc : ∃ d, ncuts d l = m60 := by
    unfold okRoot at hok
    simp only [Bool.and_eq_true] at hok
    exact ⟨_, Nat.beq_eq.mp hok.1.2⟩
  obtain ⟨d, hd⟩ := hc
  have := rq_mem m60 hsub [] 0 [] (by
    intro b hb
    rw [← hd] at hb
    obtain ⟨w, hw, h2⟩ := ncuts_bit d b l hb
    exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
  rwa [List.reverse_reverse, List.append_nil] at this
def evalCase (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwF M target lanes A
  checkNodeS M target ngoal m60 guard binit K lanes &&
    (((rootsQ m60 inpw (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))
theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (h : evalCase M K lanes A req = true)
    : RootFree M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeF h.1 hL (rootsQ_all h.2)
theorem enc_app (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
  induction a with
  | nil => simp [enc]
  | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem enc_const (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
  induction l with
  | nil => simp [enc]
  | cons x l ih =>
    simp only [List.map_cons, enc, ih, List.length_cons, pow_succ]
    have := Nat.one_le_two_pow (n := l.length)
    cases b
    · simp
    · simp only [Bool.toNat_true]; omega
def cpr (w : ℕ) (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 ih)) L
theorem cpr_eq (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
    rw [e, ih, ← tbNat]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem loB_eq (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
      Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
    have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
      unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
    rw [e, e2, enc_app, enc_const, ih, ← tbNat, List.length_map]; rfl
theorem hiB_eq (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
    have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
      unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
    rw [e, e2, enc_app, ih, cpr_eq, List.length_map]; rfl
theorem pre_map (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
    (mkPre P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
  unfold mkPre; rw [List.map_map]
  apply List.map_congr_left; intro r hr
  simp only [Function.comp]
  rw [hx, dif_pos (ixH_lt hr), List.getD_eq_getElem _ _ (ixH_lt hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) k
    (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem hdZ_eq (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
  induction Z with
  | nil => intro s; rfl
  | cons q Z ih =>
    intro s
    have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
      (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
    rw [e, stT_eq, ih, List.map_cons, List.cons_append, hdL]
    cases hdP (p, q) <;> rfl
theorem hdG_eq (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
  induction P with
  | nil => funext s; rfl
  | cons p P ih =>
    have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
    funext s; rw [e, ih, hdZ_eq]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (mkPre P ++ P) w =
    cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
  rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r)]
  have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.1).length := by
    rw [pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r), List.length_map]
  rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
  rw [List.map_append, enc_app]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (mkPre P ++ P) w =
    cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
  rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r)]
  have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.2).length := by
    rw [pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r), List.length_map]
  rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
  rw [List.map_append, enc_app]
def szK (M t : ℕ) (cells : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
    (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
      (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) cells k
theorem szK_eq (M t : ℕ) (cells : List ℕ) : ∀ k, szK M t cells k =
    k (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := by
  induction cells with
  | nil => intro k; rfl
  | cons c cells ih =>
    intro k
    have e : szK M t (c :: cells) k = szK M t cells fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
      (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c) := rfl
    rw [e, ih, List.filter_cons, List.filter_cons]
    cases M.testBit c <;> cases t.testBit c <;> rfl
def lK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih fun L => st x fun x => k (x :: L)) l k
theorem lK_eq (l : List ℕ) : ∀ k, lK l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih =>
    intro k
    have e : lK (x :: l) k = lK l fun L => st x fun x => k (x :: L) := rfl
    rw [e, ih, st_eq]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
  st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
  st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
  st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (packFlatA x lanes) fun a => st (packFlatB x lanes) fun b =>
  st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem pr0_eq (M t : ℕ) (cells : List ℕ) : mkPairs0 M t cells =
    pr0 (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem pr0_len (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
  unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
    wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
      k (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes x) := by
  unfold wK mkW
  simp only [st_eq, loB_eq, hiB_eq]
  rw [loPre, hiPre, pr0_len]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem wsK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
    wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
      k (xs.map (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes)) := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
      wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
        fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
          fun w => k (w :: L) := rfl
    rw [e, ih, wK_eq]; rfl
def evalCaseG (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  st (Nat.land TARGET_FULL M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
  lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
  st (2 ^ (IX.length + n) - 1) fun m60 => st (packedGuard lanes.length) fun guard => st (packedBInit K lanes) fun binit =>
  st (Nat.xor M t) fun ng =>
  lK (dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
  wsK P Z IX B F E lanes xs fun I =>
  (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
    lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
      !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
      Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
    (((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M t ng m60 guard K s.ls s.pz s.ws))
theorem pairs_len (M t : ℕ) : (ixH (mkPairs0 M t (List.range NM)).length (hdL (mkPairs0 M t (List.range NM)) 0)).length + (mkPairs0 M t (List.range NM)).length =
    (mkPairs M t (List.range NM)).length := by
  have h := congrArg List.length (pre_map (mkPairs0 M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (mkPairs0 M t (List.range NM)) 0)
    (fun r => testBit_loOf _ 0 r))
  rw [List.length_map, List.length_map] at h
  unfold mkPairs; rw [List.length_append, h]
theorem evalG {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : evalCaseG M K lanes A req = true) :
    evalCase M K lanes A req = true := by
  unfold evalCaseG at h
  simp only [st_eq, szK_eq, lK_eq, hdG_eq, wsK_eq] at h
  rw [← pr0_len, ← pr0_eq, pairs_len] at h
  have e : mkPre (mkPairs0 M (Nat.land TARGET_FULL M) (List.range NM)) ++ mkPairs0 M (Nat.land TARGET_FULL M) (List.range NM) =
    mkPairs M (Nat.land TARGET_FULL M) (List.range NM) := rfl
  rw [e, ← mkWS_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
  unfold evalCase checkNodeS
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := ball_nil
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
    D a ((m,k+1)::ls) := cc (subRefuteFrom_mono hx h) t
theorem xx {m a k ls} (h : D a ls) (v : evalCaseG m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
  subRefuteFrom_of_rootFree (solveCase h (evalG v))
theorem zz {m a k q ls} (h : D a ls) (v : evalCaseG m k ls (inpA a) q = true := by decide +kernel) : E m a k q := solveCase h (evalG v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
    (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
  rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := subRefuteFrom_of_rootFree h
def uT (n : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : SubRefuteFrom M' A' k)
    (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : SubRefuteFrom M A k := transportB (uT n) hc h
def nxl (M : ℕ) (S : List ℕ) : List ℕ := S.flatMap fun a => Nat.xor M (Nat.land a M) ::
  S.flatMap fun b => [Nat.land (Nat.land a M) (Nat.land b M), Nat.lor (Nat.land a M) (Nat.land b M)]
theorem mem_nxl {M z : ℕ} {S : List ℕ} : z ∈ nxl M S ↔ ∃ a ∈ S, z = M ^^^ (a &&& M) ∨
    ∃ b ∈ S, z = (a &&& M) &&& (b &&& M) ∨ z = (a &&& M) ||| (b &&& M) := by
  simp only [nxl, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]; rfl
theorem mem_avMA {M x : ℕ} {S : List ℕ} : x ∈ avMA M S ↔ (∃ a ∈ S, a &&& M = x) ∧ x ≠ 0 ∧ x ≠ M := by
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map]
theorem inAv {M p a : ℕ} {S : List ℕ} (hp : p &&& M = p) (ha : a ∈ S) : inAvailM p (avMA p S) ((a &&& M) &&& p) := by
  have e : (a &&& M) &&& p = a &&& p := by rw [Nat.and_assoc, Nat.and_comm M p, hp]
  rw [e]; unfold inAvailM
  by_cases h0 : a &&& p = 0
  · exact Or.inl h0
  · by_cases h1 : a &&& p = p
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (mem_avMA.mpr ⟨⟨a, ha, rfl⟩, h0, h1⟩))
theorem avMA_sub {p r : ℕ} {S : List ℕ} (h : inAvailM p (avMA p S) (r &&& p)) : avMA p (r :: S) ⊆ avMA p S := by
  intro x hx
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := mem_avMA.mp hx
  rcases List.mem_cons.mp ha with rfl | ha
  · rcases h with h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact h
  · exact mem_avMA.mpr ⟨⟨a, ha, rfl⟩, h0, h1⟩
theorem avMA_ins {p r : ℕ} {S : List ℕ} : avMA p (r :: S) ⊆ insert (r &&& p) (avMA p S) := by
  intro x hx
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := mem_avMA.mp hx
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_avMA.mpr ⟨⟨a, ha, rfl⟩, h0, h1⟩)
def isN (M : ℕ) (S : List ℕ) (r : ℕ) : Bool := !Nat.beq r 0 && !Nat.beq r M && (nxl M S).any (Nat.beq r)
theorem isN_iff {M r : ℕ} {S : List ℕ} (h : isN M S r = true) : r ≠ 0 ∧ r ≠ M ∧ r ∈ nxl M S := by
  unfold isN at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h0, h1⟩, x, hx, e⟩ := h
  have nb : ∀ a b : ℕ, Nat.beq a b = false → a ≠ b := fun a b h e => by
    rw [Nat.beq_eq.mpr e] at h; exact Bool.noConfusion h
  exact ⟨nb _ _ h0, nb _ _ h1, e ▸ hx⟩
theorem add1 {M r p m : ℕ} {S : List ℕ} (hr : isN M S r = true) (hp : p &&& M = p)
    (h : SubRefuteFrom p S (m + 1)) : SubRefuteFrom p (r :: S) m := by
  obtain ⟨h0, h1, hm⟩ := isN_iff hr
  intro hb
  apply h
  obtain ⟨a, ha, e | ⟨b, hb', e⟩⟩ := mem_nxl.mp hm
  · have hz : r ∈ uopM M (a &&& M) := Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr e, h0, h1⟩
    rcases restrict_step_uop hp (avMA p S) (inAv hp ha) hz with h | ⟨a', ha', hz'⟩
    · exact Or.inl (build_subset hb (avMA_sub h))
    · exact Or.inr (Or.inr ⟨a', ha', _, hz', build_subset hb avMA_ins⟩)
  · have hz : r ∈ bopM M (a &&& M) (b &&& M) := Finset.mem_filter.mpr
      ⟨by rcases e with e | e <;> simp [e], h0, h1⟩
    rcases restrict_step_bop (avMA p S) (inAv hp ha) (inAv hp hb') hz with h | ⟨a', ha', b', hb2, hab, hz'⟩
    · exact Or.inl (build_subset hb (avMA_sub h))
    · exact Or.inr (Or.inl ⟨a', ha', b', hb2, hab, _, hz', build_subset hb avMA_ins⟩)
theorem insAv {M z : ℕ} {S : List ℕ} (hz : z &&& M = z) (h0 : z ≠ 0) (h1 : z ≠ M) :
    insert z (avMA M S) ⊆ avMA M (z :: S) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact mem_avMA.mpr ⟨⟨x, List.mem_cons_self, hz⟩, h0, h1⟩
  · obtain ⟨⟨a, ha, e⟩, h2, h3⟩ := mem_avMA.mp hx
    exact mem_avMA.mpr ⟨⟨a, List.mem_cons_of_mem _ ha, e⟩, h2, h3⟩
theorem split1 {M m : ℕ} {S : List ℕ} (h0 : SubRefuteFrom M S m)
    (h : ∀ z ∈ nxl M S, z ≠ 0 → z ≠ M → SubRefuteFrom M (z :: S) m) : SubRefuteFrom M S (m + 1) := by
  rintro (hb | ⟨a, ha, b, hb, -, z, hz, t⟩ | ⟨a, ha, z, hz, t⟩)
  · exact h0 hb
  · obtain ⟨⟨a, ia, rfl⟩, -, -⟩ := mem_avMA.mp ha
    obtain ⟨⟨b, ib, rfl⟩, -, -⟩ := mem_avMA.mp hb
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    refine h z (mem_nxl.mpr ⟨a, ia, Or.inr ⟨b, ib, hz.1⟩⟩) hz.2.1 hz.2.2 (build_subset t (insAv ?_ hz.2.1 hz.2.2))
    apply Nat.eq_of_testBit_eq; intro r
    rcases hz.1 with rfl | rfl <;> simp only [Nat.testBit_land, Nat.testBit_lor] <;>
      cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
  · obtain ⟨⟨a, ia, rfl⟩, -, -⟩ := mem_avMA.mp ha
    simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
    refine h z (mem_nxl.mpr ⟨a, ia, Or.inl hz.1⟩) hz.2.1 hz.2.2 (build_subset t (insAv ?_ hz.2.1 hz.2.2))
    rw [hz.1]; apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor]; cases a.testBit r <;> cases M.testBit r <;> rfl
theorem indQ {M K : ℕ} {S : List ℕ} (h0 : SubRefuteFrom M S 0)
    (h : ∀ m, m + 1 ≤ K → SubRefuteFrom M S m → SubRefuteFrom M S (m + 1)) : SubRefuteFrom M S K := by
  have H : ∀ n, n ≤ K → SubRefuteFrom M S n := by
    intro n; induction n with
    | zero => exact fun _ => h0
    | succ n ih => exact fun hn => h n hn (ih (by omega))
  exact H K le_rfl
def cvC (au : List ℕ) (M : ℕ) (S : List ℕ) (cs : List (List ℕ × List (ℕ × ℕ))) : Bool :=
  (nxl M S).all fun z => Nat.beq z 0 || Nat.beq z M || S.any (fun a => Nat.beq (Nat.land a M) (Nat.land z M)) ||
    cs.any fun c => c.2.any fun q => Nat.beq q.1 z && tbC (uT (au.getD q.2 0)) M M (z :: S) c.1
theorem cv {au : List ℕ} {M m : ℕ} {S : List ℕ} {cs : List (List ℕ × List (ℕ × ℕ))} (h0 : SubRefuteFrom M S m)
    (hT : ∀ c ∈ cs, SubRefuteFrom M c.1 m) (hc : cvC au M S cs = true) : SubRefuteFrom M S (m + 1) := by
  refine split1 h0 fun z hz z0 z1 => ?_
  have h := List.all_eq_true.mp hc z hz
  simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ((h | h) | ⟨a, ha, e⟩) | ⟨c, hcs, q, hq, rfl, ht⟩
  · exact absurd h z0
  · exact absurd h z1
  · refine fun hb => h0 (build_subset hb ?_)
    intro x hx
    obtain ⟨⟨b, hb, rfl⟩, h2, h3⟩ := mem_avMA.mp hx
    rcases List.mem_cons.mp hb with rfl | hb
    · exact mem_avMA.mpr ⟨⟨a, ha, e⟩, h2, h3⟩
    · exact mem_avMA.mpr ⟨⟨b, hb, rfl⟩, h2, h3⟩
  · exact transportB _ ht (hT c hcs)
theorem rfm {M A K m q} (h : RootFree M A K q) (hm : m ≤ K) : RootFree M A m q := fun zs S hz => h zs S (hz.trans hm)
theorem om (w : ℕ) {M m : ℕ} {A A' q : List ℕ} (h1 : SubRefuteFrom M A' m) (h2 : RootFree M A m (w :: q))
    (hA : A.all (fun x => x == w || A'.contains x) = true := by decide +kernel) : RootFree M A m q :=
  rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem sdn {M m K : ℕ} {S : List ℕ} (h : SubRefuteFrom M S K) (hm : m ≤ K) : SubRefuteFrom M S m :=
  fun hb => h (build_mono hb hm)
def lw (M : ℕ) (S : List ℕ) (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.land r p.1) 0 || Nat.beq (Nat.land r p.1) p.1 || S.any fun a => Nat.beq (Nat.land a p.1) (Nat.land r p.1)) p (p.1, p.2 - 1)
def lnC (M : ℕ) (S : List ℕ) (r : ℕ) (ls : List (ℕ × ℕ)) : Bool :=
  isN M S r && ls.all (fun p => Nat.beq (Nat.land p.1 M) p.1 && Nat.ble 2 p.2)
theorem ln (r : ℕ) {M : ℕ} {S : List ℕ} {ls : List (ℕ × ℕ)} (h : ∀ p ∈ ls, SubRefuteFrom p.1 S (p.2 - 1))
    (hc : lnC M S r ls = true) : ∀ p ∈ ls.map (lw M S r), SubRefuteFrom p.1 (r :: S) (p.2 - 1) := by
  unfold lnC at hc
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨hr, hl⟩ := hc
  intro p hp
  obtain ⟨p, ip, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hM, h2⟩ := hl p ip
  have H := h p ip
  unfold lw
  cases hb : (Nat.beq (Nat.land r p.1) 0 || Nat.beq (Nat.land r p.1) p.1 || S.any fun a => Nat.beq (Nat.land a p.1) (Nat.land r p.1))
  · refine add1 hr hM ?_
    have e : p.2 - 1 - 1 + 1 = p.2 - 1 := by omega
    show SubRefuteFrom p.1 S (p.2 - 1 - 1 + 1)
    rw [e]; exact H
  · simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at hb
    refine fun hb' => H (build_subset hb' (avMA_sub ?_))
    rcases hb with (h | h) | ⟨a, ha, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h0 : r &&& p.1 = 0
      · exact Or.inl h0
      · by_cases h1 : r &&& p.1 = p.1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (mem_avMA.mpr ⟨⟨a, ha, e⟩, h0, h1⟩))
def lwD (M : ℕ) (S : List ℕ) (ls : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ)
  | [] => ls
  | r :: D => (lwD M S ls D).map (lw M (D ++ S) r)
def lnD (M : ℕ) (S : List ℕ) (ls : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | r :: D => lnC M (D ++ S) r (lwD M S ls D) && lnD M S ls D
theorem lnA {M : ℕ} {S : List ℕ} {ls : List (ℕ × ℕ)} (h : ∀ p ∈ ls, SubRefuteFrom p.1 S (p.2 - 1)) :
    ∀ D : List ℕ, lnD M S ls D = true → ∀ p ∈ lwD M S ls D, SubRefuteFrom p.1 (D ++ S) (p.2 - 1)
  | [], _ => h
  | r :: D, hc => by
    unfold lnD at hc
    simp only [Bool.and_eq_true] at hc
    exact ln r (lnA h D hc.2) hc.1
theorem gs {M K : ℕ} {S D q : List ℕ} {ls : List (ℕ × ℕ)} (h : ∀ p ∈ ls, SubRefuteFrom p.1 S (p.2 - 1)) (ls' : List (ℕ × ℕ))
    (v : evalCaseG M K ls' (D ++ S) q = true := by decide +kernel)
    (hc : (lnD M S ls D && decide (lwD M S ls D = ls')) = true := by decide +kernel) : RootFree M (D ++ S) K q := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hc, rfl⟩ := hc
  exact solveCase (lnA h D hc) (evalG v)
theorem g0 {M : ℕ} {S : List ℕ} (v : evalCaseG M 0 [] S [] = true := by decide +kernel) : SubRefuteFrom M S 0 :=
  subRefuteFrom_of_rootFree (solveCase ball_nil (evalG v))
theorem ad (r : ℕ) {M m : ℕ} {S : List ℕ} (h : SubRefuteFrom M S (m + 1)) (hr : isN M S r = true := by decide +kernel) :
    SubRefuteFrom M (r :: S) m := add1 hr (Nat.and_self M) h
theorem c2 {M m : ℕ} {T : List ℕ} {q : List (ℕ × ℕ)} {cs : List (List ℕ × List (ℕ × ℕ))} (h : SubRefuteFrom M T m)
    (t : ∀ c ∈ cs, SubRefuteFrom M c.1 m) : ∀ c ∈ (T, q) :: cs, SubRefuteFrom M c.1 m := ball_cons h t
theorem c0 {M m : ℕ} : ∀ c ∈ ([] : List (List ℕ × List (ℕ × ℕ))), SubRefuteFrom M c.1 m := ball_nil
theorem mo {m a a' k : ℕ} (h : X m a' k) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
    X m a k := subRefuteFrom_mono hx h
def f0 : X 374865942 4095 5 := xx ee
def f1 : X 323749056 4095 5 := xx ee
def t0 : X 119275527 4095 5 := tP 0x405409311249661c65a f0
def t1 : X 323747859 4095 5 := tP 0x604710a1874994d859c f1
def t2 : X 357826581 4095 5 := tP 0x608710a1941d629249a4dc51c59865a f1
def f2 : X 391905303 4095 7 := xx (sm t0 (sm t1 (sm t2 (sm f0 ee))))
def f3 : X 596520995 2047 7 := xx ee
def f4 : X 834931776 2047 6 := xx ee
def f5 : X 822287424 2047 6 := xx ee
def f6 : X 805309440 2047 3 := xx ee
def f7 : X 3222011907 3999 4 := xx ee
def f8 : X 18258067456 3999 3 := xx ee
def t3 : X 7516192775 3999 4 := tP 0x1f0924a04e0 f7
def f9 : X 24702091287 3999 8 := xx (sm f8 (sm t3 ee))
def f10 : X 822287424 2045 7 := xx ee
def f11 : X 855850176 1917 8 := xx ee
def f12 : X 855850176 2045 8 := fin (sp 2181570690 f11 (zz (sm f10 ee)))
def f13 : X 28360310784 3551 6 := xx ee
def t4 : X 196656 2046 3 := tP 0x11215641e4624a259e f8
def t5 : X 208050 2046 6 := tP 0x531151561d929b2dc35f4214624d955959f65b7217e1 f13
def t6 : X 822284337 2046 6 := tP 0x1311515631941b45f4d855d59c6216df71f7627e1 f13
def t7 : X 587348195 2046 8 := tP 0x4609810c15818c1d22d331435645e4944d451961f66076279f7e0822 f9
def t8 : X 839068850 2046 8 := tP 0x4610c15819d1cb2912d831935841845d61c65d f12
def t9 : X 855641331 2046 8 := tP 0xb04608710a1471921d32942d649d4d851959c61e65f7207627e0822 f9
def t10 : X 855846963 2046 8 := tP 0x604710a14b18731935841c45d f12
def f14 : X 855850227 2046 10 := xx (sm t4 (sm t5 (sm t6 (sm t7 (sm t8 (sm t9 (sm t10 ee)))))))
def f15 : X 45108166698 2015 7 := xx ee
def f16 : X 61218226233 991 8 := xx ee
def t11 : X 44034162729 2015 7 := tP 0x10520d515749379f f15
def f17 : X 61218226233 2015 8 := fin (sp 17452565520 f16 (zz (sm t11 ee)))
def f18 : X 61083746304 2015 6 := xx ee
def f19 : X 42960158720 2015 3 := xx ee
def t12 : X 35433482304 2015 3 := tP 0x1952d77a1 f19
def t13 : X 53435436096 2015 6 := tP 0x1952962d75985de61b7627a1 f18
def f20 : X 55616474304 2015 8 := xx (sm t12 (sm t13 ee))
def f21 : X 60144225792 2015 6 := xx ee
def t14 : X 196656 2043 3 := tP 0x115157421463 f19
def t15 : X 822287424 2043 6 := tP 0x1952962d731b42146255659c5e16236dc7237638a3 f18
def t16 : X 839065650 2043 6 := tP 0x4910a14b2992cd35541645755959c5dc6617227638a3 f21
def t17 : X 212211 2043 8 := tP 0x70430ca10614b1921d52962d731e3614224634965567a1862 f17
def t18 : X 587348195 2043 8 := tP 0xa05c15e19c2992cd31f36246361965c75f7e2 f20
def t19 : X 839068850 2043 8 := tP 0x70470c711914d2922d535641745e55959c6617227637a18628a3 f17
def t20 : X 855850176 2043 8 := tP 0x18a31e35f42246361c7a2 f20
def f22 : X 855850227 2043 10 := xx (sm t14 (sm t15 (sm t16 (sm t17 (sm t18 (sm t19 (sm t20 ee)))))))
def t21 : X 139298 2047 3 := tP 0x4a14b35c45d f6
def t22 : X 196656 2047 3 := tP 0x10a14b41c45d f6
def t23 : X 199680 2047 3 := tP 0x41c45d f6
def t24 : X 553650240 2047 3 := tP 0x18a61c f6
def t25 : X 805306416 2047 3 := tP 0x10a14b f6
def t26 : X 208050 2047 6 := tP 0x461121561921d72922d635841c45d59761c f4
def t27 : X 822086769 2047 6 := tP 0x1211615718a49661c f4
def t28 : X 839065650 2047 6 := tP 0x4610a14b31935941c45d619 f5
def t29 : X 587348195 2047 7 := tP 0x1921d32d7 f3
def t30 : X 855850227 2045 10 := tP 0x704610a14b31935841c45d f14
def t31 : X 855850227 2031 10 := tP 0x704610a14b31935841c45d f22
abbrev n23_f (k : ℕ) (s : St) : Bool := !noptF 855850227 285288609 570561618 0xffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n23_L : List St := ((rootsQ 0xffffffffffffffff (mkInpwF 855850227 285288609 [(139298,4),(196656,4),(199680,4),(553650240,4),(805306416,4),(208050,7),(822086769,7),(822287424,7),(839065650,7),(587348195,8)] (inpA 2047)) (fun l => reqIn 855850227 [63,4032,258048,1056964608] l && okRoot 0xffffffffffffffff 585610922974906400 622497548545452454 10 l)).map (fun l => (⟨0, Nat.sub 622497548545452454 (sumC l), l⟩ : St)))
abbrev n23_I : List W := mkInpwF 855850227 285288609 [(139298,4),(196656,4),(199680,4),(553650240,4),(805306416,4),(208050,7),(822086769,7),(822287424,7),(839065650,7),(587348195,8)] (inpA 2047)
abbrev n23_R : List St := [127].map (rootM 622497548545452454 n23_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n23_e : n23_L = n23_R := by decide +kernel
abbrev n23_Y1 : List St := (n23_R).flatMap (kidsL 855850227 0xffffffffffffffff 585610922974906400 9)
def n23_h2 : (n23_Y1.take 15).all (n23_f 9) = true := by decide +kernel
def n23_h3 : ((n23_Y1.drop 15).take 17).all (n23_f 9) = true := by decide +kernel
def n23_h4 : ((n23_Y1.drop 32).take 16).all (n23_f 9) = true := by decide +kernel
def n23_h5 : (n23_Y1.drop 48).all (n23_f 9) = true := by decide +kernel
def n23_h1 : (n23_R).all (n23_f 10) = true := expand_refute 855850227 285288609 570561618 0xffffffffffffffff 585610922974906400 7 (n23_R) (by decide +kernel) (all_first n23_Y1 (n23_f 9) 15 n23_h2 (all_next n23_Y1 (n23_f 9) 15 17 n23_h3 (all_next n23_Y1 (n23_f 9) 32 16 n23_h4 n23_h5)))
def n23_h0 : (n23_L).all (n23_f 10) = true := all_of_eq n23_e n23_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n23_c : checkNodeS 855850227 285288609 570561618 0xffffffffffffffff 585610922974906400 622497548545452454 10 [(139298,4),(196656,4),(199680,4),(553650240,4),(805306416,4),(208050,7),(822086769,7),(822287424,7),(839065650,7),(587348195,8)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n23_u : E 855850227 2047 10 [63,4032,258048,1056964608] := prove_rootFreeF n23_c (sm t21 (sm t22 (sm t23 (sm t24 (sm t25 (sm t26 (sm t27 (sm f5 (sm t28 (sm t29 ee)))))))))) (rootsQ_all n23_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f23 : X 855850227 2047 10 := fin (sp 1056964608 t31 (sp 258048 f22 (sp 4032 t30 (sp 63 f14 n23_u))))
def t32 : X 79059 4095 5 := tP 0x20441931d429631935a41c4dc51959a65a69c f0
def t33 : X 203889 4095 5 := tP 0x104c0901111501932942d631941a45c4d951c59a69c f0
def t34 : X 212211 4095 7 := tP 0x50440851921d32942d631835941a45c49c4da51859961969c f2
def t35 : X 318846163 4095 7 := tP 0xd0871191871d229331435641a4944d659861a f2
def t36 : X 587348195 4095 7 := tP 0x4c0981061581d22d331435645a4944d651959965a69d71d f2
def t37 : X 822287473 4095 7 := tP 0x505108b11d15118b2922d331441645949d4d651d59c61965d69c71d f2
def t38 : X 839068850 4095 7 := tP 0x1004409c10a1501dc2922d33544164584984d651d61d65d69d f2
def t39 : X 855641331 4095 7 := tP 0xb04a0871061471921d32942d649d4dc51959861c65d69d f2
def t40 : X 855846963 4095 7 := tP 0x8531235341445651669d f2
def t41 : X 855850176 4095 7 := tP 0x704608b10a18728b3123534144564994d851d59c69c71d f2
def t42 : X 855850227 4094 10 := tP 0xb05d1111d828c35c f23
def t43 : X 855850227 4093 10 := tP 0x505111d14b1911cd2992cd31d35041c45961c65d f23
def t44 : X 855850227 4091 10 := tP 0x705911914d18a1dc2992d031935841c45961c65d f23
def t45 : X 855850227 4079 10 := tP 0x4c1061581d02dc459 f23
def t46 : X 855850227 4031 10 := tP 0x504419d1dc2992d8311350 f23
def t47 : X 855850227 3967 10 := tP 0x1005110c14d18a1cb61c65d f23
def t48 : X 855850227 3071 10 := tP 0xd04c1111501991d829d2dc f23
def yA : List ℕ := [0x0,0x504419d1dc2992d8311350,0x704610a14b31935841c45d,0x1c05d1191581991d829d2dc31d35c418459,0x1005110c14d18a1cb61c65d,0xd04c1111501991d829d2dc,0xb04a1061471911d028c2cd31d35c418459,0x1805911d15c18c1cd2912d0,0x4c1061581d02dc459,0x505111d14b1911cd2992cd31d35041c45961c65d,0x1004410a15c18c1d028c2d831135c41845d61c65d,0xd11914719129d418,0x705911914d18a1dc2992d031935841c45961c65d,0x1c04a1501992cd31d,0xb05d1111d828c35c,0x1804610c15819d1cb2912d831935841845d61c65d]
abbrev yS : List ℕ := inpA 3287
abbrev yR (D : List ℕ) (k : ℕ) (q : List ℕ) := RootFree 855850227 (D ++ yS) k q
abbrev yQ (m : ℕ) := SubRefuteFrom 855850227 yS m
theorem yB : SubRefuteFrom 855850227 (yS) 0 := g0
theorem yx0 : X 855850227 3286 10 := mo t42
theorem yx7 : X 855850227 3159 10 := mo t47
theorem yx4 : X 855850227 3271 10 := mo t45
theorem yx11 : X 855850227 1239 10 := mo f23
theorem yx10 : X 855850227 2263 10 := mo t48
theorem yx6 : X 855850227 3223 10 := mo t46
theorem yx2 : X 855850227 3283 10 := mo t44
theorem yx1 : X 855850227 3285 10 := mo t43
theorem yL : D 3287 [(79059,6),(203889,6),(212211,8),(318846163,8),(587348195,8),(822287473,8),(839068850,8),(855641331,8),(855846963,8),(855850176,8)] := (sm t32 (sm t33 (sm t34 (sm t35 (sm t36 (sm t37 (sm t38 (sm t39 (sm t40 (sm t41 ee))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y0_s : yR [2] 9 [2,4032,258048,1090785345,17452565520,34905131040,1056964608] := gs (yL) [(79059,5),(203889,6),(212211,7),(318846163,7),(587348195,7),(822287473,8),(839068850,7),(855641331,7),(855846963,7),(855850176,8)]
theorem y0 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (2 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 2 (sdn yx4 hm)) (om 34905131040 (ad 2 (sdn yx11 hm)) (om 17452565520 (ad 2 (sdn yx10 hm)) (om 1090785345 (ad 2 (sdn yx6 hm)) (om 258048 (ad 2 (sdn yx2 hm)) (om 4032 (ad 2 (sdn yx1 hm)) (om 2 hQ (rfm y0_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y1_s : yR [1] 9 [1,4032,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,5),(203889,5),(212211,7),(318846163,7),(587348195,7),(822287473,7),(839068850,8),(855641331,7),(855846963,7),(855850176,8)]
theorem y1 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (1 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 1 (sdn yx4 hm)) (om 34905131040 (ad 1 (sdn yx11 hm)) (om 17452565520 (ad 1 (sdn yx10 hm)) (om 2181570690 (ad 1 (sdn yx7 hm)) (om 258048 (ad 1 (sdn yx2 hm)) (om 4032 (ad 1 (sdn yx1 hm)) (om 1 hQ (rfm y1_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y2_s : yR [212211] 9 [212211,63,4032,258048,1090785345,2181570690,17452565520,34905131040] := gs (yL) [(79059,6),(203889,6),(212211,8),(318846163,7),(587348195,7),(822287473,7),(839068850,7),(855641331,7),(855846963,7),(855850176,7)]
theorem y2 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (212211 :: yS) m := subRefuteFrom_of_rootFree (om 34905131040 (ad 212211 (sdn yx11 hm)) (om 17452565520 (ad 212211 (sdn yx10 hm)) (om 2181570690 (ad 212211 (sdn yx7 hm)) (om 1090785345 (ad 212211 (sdn yx6 hm)) (om 258048 (ad 212211 (sdn yx2 hm)) (om 4032 (ad 212211 (sdn yx1 hm)) (om 63 (ad 212211 (sdn yx0 hm)) (om 212211 hQ (rfm y2_s (by omega))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_s : yR [50344131,208947] 8 [208947,50344131,4032,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,6),(587348195,6),(822287473,7),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y4 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (50344131 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 50344131 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 50344131 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 50344131 (ad 208947 (sdn yx10 hm))) (om 4032 (ad 50344131 (ad 208947 (sdn yx1 hm))) (om 50344131 (ad 208947 hQ) (om 208947 (ad 50344131 hQ) (rfm y4_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y5_s : yR [285283409,208947] 8 [208947,285283409,4032,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y5 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (285283409 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 285283409 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 285283409 (ad 208947 (sdn yx11 hm))) (om 2181570690 (ad 285283409 (ad 208947 (sdn yx7 hm))) (om 4032 (ad 285283409 (ad 208947 (sdn yx1 hm))) (om 285283409 (ad 208947 hQ) (om 208947 (ad 285283409 hQ) (rfm y5_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y6_s : yR [302064786,208947] 8 [208947,302064786,4032,1090785345,34905131040,1056964608] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,6),(587348195,7),(822287473,7),(839068850,6),(855641331,7),(855846963,6),(855850176,7)]
theorem y6 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (302064786 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 302064786 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 302064786 (ad 208947 (sdn yx11 hm))) (om 1090785345 (ad 302064786 (ad 208947 (sdn yx6 hm))) (om 4032 (ad 302064786 (ad 208947 (sdn yx1 hm))) (om 302064786 (ad 208947 hQ) (om 208947 (ad 302064786 hQ) (rfm y6_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y7_s : yR [855641280,208947] 8 [208947,855641280,63,4032,258048,1090785345,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,5),(203889,5),(212211,7),(318846163,6),(587348195,6),(822287473,6),(839068850,6),(855641331,7),(855846963,7),(855850176,7)]
theorem y7 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (855641280 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 855641280 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 855641280 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 855641280 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 855641280 (ad 208947 (sdn yx7 hm))) (om 1090785345 (ad 855641280 (ad 208947 (sdn yx6 hm))) (om 258048 (ad 208947 (ad 855641280 (sdn yx2 hm))) (om 4032 (ad 855641280 (ad 208947 (sdn yx1 hm))) (om 63 (ad 208947 (ad 855641280 (sdn yx0 hm))) (om 855641280 (ad 208947 hQ) (om 208947 (ad 855641280 hQ) (rfm y7_s (by omega))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y8_s : yR [4097,208947] 8 [4097,4032,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y8 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (4097 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 4097 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 4097 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 4097 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 4097 (ad 208947 (sdn yx7 hm))) (om 4032 (ad 4097 (ad 208947 (sdn yx1 hm))) (om 4097 (ad 208947 hQ) (rfm y8_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y9_s : yR [16781427,208947] 8 [208947,16781427,4032,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,6),(855850176,8)]
theorem y9 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16781427 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16781427 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 16781427 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 16781427 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 16781427 (ad 208947 (sdn yx7 hm))) (om 4032 (ad 16781427 (ad 208947 (sdn yx1 hm))) (om 16781427 (ad 208947 hQ) (om 208947 (ad 16781427 hQ) (rfm y9_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y10_s : yR [16986227,208947] 8 [16986227,4032,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y10 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16986227 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16986227 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 16986227 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 16986227 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 16986227 (ad 208947 (sdn yx7 hm))) (om 4032 (ad 16986227 (ad 208947 (sdn yx1 hm))) (om 16986227 (ad 208947 hQ) (rfm y10_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y11_s : yR [33565890,208947] 8 [208947,33565890,1090785345,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,6),(587348195,6),(822287473,7),(839068850,6),(855641331,7),(855846963,7),(855850176,7)]
theorem y11 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (33565890 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 33565890 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 33565890 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 33565890 (ad 208947 (sdn yx10 hm))) (om 1090785345 (ad 33565890 (ad 208947 (sdn yx6 hm))) (om 33565890 (ad 208947 hQ) (om 208947 (ad 33565890 hQ) (rfm y11_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y12_s : yR [3315,208947] 8 [208947,3315,1090785345,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,6),(855641331,7),(855846963,7),(855850176,8)]
theorem y12 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (3315 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 3315 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 3315 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 3315 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 3315 (ad 208947 (sdn yx7 hm))) (om 1090785345 (ad 3315 (ad 208947 (sdn yx6 hm))) (om 3315 (ad 208947 hQ) (om 208947 (ad 3315 hQ) (rfm y12_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y13_s : yR [16986177,208947] 8 [208947,16986177,4032,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,8),(855846963,6),(855850176,7)]
theorem y13 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16986177 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16986177 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 16986177 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 16986177 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 16986177 (ad 208947 (sdn yx7 hm))) (om 4032 (ad 16986177 (ad 208947 (sdn yx1 hm))) (om 16986177 (ad 208947 hQ) (om 208947 (ad 16986177 hQ) (rfm y13_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y14_s : yR [16784577,208947] 8 [208947,16784577,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,7),(855850176,7)]
theorem y14 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16784577 :: 208947 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16784577 (ad 208947 (sdn yx4 hm))) (om 34905131040 (ad 16784577 (ad 208947 (sdn yx11 hm))) (om 17452565520 (ad 16784577 (ad 208947 (sdn yx10 hm))) (om 2181570690 (ad 16784577 (ad 208947 (sdn yx7 hm))) (om 16784577 (ad 208947 hQ) (om 208947 (ad 16784577 hQ) (rfm y14_s (by omega))))))))
theorem y3_b : SubRefuteFrom 855850227 (208947 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y3_c : cvC yA 855850227 (208947 :: yS) [(50344131 :: 208947 :: yS, [(50344131,0),(805506096,1)]), (285283409 :: 208947 :: yS, [(285283409,0),(570566818,1)]), (302064786 :: 208947 :: yS, [(302064786,0),(553785441,4)]), (855641280 :: 208947 :: yS, [(855641280,0)]), (4097 :: 208947 :: yS, [(4097,0),(8194,5),(65552,4),(131104,1)]), (16781427 :: 208947 :: yS, [(16781427,0),(33763458,5),(268645392,4),(537004083,1)]), (16986227 :: 208947 :: yS, [(16986227,0),(33763507,5),(268645427,4),(537081907,1)]), (33565890 :: 208947 :: yS, [(33565890,0),(537005280,4),(855642177,5),(855704592,1)]), (3315 :: 208947 :: yS, [(3315,0),(212160,4),(855638067,1),(855846912,5)]), (16986177 :: 208947 :: yS, [(16986177,0),(33562803,5),(268502067,4),(537081888,1)]), (16784577 :: 208947 :: yS, [(16784577,0),(268504272,4),(855646338,5),(855771168,1)]), (208947 :: 1 :: yS, [(1,0),(32,1),(8192,5),(65536,4)]), (208947 :: 2 :: yS, [(2,0),(16,1),(4096,5),(131072,4)]), (855641280 :: 2 :: yS, [(64,2),(1024,6),(33554432,7),(536870912,3)]), (855641280 :: 1 :: yS, [(128,2),(2048,6),(16777216,7),(268435456,3)]), (208947 :: 212211 :: yS, [(212211,0),(855846963,1)]), (50344131 :: 212211 :: yS, [(318846163,8),(587348195,11),(822287473,10),(839068850,9)]), (855641280 :: 212211 :: yS, [(855641331,2),(855850176,6)])] = true := by decide +kernel
theorem y3 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (208947 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y3_b
  | m + 1, hm, hQ => cv (ad 208947 hQ) (c2 (y4 m (by omega) hQ) (c2 (y5 m (by omega) hQ) (c2 (y6 m (by omega) hQ) (c2 (y7 m (by omega) hQ) (c2 (y8 m (by omega) hQ) (c2 (y9 m (by omega) hQ) (c2 (y10 m (by omega) hQ) (c2 (y11 m (by omega) hQ) (c2 (y12 m (by omega) hQ) (c2 (y13 m (by omega) hQ) (c2 (y14 m (by omega) hQ) (c2 (ad 208947 (y1 (m + 1) (by omega) hQ)) (c2 (ad 208947 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855641280 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855641280 (y1 (m + 1) (by omega) hQ)) (c2 (ad 208947 (y2 (m + 1) (by omega) hQ)) (c2 (ad 50344131 (y2 (m + 1) (by omega) hQ)) (c2 (ad 855641280 (y2 (m + 1) (by omega) hQ)) c0)))))))))))))))))) y3_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y16_s : yR [285283409,3315] 8 [3315,285283409,258048,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y16 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (285283409 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 285283409 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 285283409 (ad 3315 (sdn yx11 hm))) (om 2181570690 (ad 285283409 (ad 3315 (sdn yx7 hm))) (om 258048 (ad 285283409 (ad 3315 (sdn yx2 hm))) (om 285283409 (ad 3315 hQ) (om 3315 (ad 285283409 hQ) (rfm y16_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y17_s : yR [553785441,3315] 8 [3315,553785441,258048,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y17 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (553785441 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 553785441 (ad 3315 (sdn yx4 hm))) (om 17452565520 (ad 553785441 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 553785441 (ad 3315 (sdn yx7 hm))) (om 258048 (ad 553785441 (ad 3315 (sdn yx2 hm))) (om 553785441 (ad 3315 hQ) (om 3315 (ad 553785441 hQ) (rfm y17_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y18_s : yR [855846912,3315] 8 [3315,855846912,63,4032,258048,1090785345,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,5),(203889,5),(212211,7),(318846163,6),(587348195,6),(822287473,6),(839068850,6),(855641331,7),(855846963,7),(855850176,7)]
theorem y18 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (855846912 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 855846912 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 855846912 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 855846912 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 855846912 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 855846912 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 855846912 (ad 3315 (sdn yx2 hm))) (om 4032 (ad 3315 (ad 855846912 (sdn yx1 hm))) (om 63 (ad 3315 (ad 855846912 (sdn yx0 hm))) (om 855846912 (ad 3315 hQ) (om 3315 (ad 855846912 hQ) (rfm y18_s (by omega))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y19_s : yR [65,3315] 8 [65,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y19 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (65 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 65 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 65 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 65 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 65 (ad 3315 (sdn yx7 hm))) (om 258048 (ad 65 (ad 3315 (sdn yx2 hm))) (om 65 (ad 3315 hQ) (rfm y19_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y20_s : yR [16781427,3315] 8 [3315,16781427,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,8)]
theorem y20 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16781427 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16781427 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 16781427 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 16781427 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 16781427 (ad 3315 (sdn yx7 hm))) (om 258048 (ad 16781427 (ad 3315 (sdn yx2 hm))) (om 16781427 (ad 3315 hQ) (om 3315 (ad 16781427 hQ) (rfm y20_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y21_s : yR [1040,3315] 8 [1040,258048,1090785345,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,6),(855641331,6),(855846963,7),(855850176,7)]
theorem y21 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (1040 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 1040 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 1040 (ad 3315 (sdn yx11 hm))) (om 2181570690 (ad 1040 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 1040 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 1040 (ad 3315 (sdn yx2 hm))) (om 1040 (ad 3315 hQ) (rfm y21_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y22_s : yR [268645392,3315] 8 [3315,268645392,1090785345,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,6),(855641331,7),(855846963,7),(855850176,7)]
theorem y22 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (268645392 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 268645392 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 268645392 (ad 3315 (sdn yx11 hm))) (om 2181570690 (ad 268645392 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 268645392 (ad 3315 (sdn yx6 hm))) (om 268645392 (ad 3315 hQ) (om 3315 (ad 268645392 hQ) (rfm y22_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y23_s : yR [33763458,3315] 8 [3315,33763458,1090785345,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,6),(587348195,6),(822287473,7),(839068850,6),(855641331,7),(855846963,7),(855850176,7)]
theorem y23 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (33763458 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 33763458 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 33763458 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 33763458 (ad 3315 (sdn yx10 hm))) (om 1090785345 (ad 33763458 (ad 3315 (sdn yx6 hm))) (om 33763458 (ad 3315 hQ) (om 3315 (ad 33763458 hQ) (rfm y23_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y24_s : yR [16784627,3315] 8 [16784627,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y24 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16784627 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16784627 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 16784627 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 16784627 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 16784627 (ad 3315 (sdn yx7 hm))) (om 258048 (ad 16784627 (ad 3315 (sdn yx2 hm))) (om 16784627 (ad 3315 hQ) (rfm y24_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y25_s : yR [537005299,3315] 8 [537005299,258048,1090785345,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,6),(855641331,6),(855846963,7),(855850176,7)]
theorem y25 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (537005299 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537005299 (ad 3315 (sdn yx4 hm))) (om 17452565520 (ad 537005299 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 537005299 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 537005299 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 537005299 (ad 3315 (sdn yx2 hm))) (om 537005299 (ad 3315 hQ) (rfm y25_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y26_s : yR [537004083,3315] 8 [3315,537004083,258048,1090785345,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,6),(855641331,6),(855846963,7),(855850176,8)]
theorem y26 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (537004083 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537004083 (ad 3315 (sdn yx4 hm))) (om 17452565520 (ad 537004083 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 537004083 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 537004083 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 537004083 (ad 3315 (sdn yx2 hm))) (om 537004083 (ad 3315 hQ) (om 3315 (ad 537004083 hQ) (rfm y26_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y27_s : yR [212160,3315] 8 [3315,212160,1090785345,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,6),(855641331,7),(855846963,8),(855850176,7)]
theorem y27 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (212160 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 212160 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 212160 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 212160 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 212160 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 212160 (ad 3315 (sdn yx6 hm))) (om 212160 (ad 3315 hQ) (om 3315 (ad 212160 hQ) (rfm y27_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y28_s : yR [2080,3315] 8 [2080,258048,1090785345,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,6),(855641331,6),(855846963,7),(855850176,7)]
theorem y28 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (2080 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 2080 (ad 3315 (sdn yx4 hm))) (om 17452565520 (ad 2080 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 2080 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 2080 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 2080 (ad 3315 (sdn yx2 hm))) (om 2080 (ad 3315 hQ) (rfm y28_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y29_s : yR [268504307,3315] 8 [268504307,258048,1090785345,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,6),(855641331,6),(855846963,7),(855850176,7)]
theorem y29 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (268504307 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 268504307 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 268504307 (ad 3315 (sdn yx11 hm))) (om 2181570690 (ad 268504307 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 268504307 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 268504307 (ad 3315 (sdn yx2 hm))) (om 268504307 (ad 3315 hQ) (rfm y29_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y30_s : yR [268502067,3315] 8 [3315,268502067,258048,1090785345,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,6),(855641331,6),(855846963,7),(855850176,8)]
theorem y30 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (268502067 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 268502067 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 268502067 (ad 3315 (sdn yx11 hm))) (om 2181570690 (ad 268502067 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 268502067 (ad 3315 (sdn yx6 hm))) (om 258048 (ad 268502067 (ad 3315 (sdn yx2 hm))) (om 268502067 (ad 3315 hQ) (om 3315 (ad 268502067 hQ) (rfm y30_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y31_s : yR [16784577,3315] 8 [3315,16784577,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,8),(855850176,7)]
theorem y31 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16784577 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16784577 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 16784577 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 16784577 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 16784577 (ad 3315 (sdn yx7 hm))) (om 258048 (ad 16784577 (ad 3315 (sdn yx2 hm))) (om 16784577 (ad 3315 hQ) (om 3315 (ad 16784577 hQ) (rfm y31_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y32_s : yR [16986177,3315] 8 [3315,16986177,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,7),(855850176,7)]
theorem y32 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16986177 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16986177 (ad 3315 (sdn yx4 hm))) (om 34905131040 (ad 16986177 (ad 3315 (sdn yx11 hm))) (om 17452565520 (ad 16986177 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 16986177 (ad 3315 (sdn yx7 hm))) (om 16986177 (ad 3315 hQ) (om 3315 (ad 16986177 hQ) (rfm y32_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y33_s : yR [537081888,3315] 8 [3315,537081888,1090785345,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,6),(855641331,7),(855846963,7),(855850176,7)]
theorem y33 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (537081888 :: 3315 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537081888 (ad 3315 (sdn yx4 hm))) (om 17452565520 (ad 537081888 (ad 3315 (sdn yx10 hm))) (om 2181570690 (ad 537081888 (ad 3315 (sdn yx7 hm))) (om 1090785345 (ad 537081888 (ad 3315 (sdn yx6 hm))) (om 537081888 (ad 3315 hQ) (om 3315 (ad 537081888 hQ) (rfm y33_s (by omega))))))))
theorem y15_b : SubRefuteFrom 855850227 (3315 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y15_c : cvC yA 855850227 (3315 :: yS) [(285283409 :: 3315 :: yS, [(285283409,0),(302064786,2)]), (553785441 :: 3315 :: yS, [(553785441,0),(570566818,2)]), (855846912 :: 3315 :: yS, [(855846912,0)]), (65 :: 3315 :: yS, [(65,0),(130,2)]), (16781427 :: 3315 :: yS, [(16781427,0),(33565890,2)]), (1040 :: 3315 :: yS, [(1040,0)]), (268645392 :: 3315 :: yS, [(268645392,0),(855704592,2)]), (33763458 :: 3315 :: yS, [(33763458,0),(855642177,2)]), (16784627 :: 3315 :: yS, [(16784627,0),(33565939,2)]), (537005299 :: 3315 :: yS, [(537005299,0)]), (537004083 :: 3315 :: yS, [(537004083,0),(537005280,2)]), (212160 :: 3315 :: yS, [(212160,0),(855638067,2)]), (2080 :: 3315 :: yS, [(2080,0)]), (268504307 :: 3315 :: yS, [(268504307,0)]), (268502067 :: 3315 :: yS, [(268502067,0),(268504272,2)]), (16784577 :: 3315 :: yS, [(16784577,0),(33562803,2)]), (16986177 :: 3315 :: yS, [(16986177,0),(855646338,2)]), (537081888 :: 3315 :: yS, [(537081888,0),(855771168,2)]), (3315 :: 1 :: yS, [(1,0),(128,2)]), (3315 :: 2 :: yS, [(2,0),(64,2)]), (855638067 :: 2 :: yS, [(16,1),(1024,6)]), (855638067 :: 1 :: yS, [(32,1),(2048,6)]), (855846912 :: 2 :: yS, [(4096,5),(33554432,7)]), (855846912 :: 1 :: yS, [(8192,5),(16777216,7)]), (212160 :: 1 :: yS, [(65536,4),(268435456,3)]), (212160 :: 2 :: yS, [(131072,4),(536870912,3)]), (3315 :: 208947 :: yS, [(208947,0),(855641280,2)]), (3315 :: 212211 :: yS, [(212211,0),(855641331,2)]), (285283409 :: 208947 :: yS, [(50344131,8)]), (285283409 :: 212211 :: yS, [(318846163,8)]), (570566818 :: 212211 :: yS, [(587348195,11)]), (302064786 :: 208947 :: yS, [(805506096,10)]), (302064786 :: 212211 :: yS, [(822287473,10),(839068850,13)]), (855638067 :: 212211 :: yS, [(855846963,1),(855850176,6)])] = true := by decide +kernel
theorem y15 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (3315 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y15_b
  | m + 1, hm, hQ => cv (ad 3315 hQ) (c2 (y16 m (by omega) hQ) (c2 (y17 m (by omega) hQ) (c2 (y18 m (by omega) hQ) (c2 (y19 m (by omega) hQ) (c2 (y20 m (by omega) hQ) (c2 (y21 m (by omega) hQ) (c2 (y22 m (by omega) hQ) (c2 (y23 m (by omega) hQ) (c2 (y24 m (by omega) hQ) (c2 (y25 m (by omega) hQ) (c2 (y26 m (by omega) hQ) (c2 (y27 m (by omega) hQ) (c2 (y28 m (by omega) hQ) (c2 (y29 m (by omega) hQ) (c2 (y30 m (by omega) hQ) (c2 (y31 m (by omega) hQ) (c2 (y32 m (by omega) hQ) (c2 (y33 m (by omega) hQ) (c2 (ad 3315 (y1 (m + 1) (by omega) hQ)) (c2 (ad 3315 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855638067 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855638067 (y1 (m + 1) (by omega) hQ)) (c2 (ad 855846912 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855846912 (y1 (m + 1) (by omega) hQ)) (c2 (ad 212160 (y1 (m + 1) (by omega) hQ)) (c2 (ad 212160 (y0 (m + 1) (by omega) hQ)) (c2 (y12 m (by omega) hQ) (c2 (ad 3315 (y2 (m + 1) (by omega) hQ)) (c2 (y5 m (by omega) hQ) (c2 (ad 285283409 (y2 (m + 1) (by omega) hQ)) (c2 (ad 570566818 (y2 (m + 1) (by omega) hQ)) (c2 (y6 m (by omega) hQ) (c2 (ad 302064786 (y2 (m + 1) (by omega) hQ)) (c2 (ad 855638067 (y2 (m + 1) (by omega) hQ)) c0)))))))))))))))))))))))))))))))))) y15_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y35_s : yR [16986227,16781427] 8 [16986227,4032,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y35 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16986227 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16986227 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 16986227 (ad 16781427 (sdn yx11 hm))) (om 17452565520 (ad 16986227 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 16986227 (ad 16781427 (sdn yx7 hm))) (om 4032 (ad 16986227 (ad 16781427 (sdn yx1 hm))) (om 16986227 (ad 16781427 hQ) (rfm y35_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y36_s : yR [16784627,16781427] 8 [16784627,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y36 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16784627 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16784627 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 16784627 (ad 16781427 (sdn yx11 hm))) (om 17452565520 (ad 16784627 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 16784627 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 16784627 (ad 16781427 (sdn yx2 hm))) (om 16784627 (ad 16781427 hQ) (rfm y36_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y37_s : yR [553785459,16781427] 8 [553785459,4032,258048,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,6),(855850176,7)]
theorem y37 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (553785459 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 553785459 (ad 16781427 (sdn yx4 hm))) (om 17452565520 (ad 553785459 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 553785459 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 553785459 (ad 16781427 (sdn yx2 hm))) (om 4032 (ad 553785459 (ad 16781427 (sdn yx1 hm))) (om 553785459 (ad 16781427 hQ) (rfm y37_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y38_s : yR [537004083,16781427] 8 [16781427,537004083,4032,258048,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,6),(855850176,8)]
theorem y38 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (537004083 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537004083 (ad 16781427 (sdn yx4 hm))) (om 17452565520 (ad 537004083 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 537004083 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 537004083 (ad 16781427 (sdn yx2 hm))) (om 4032 (ad 537004083 (ad 16781427 (sdn yx1 hm))) (om 537004083 (ad 16781427 hQ) (om 16781427 (ad 537004083 hQ) (rfm y38_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y39_s : yR [16784577,16781427] 8 [16781427,16784577,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,8),(855641331,6),(855846963,7),(855850176,7)]
theorem y39 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16784577 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16784577 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 16784577 (ad 16781427 (sdn yx11 hm))) (om 17452565520 (ad 16784577 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 16784577 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 16784577 (ad 16781427 (sdn yx2 hm))) (om 16784577 (ad 16781427 hQ) (om 16781427 (ad 16784577 hQ) (rfm y39_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y40_s : yR [16986177,16781427] 8 [16781427,16986177,4032,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,8),(855641331,7),(855846963,6),(855850176,7)]
theorem y40 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16986177 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16986177 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 16986177 (ad 16781427 (sdn yx11 hm))) (om 17452565520 (ad 16986177 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 16986177 (ad 16781427 (sdn yx7 hm))) (om 4032 (ad 16986177 (ad 16781427 (sdn yx1 hm))) (om 16986177 (ad 16781427 hQ) (om 16781427 (ad 16986177 hQ) (rfm y40_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y41_s : yR [268504272,16781427] 8 [16781427,268504272,258048,2181570690,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,7),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y41 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (268504272 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 268504272 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 268504272 (ad 16781427 (sdn yx11 hm))) (om 2181570690 (ad 268504272 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 268504272 (ad 16781427 (sdn yx2 hm))) (om 268504272 (ad 16781427 hQ) (om 16781427 (ad 268504272 hQ) (rfm y41_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y42_s : yR [537081888,16781427] 8 [16781427,537081888,4032,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y42 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (537081888 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537081888 (ad 16781427 (sdn yx4 hm))) (om 17452565520 (ad 537081888 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 537081888 (ad 16781427 (sdn yx7 hm))) (om 4032 (ad 537081888 (ad 16781427 (sdn yx1 hm))) (om 537081888 (ad 16781427 hQ) (om 16781427 (ad 537081888 hQ) (rfm y42_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y43_s : yR [839068800,16781427] 8 [839068800,4032,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,6),(855850176,7)]
theorem y43 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (839068800 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 839068800 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 839068800 (ad 16781427 (sdn yx11 hm))) (om 17452565520 (ad 839068800 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 839068800 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 839068800 (ad 16781427 (sdn yx2 hm))) (om 4032 (ad 839068800 (ad 16781427 (sdn yx1 hm))) (om 839068800 (ad 16781427 hQ) (rfm y43_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y44_s : yR [537005280,16781427] 8 [16781427,537005280,258048,2181570690,17452565520,1056964608] := gs (yL) [(79059,5),(203889,4),(212211,6),(318846163,7),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y44 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (537005280 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537005280 (ad 16781427 (sdn yx4 hm))) (om 17452565520 (ad 537005280 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 537005280 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 537005280 (ad 16781427 (sdn yx2 hm))) (om 537005280 (ad 16781427 hQ) (om 16781427 (ad 537005280 hQ) (rfm y44_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y45_s : yR [855771168,16781427] 8 [16781427,855771168,4032,258048,2181570690,17452565520] := gs (yL) [(79059,5),(203889,5),(212211,7),(318846163,7),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,6),(855850176,7)]
theorem y45 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (855771168 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 17452565520 (ad 855771168 (ad 16781427 (sdn yx10 hm))) (om 2181570690 (ad 855771168 (ad 16781427 (sdn yx7 hm))) (om 258048 (ad 855771168 (ad 16781427 (sdn yx2 hm))) (om 4032 (ad 855771168 (ad 16781427 (sdn yx1 hm))) (om 855771168 (ad 16781427 hQ) (om 16781427 (ad 855771168 hQ) (rfm y45_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y46_s : yR [33763458,16781427] 8 [16781427,33763458,4032,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,6),(587348195,6),(822287473,7),(839068850,7),(855641331,7),(855846963,6),(855850176,7)]
theorem y46 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (33763458 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 33763458 (ad 16781427 (sdn yx4 hm))) (om 34905131040 (ad 33763458 (ad 16781427 (sdn yx11 hm))) (om 17452565520 (ad 33763458 (ad 16781427 (sdn yx10 hm))) (om 4032 (ad 33763458 (ad 16781427 (sdn yx1 hm))) (om 33763458 (ad 16781427 hQ) (om 16781427 (ad 33763458 hQ) (rfm y46_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y48_s : yR [50347251,33565890,16781427] 7 [50347251,258048,17452565520,34905131040,1056964608] := gs (yL) [(79059,3),(203889,4),(212211,5),(318846163,5),(587348195,5),(822287473,6),(839068850,6),(855641331,5),(855846963,6),(855850176,6)]
theorem y48 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (50347251 :: 33565890 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 50347251 (ad 33565890 (ad 16781427 (sdn yx4 hm)))) (om 34905131040 (ad 50347251 (ad 33565890 (ad 16781427 (sdn yx11 hm)))) (om 17452565520 (ad 50347251 (ad 33565890 (ad 16781427 (sdn yx10 hm)))) (om 258048 (ad 50347251 (ad 33565890 (ad 16781427 (sdn yx2 hm)))) (om 50347251 (ad 33565890 (ad 16781427 hQ)) (rfm y48_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y49_s : yR [66,33565890,16781427] 7 [66,258048,17452565520,34905131040,1056964608] := gs (yL) [(79059,3),(203889,4),(212211,5),(318846163,5),(587348195,5),(822287473,6),(839068850,6),(855641331,5),(855846963,6),(855850176,6)]
theorem y49 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (66 :: 33565890 :: 16781427 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 66 (ad 33565890 (ad 16781427 (sdn yx4 hm)))) (om 34905131040 (ad 66 (ad 33565890 (ad 16781427 (sdn yx11 hm)))) (om 17452565520 (ad 66 (ad 33565890 (ad 16781427 (sdn yx10 hm)))) (om 258048 (ad 66 (ad 33565890 (ad 16781427 (sdn yx2 hm)))) (om 66 (ad 33565890 (ad 16781427 hQ)) (rfm y49_s (by omega)))))))
theorem y47_b : SubRefuteFrom 855850227 (33565890 :: 16781427 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y47_c : cvC yA 855850227 (33565890 :: 16781427 :: yS) [(50347251 :: 33565890 :: 16781427 :: yS, [(50347251,0)]), (66 :: 33565890 :: 16781427 :: yS, [(66,0)]), (33565890 :: 16781427 :: 1 :: yS, [(1,0),(128,2)]), (33565890 :: 16781427 :: 2 :: yS, [(2,0),(64,2)]), (855704592 :: 537004083 :: 2 :: yS, [(16,1),(1024,6)]), (855704592 :: 537004083 :: 1 :: yS, [(32,1),(2048,6)]), (33565890 :: 16781427 :: 3315 :: yS, [(3315,0)]), (855642177 :: 33763458 :: 2 :: yS, [(4096,5),(33554432,7)]), (855642177 :: 33763458 :: 1 :: yS, [(8192,5),(16777216,7)]), (537005280 :: 268645392 :: 1 :: yS, [(65536,4),(268435456,3)]), (537005280 :: 268645392 :: 2 :: yS, [(131072,4),(536870912,3)]), (33565890 :: 16781427 :: 208947 :: yS, [(208947,0),(855641280,2)]), (537005280 :: 268645392 :: 3315 :: yS, [(212160,4),(855638067,3)]), (33565890 :: 16781427 :: 212211 :: yS, [(212211,0),(855641331,2)]), (33565890 :: 16784577 :: 16781427 :: yS, [(16784577,0),(33562803,2)]), (33565890 :: 16784627 :: 16781427 :: yS, [(16784627,0),(33565939,2)]), (33565890 :: 16986177 :: 16781427 :: yS, [(16986177,0),(855646338,2)]), (33565890 :: 16986227 :: 16781427 :: yS, [(16986227,0),(855649474,2)]), (33763458 :: 537004083 :: 16781427 :: yS, [(33763458,11),(855642177,15)]), (268645392 :: 553785459 :: 16781427 :: yS, [(33766594,12),(855642227,8)]), (268645392 :: 16781427 :: 208947 :: yS, [(50344131,8)]), (268645392 :: 16986227 :: 16781427 :: yS, [(50344179,8),(50347203,12)]), (268645392 :: 16784577 :: 16781427 :: yS, [(268502067,8),(268504272,12)]), (268645392 :: 537005280 :: 16781427 :: yS, [(268645392,4),(855704592,3)]), (268645392 :: 16781427 :: 3315 :: yS, [(285283409,8),(302064786,12)]), (268645392 :: 16784627 :: 16781427 :: yS, [(285283443,8),(302066898,12)]), (268645392 :: 16781427 :: 212211 :: yS, [(318846163,8)]), (33565890 :: 537004083 :: 16781427 :: yS, [(537004083,0),(537005280,2)]), (33565890 :: 537081888 :: 16781427 :: yS, [(537081888,0),(855771168,2)]), (537004083 :: 33763458 :: 3315 :: yS, [(553785441,15),(570566818,11)]), (33565890 :: 553785459 :: 16781427 :: yS, [(553785459,0),(570567906,2)]), (537004083 :: 33763458 :: 212211 :: yS, [(587348195,11)]), (855704592 :: 33565890 :: 208947 :: yS, [(805506096,10)]), (33565890 :: 839068800 :: 16781427 :: yS, [(822284337,2),(839068800,0)]), (855704592 :: 33565890 :: 212211 :: yS, [(822287473,10),(839068850,13)]), (855642177 :: 33763458 :: 3315 :: yS, [(855846912,5)]), (855704592 :: 537004083 :: 212211 :: yS, [(855846963,1),(855850176,6)])] = true := by decide +kernel
theorem y47 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (33565890 :: 16781427 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y47_b
  | m + 1, hm, hQ => cv (ad 33565890 (ad 16781427 hQ)) (c2 (y48 m (by omega) hQ) (c2 (y49 m (by omega) hQ) (c2 (ad 33565890 (ad 16781427 (y1 (m + 2) (by omega) hQ))) (c2 (ad 33565890 (ad 16781427 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855704592 (ad 537004083 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855704592 (ad 537004083 (y1 (m + 2) (by omega) hQ))) (c2 (ad 33565890 (y20 (m + 1) (by omega) hQ)) (c2 (ad 855642177 (ad 33763458 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855642177 (ad 33763458 (y1 (m + 2) (by omega) hQ))) (c2 (ad 537005280 (ad 268645392 (y1 (m + 2) (by omega) hQ))) (c2 (ad 537005280 (ad 268645392 (y0 (m + 2) (by omega) hQ))) (c2 (ad 33565890 (y9 (m + 1) (by omega) hQ)) (c2 (ad 537005280 (y22 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (ad 16781427 (y2 (m + 2) (by omega) hQ))) (c2 (ad 33565890 (y39 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y36 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y40 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y35 (m + 1) (by omega) hQ)) (c2 (ad 33763458 (y38 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y37 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y9 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y35 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y39 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y44 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y20 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y36 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (ad 16781427 (y2 (m + 2) (by omega) hQ))) (c2 (ad 33565890 (y38 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y42 (m + 1) (by omega) hQ)) (c2 (ad 537004083 (y23 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y37 (m + 1) (by omega) hQ)) (c2 (ad 537004083 (ad 33763458 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855704592 (y11 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y43 (m + 1) (by omega) hQ)) (c2 (ad 855704592 (ad 33565890 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855642177 (y23 (m + 1) (by omega) hQ)) (c2 (ad 855704592 (ad 537004083 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))))) y47_c
theorem y34_b : SubRefuteFrom 855850227 (16781427 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y34_c : cvC yA 855850227 (16781427 :: yS) [(16986227 :: 16781427 :: yS, [(16986227,0),(50344179,8)]), (16784627 :: 16781427 :: yS, [(16784627,0),(285283443,8)]), (553785459 :: 16781427 :: yS, [(553785459,0),(855642227,8)]), (537004083 :: 16781427 :: yS, [(537004083,0),(855642177,8)]), (16784577 :: 16781427 :: yS, [(16784577,0),(268502067,8)]), (16986177 :: 16781427 :: yS, [(16986177,0),(33562803,8)]), (268504272 :: 16781427 :: yS, [(268504272,0)]), (537081888 :: 16781427 :: yS, [(537081888,0),(855646338,8)]), (839068800 :: 16781427 :: yS, [(839068800,0)]), (537005280 :: 16781427 :: yS, [(537005280,0),(855704592,3)]), (855771168 :: 16781427 :: yS, [(855771168,0)]), (33763458 :: 16781427 :: yS, [(33763458,0)]), (33565890 :: 16781427 :: yS, [(33565890,0),(268645392,8)]), (16781427 :: 1 :: yS, [(1,0)]), (16781427 :: 2 :: yS, [(2,0),(4096,8)]), (537004083 :: 2 :: yS, [(16,1),(64,15)]), (537004083 :: 1 :: yS, [(32,1),(16777216,15)]), (33565890 :: 1 :: yS, [(128,2),(65536,10)]), (855704592 :: 2 :: yS, [(1024,6)]), (855704592 :: 1 :: yS, [(2048,6),(268435456,13)]), (16781427 :: 3315 :: yS, [(3315,0),(285283409,8)]), (33763458 :: 1 :: yS, [(8192,5)]), (268645392 :: 2 :: yS, [(131072,4),(33554432,12)]), (16781427 :: 208947 :: yS, [(208947,0),(50344131,8)]), (268645392 :: 3315 :: yS, [(212160,4),(302064786,12)]), (16781427 :: 212211 :: yS, [(212211,0),(318846163,8)]), (537005280 :: 2 :: yS, [(536870912,3)]), (537004083 :: 3315 :: yS, [(553785441,15),(855638067,1)]), (33763458 :: 3315 :: yS, [(570566818,11),(855846912,5)]), (33763458 :: 212211 :: yS, [(587348195,11),(855846963,5)]), (33565890 :: 208947 :: yS, [(805506096,10),(855641280,2)]), (33565890 :: 212211 :: yS, [(822287473,10),(855641331,2)]), (855642177 :: 212211 :: yS, [(839068850,9),(855850176,7)])] = true := by decide +kernel
theorem y34 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (16781427 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y34_b
  | m + 1, hm, hQ => cv (ad 16781427 hQ) (c2 (y35 m (by omega) hQ) (c2 (y36 m (by omega) hQ) (c2 (y37 m (by omega) hQ) (c2 (y38 m (by omega) hQ) (c2 (y39 m (by omega) hQ) (c2 (y40 m (by omega) hQ) (c2 (y41 m (by omega) hQ) (c2 (y42 m (by omega) hQ) (c2 (y43 m (by omega) hQ) (c2 (y44 m (by omega) hQ) (c2 (y45 m (by omega) hQ) (c2 (y46 m (by omega) hQ) (c2 (y47 m (by omega) hQ) (c2 (ad 16781427 (y1 (m + 1) (by omega) hQ)) (c2 (ad 16781427 (y0 (m + 1) (by omega) hQ)) (c2 (ad 537004083 (y0 (m + 1) (by omega) hQ)) (c2 (ad 537004083 (y1 (m + 1) (by omega) hQ)) (c2 (ad 33565890 (y1 (m + 1) (by omega) hQ)) (c2 (ad 855704592 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855704592 (y1 (m + 1) (by omega) hQ)) (c2 (y20 m (by omega) hQ) (c2 (ad 33763458 (y1 (m + 1) (by omega) hQ)) (c2 (ad 268645392 (y0 (m + 1) (by omega) hQ)) (c2 (y9 m (by omega) hQ) (c2 (y22 m (by omega) hQ) (c2 (ad 16781427 (y2 (m + 1) (by omega) hQ)) (c2 (ad 537005280 (y0 (m + 1) (by omega) hQ)) (c2 (y26 m (by omega) hQ) (c2 (y23 m (by omega) hQ) (c2 (ad 33763458 (y2 (m + 1) (by omega) hQ)) (c2 (y11 m (by omega) hQ) (c2 (ad 33565890 (y2 (m + 1) (by omega) hQ)) (c2 (ad 855642177 (y2 (m + 1) (by omega) hQ)) c0))))))))))))))))))))))))))))))))) y34_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y51_s : yR [50347203,16784577] 8 [50347203,63,258048,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,6),(587348195,6),(822287473,7),(839068850,7),(855641331,6),(855846963,7),(855850176,6)]
theorem y51 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (50347203 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 50347203 (ad 16784577 (sdn yx4 hm))) (om 34905131040 (ad 50347203 (ad 16784577 (sdn yx11 hm))) (om 17452565520 (ad 50347203 (ad 16784577 (sdn yx10 hm))) (om 258048 (ad 50347203 (ad 16784577 (sdn yx2 hm))) (om 63 (ad 50347203 (ad 16784577 (sdn yx0 hm))) (om 50347203 (ad 16784577 hQ) (rfm y51_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y52_s : yR [16784627,16784577] 8 [16784627,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,7)]
theorem y52 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16784627 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16784627 (ad 16784577 (sdn yx4 hm))) (om 34905131040 (ad 16784627 (ad 16784577 (sdn yx11 hm))) (om 17452565520 (ad 16784627 (ad 16784577 (sdn yx10 hm))) (om 2181570690 (ad 16784627 (ad 16784577 (sdn yx7 hm))) (om 258048 (ad 16784627 (ad 16784577 (sdn yx2 hm))) (om 16784627 (ad 16784577 hQ) (rfm y52_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y53_s : yR [16989377,16784577] 8 [16989377,63,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,7),(855846963,7),(855850176,6)]
theorem y53 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16989377 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 16989377 (ad 16784577 (sdn yx4 hm))) (om 34905131040 (ad 16989377 (ad 16784577 (sdn yx11 hm))) (om 17452565520 (ad 16989377 (ad 16784577 (sdn yx10 hm))) (om 2181570690 (ad 16989377 (ad 16784577 (sdn yx7 hm))) (om 63 (ad 16989377 (ad 16784577 (sdn yx0 hm))) (om 16989377 (ad 16784577 hQ) (rfm y53_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y54_s : yR [839065650,16784577] 8 [839065650,63,258048,2181570690,17452565520,34905131040,1056964608] := gs (yL) [(79059,4),(203889,4),(212211,6),(318846163,6),(587348195,6),(822287473,6),(839068850,7),(855641331,6),(855846963,7),(855850176,6)]
theorem y54 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (839065650 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 839065650 (ad 16784577 (sdn yx4 hm))) (om 34905131040 (ad 839065650 (ad 16784577 (sdn yx11 hm))) (om 17452565520 (ad 839065650 (ad 16784577 (sdn yx10 hm))) (om 2181570690 (ad 839065650 (ad 16784577 (sdn yx7 hm))) (om 258048 (ad 839065650 (ad 16784577 (sdn yx2 hm))) (om 63 (ad 839065650 (ad 16784577 (sdn yx0 hm))) (om 839065650 (ad 16784577 hQ) (rfm y54_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y56_s : yR [268504272,16986177,16784577] 7 [16784577,16986177,268504272,63,2181570690,34905131040,1056964608] := gs (yL) [(79059,3),(203889,3),(212211,5),(318846163,5),(587348195,6),(822287473,5),(839068850,7),(855641331,6),(855846963,7),(855850176,5)]
theorem y56 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (268504272 :: 16986177 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 268504272 (ad 16986177 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 268504272 (ad 16986177 (ad 16784577 (sdn yx11 hm)))) (om 2181570690 (ad 268504272 (ad 16986177 (ad 16784577 (sdn yx7 hm)))) (om 63 (ad 268504272 (ad 16986177 (ad 16784577 (sdn yx0 hm)))) (om 268504272 (ad 16986177 (ad 16784577 hQ)) (om 16986177 (ad 268504272 (ad 16784577 hQ)) (om 16784577 (ad 268504272 (ad 16986177 hQ)) (rfm y56_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y57_s : yR [33562803,16986177,16784577] 7 [16784577,16986177,33562803,17452565520,34905131040,1056964608] := gs (yL) [(79059,3),(203889,4),(212211,5),(318846163,5),(587348195,5),(822287473,6),(839068850,7),(855641331,6),(855846963,6),(855850176,6)]
theorem y57 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (33562803 :: 16986177 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 33562803 (ad 16986177 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 33562803 (ad 16986177 (ad 16784577 (sdn yx11 hm)))) (om 17452565520 (ad 33562803 (ad 16986177 (ad 16784577 (sdn yx10 hm)))) (om 33562803 (ad 16986177 (ad 16784577 hQ)) (om 16986177 (ad 33562803 (ad 16784577 hQ)) (om 16784577 (ad 33562803 (ad 16986177 hQ)) (rfm y57_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y58_s : yR [268502067,16986177,16784577] 7 [16784577,16986177,268502067,2181570690,34905131040,1056964608] := gs (yL) [(79059,3),(203889,3),(212211,5),(318846163,5),(587348195,6),(822287473,5),(839068850,7),(855641331,6),(855846963,6),(855850176,6)]
theorem y58 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (268502067 :: 16986177 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 268502067 (ad 16986177 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 268502067 (ad 16986177 (ad 16784577 (sdn yx11 hm)))) (om 2181570690 (ad 268502067 (ad 16986177 (ad 16784577 (sdn yx7 hm)))) (om 268502067 (ad 16986177 (ad 16784577 hQ)) (om 16986177 (ad 268502067 (ad 16784577 hQ)) (om 16784577 (ad 268502067 (ad 16986177 hQ)) (rfm y58_s (by omega))))))))
theorem y55_b : SubRefuteFrom 855850227 (16986177 :: 16784577 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y55_c : cvC yA 855850227 (16986177 :: 16784577 :: yS) [(268504272 :: 16986177 :: 16784577 :: yS, [(268504272,0),(537081888,7)]), (33562803 :: 16986177 :: 16784577 :: yS, [(33562803,0),(855646338,7)]), (268502067 :: 16986177 :: 16784577 :: yS, [(268502067,0),(855771168,7)]), (16986177 :: 16784577 :: 1 :: yS, [(1,0),(16777216,7)]), (16986177 :: 16784577 :: 2 :: yS, [(2,0),(33554432,7)]), (537081888 :: 855771168 :: 2 :: yS, [(16,1),(536870912,3)]), (537081888 :: 855771168 :: 1 :: yS, [(32,1),(268435456,3)]), (855646338 :: 33562803 :: 2 :: yS, [(64,2),(4096,5)]), (855646338 :: 33562803 :: 1 :: yS, [(128,2),(8192,5)]), (268504272 :: 268502067 :: 2 :: yS, [(1024,6),(131072,4)]), (268504272 :: 268502067 :: 1 :: yS, [(2048,6),(65536,4)]), (16986177 :: 16784577 :: 3315 :: yS, [(3315,0),(855846912,7)]), (16784577 :: 16986177 :: 208947 :: yS, [(208947,0),(855641280,7)]), (268504272 :: 268502067 :: 3315 :: yS, [(212160,4)]), (16986177 :: 16784577 :: 212211 :: yS, [(212211,0),(855850176,7)]), (16986177 :: 16784577 :: 16781427 :: yS, [(16781427,0),(855642177,7)]), (16986177 :: 16784627 :: 16784577 :: yS, [(16784627,0),(855846977,7)]), (268504272 :: 50347203 :: 16784577 :: yS, [(16986227,10),(855645377,14)]), (16986177 :: 16989377 :: 16784577 :: yS, [(16989377,0)]), (537081888 :: 16986177 :: 16781427 :: yS, [(33565890,12),(33763458,11)]), (537081888 :: 16986177 :: 208947 :: yS, [(50344131,11)]), (16986177 :: 50347203 :: 16784577 :: yS, [(50347203,0),(50540739,7)]), (268504272 :: 16784577 :: 16781427 :: yS, [(268645392,10),(537005280,14)]), (33562803 :: 268502067 :: 3315 :: yS, [(285283409,8),(553785441,15)]), (268504272 :: 16989377 :: 16784577 :: yS, [(285285585,14),(553859169,10)]), (268504272 :: 16784627 :: 16784577 :: yS, [(285422673,10),(553786593,14)]), (537081888 :: 16986177 :: 3315 :: yS, [(302064786,12),(570566818,11)]), (33562803 :: 268502067 :: 212211 :: yS, [(318846163,8),(587348195,15)]), (855771168 :: 537081888 :: 16781427 :: yS, [(537004083,1),(855704592,3)]), (268504272 :: 16784577 :: 208947 :: yS, [(805506096,10)]), (16784577 :: 268504272 :: 212211 :: yS, [(822287473,10)]), (16986177 :: 839065650 :: 16784577 :: yS, [(838864050,7),(839065650,0)]), (855646338 :: 855771168 :: 212211 :: yS, [(839068850,9)]), (855771168 :: 537081888 :: 3315 :: yS, [(855638067,1)]), (855646338 :: 33562803 :: 212211 :: yS, [(855641331,2),(855846963,5)])] = true := by decide +kernel
theorem y55 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (16986177 :: 16784577 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y55_b
  | m + 1, hm, hQ => cv (ad 16986177 (ad 16784577 hQ)) (c2 (y56 m (by omega) hQ) (c2 (y57 m (by omega) hQ) (c2 (y58 m (by omega) hQ) (c2 (ad 16986177 (ad 16784577 (y1 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 16784577 (y0 (m + 2) (by omega) hQ))) (c2 (ad 537081888 (ad 855771168 (y0 (m + 2) (by omega) hQ))) (c2 (ad 537081888 (ad 855771168 (y1 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 33562803 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 33562803 (y1 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 268502067 (y0 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 268502067 (y1 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (y31 (m + 1) (by omega) hQ)) (c2 (ad 16784577 (y13 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y30 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (ad 16784577 (y2 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (y39 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (y52 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y51 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (y53 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y40 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y13 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (y51 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y39 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y30 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y53 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y52 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y32 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 268502067 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y42 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y14 (m + 1) (by omega) hQ)) (c2 (ad 16784577 (ad 268504272 (y2 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (y54 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (ad 855771168 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y33 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (ad 33562803 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))) y55_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y60_s : yR [1025,268502067,16784577] 7 [1025,258048,2181570690,34905131040,1056964608] := gs (yL) [(79059,3),(203889,3),(212211,5),(318846163,5),(587348195,6),(822287473,5),(839068850,6),(855641331,5),(855846963,6),(855850176,6)]
theorem y60 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (1025 :: 268502067 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 1025 (ad 268502067 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 1025 (ad 268502067 (ad 16784577 (sdn yx11 hm)))) (om 2181570690 (ad 1025 (ad 268502067 (ad 16784577 (sdn yx7 hm)))) (om 258048 (ad 1025 (ad 268502067 (ad 16784577 (sdn yx2 hm)))) (om 1025 (ad 268502067 (ad 16784577 hQ)) (rfm y60_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y61_s : yR [285285619,268502067,16784577] 7 [285285619,258048,2181570690,34905131040,1056964608] := gs (yL) [(79059,3),(203889,3),(212211,5),(318846163,5),(587348195,6),(822287473,5),(839068850,6),(855641331,5),(855846963,6),(855850176,6)]
theorem y61 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (285285619 :: 268502067 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 285285619 (ad 268502067 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 285285619 (ad 268502067 (ad 16784577 (sdn yx11 hm)))) (om 2181570690 (ad 285285619 (ad 268502067 (ad 16784577 (sdn yx7 hm)))) (om 258048 (ad 285285619 (ad 268502067 (ad 16784577 (sdn yx2 hm)))) (om 285285619 (ad 268502067 (ad 16784577 hQ)) (rfm y61_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y62_s : yR [537081888,268502067,16784577] 7 [16784577,268502067,537081888,2181570690,1056964608] := gs (yL) [(79059,4),(203889,3),(212211,5),(318846163,6),(587348195,6),(822287473,5),(839068850,6),(855641331,6),(855846963,6),(855850176,6)]
theorem y62 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (537081888 :: 268502067 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 537081888 (ad 268502067 (ad 16784577 (sdn yx4 hm)))) (om 2181570690 (ad 537081888 (ad 268502067 (ad 16784577 (sdn yx7 hm)))) (om 537081888 (ad 268502067 (ad 16784577 hQ)) (om 268502067 (ad 537081888 (ad 16784577 hQ)) (om 16784577 (ad 537081888 (ad 268502067 hQ)) (rfm y62_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y64_s : yR [855776481,855771168,268502067,16784577] 6 [268502067,855776481,258048,2181570690] := gs (yL) [(79059,4),(203889,3),(212211,5),(318846163,5),(587348195,5),(822287473,4),(839068850,5),(855641331,4),(855846963,5),(855850176,5)]
theorem y64 (m : ℕ) (hm : m + 4 ≤ 10) (hQ : yQ (m + 3)) : SubRefuteFrom 855850227 (855776481 :: 855771168 :: 268502067 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 2181570690 (ad 855776481 (ad 855771168 (ad 268502067 (ad 16784577 (sdn yx7 hm))))) (om 258048 (ad 855776481 (ad 855771168 (ad 268502067 (ad 16784577 (sdn yx2 hm))))) (om 855776481 (ad 855771168 (ad 268502067 (ad 16784577 hQ))) (om 268502067 (ad 855776481 (ad 855771168 (ad 16784577 hQ))) (rfm y64_s (by omega))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y65_s : yR [16779264,855771168,268502067,16784577] 6 [268502067,16779264,258048,2181570690] := gs (yL) [(79059,4),(203889,3),(212211,5),(318846163,5),(587348195,5),(822287473,4),(839068850,5),(855641331,4),(855846963,5),(855850176,5)]
theorem y65 (m : ℕ) (hm : m + 4 ≤ 10) (hQ : yQ (m + 3)) : SubRefuteFrom 855850227 (16779264 :: 855771168 :: 268502067 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 2181570690 (ad 16779264 (ad 855771168 (ad 268502067 (ad 16784577 (sdn yx7 hm))))) (om 258048 (ad 16779264 (ad 855771168 (ad 268502067 (ad 16784577 (sdn yx2 hm))))) (om 16779264 (ad 855771168 (ad 268502067 (ad 16784577 hQ))) (om 268502067 (ad 16779264 (ad 855771168 (ad 16784577 hQ))) (rfm y65_s (by omega))))))
theorem y63_b : SubRefuteFrom 855850227 (855771168 :: 268502067 :: 16784577 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y63_c : cvC yA 855850227 (855771168 :: 268502067 :: 16784577 :: yS) [(855776481 :: 855771168 :: 268502067 :: 16784577 :: yS, [(855776481,0),(855837747,8)]), (16779264 :: 855771168 :: 268502067 :: 16784577 :: yS, [(16779264,0),(268435488,8)]), (855771168 :: 268502067 :: 16784577 :: 1 :: yS, [(1,0)]), (855771168 :: 268502067 :: 16784577 :: 2 :: yS, [(2,0),(4096,8)]), (16784577 :: 33562803 :: 855771168 :: 2 :: yS, [(16,1),(64,15)]), (16784577 :: 33562803 :: 855771168 :: 1 :: yS, [(32,1),(16777216,15)]), (537081888 :: 268504272 :: 33562803 :: 1 :: yS, [(128,2),(65536,10)]), (16986177 :: 855646338 :: 268502067 :: 2 :: yS, [(1024,6)]), (855771168 :: 1025 :: 268502067 :: 16784577 :: yS, [(1025,0)]), (16986177 :: 855646338 :: 268502067 :: 1 :: yS, [(2048,6),(268435456,13)]), (855771168 :: 16784577 :: 268502067 :: 3315 :: yS, [(3315,0),(285283409,8)]), (268504272 :: 537081888 :: 855646338 :: 1 :: yS, [(8192,5)]), (33562803 :: 855771168 :: 839065650 :: 16784577 :: yS, [(79059,1)]), (855646338 :: 16986177 :: 268504272 :: 2 :: yS, [(131072,4),(33554432,12)]), (855646338 :: 268504272 :: 16986177 :: 208947 :: yS, [(208947,4),(50344131,12)]), (16986177 :: 855646338 :: 268502067 :: 3315 :: yS, [(212160,6),(302064786,13)]), (855771168 :: 268502067 :: 16784577 :: 212211 :: yS, [(212211,0),(318846163,8)]), (855771168 :: 268502067 :: 16784577 :: 16781427 :: yS, [(16781427,0)]), (855771168 :: 268502067 :: 16784627 :: 16784577 :: yS, [(16784627,0),(285283443,8)]), (855771168 :: 268502067 :: 16986177 :: 16784577 :: yS, [(16986177,0),(33562803,8)]), (855771168 :: 268502067 :: 16989377 :: 16784577 :: yS, [(16989377,0),(302064819,8)]), (855646338 :: 268504272 :: 16986177 :: 16781427 :: yS, [(33565890,12),(268645392,4)]), (537081888 :: 855646338 :: 268504272 :: 16781427 :: yS, [(33763458,5)]), (855771168 :: 268502067 :: 50347203 :: 16784577 :: yS, [(50347203,0),(268645427,8)]), (855646338 :: 268504272 :: 16986177 :: 16784577 :: yS, [(268504272,4)]), (33562803 :: 537081888 :: 16989377 :: 16784577 :: yS, [(268504307,3),(285285585,14)]), (855771168 :: 285285619 :: 268502067 :: 16784577 :: yS, [(285285619,0)]), (33562803 :: 16784577 :: 537081888 :: 2 :: yS, [(536870912,3)]), (33562803 :: 855771168 :: 16784577 :: 16781427 :: yS, [(537004083,1),(855642177,15)]), (33562803 :: 537081888 :: 16784577 :: 16781427 :: yS, [(537005280,14),(855704592,3)]), (855771168 :: 33562803 :: 16986177 :: 16784577 :: yS, [(537081888,1),(855646338,15)]), (33562803 :: 537081888 :: 16784577 :: 3315 :: yS, [(553785441,14),(855638067,3)]), (33562803 :: 537081888 :: 16784627 :: 16784577 :: yS, [(553786593,14),(855704627,3)]), (16986177 :: 855771168 :: 268502067 :: 3315 :: yS, [(570566818,9),(855846912,7)]), (33562803 :: 537081888 :: 839065650 :: 16784577 :: yS, [(587348160,3),(839065650,14)]), (268504272 :: 855646338 :: 537081888 :: 212211 :: yS, [(587348195,11),(855846963,5)]), (268502067 :: 855771168 :: 16986177 :: 208947 :: yS, [(805506096,9),(855641280,7)]), (33562803 :: 537081888 :: 50347203 :: 16784577 :: yS, [(805506099,3),(855645377,14)]), (537081888 :: 33562803 :: 268504272 :: 212211 :: yS, [(822287473,10),(855641331,2)]), (268502067 :: 16986177 :: 855771168 :: 212211 :: yS, [(839068850,9),(855850176,7)]), (33562803 :: 855771168 :: 16784627 :: 16784577 :: yS, [(855771187,1),(855775329,15)]), (855771168 :: 33562803 :: 50347203 :: 16784577 :: yS, [(855772384,15),(855837744,1)]), (855771168 :: 33562803 :: 16989377 :: 16784577 :: yS, [(855779490,15),(855848992,1)])] = true := by decide +kernel
theorem y63 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (855771168 :: 268502067 :: 16784577 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y63_b
  | m + 1, hm, hQ => cv (ad 855771168 (ad 268502067 (ad 16784577 hQ))) (c2 (y64 m (by omega) hQ) (c2 (y65 m (by omega) hQ) (c2 (ad 855771168 (ad 268502067 (ad 16784577 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 855771168 (ad 268502067 (ad 16784577 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 16784577 (ad 33562803 (ad 855771168 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 16784577 (ad 33562803 (ad 855771168 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 537081888 (ad 268504272 (ad 33562803 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 16986177 (ad 855646338 (ad 268502067 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 855771168 (y60 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (ad 855646338 (ad 268502067 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 855771168 (ad 16784577 (y30 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 537081888 (ad 855646338 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 33562803 (ad 855771168 (y54 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 16986177 (ad 268504272 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 855646338 (ad 268504272 (y13 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 855646338 (y30 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (ad 268502067 (ad 16784577 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 855771168 (ad 268502067 (y39 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (ad 268502067 (y52 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y58 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (ad 268502067 (y53 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 268504272 (y40 (m + 2) (by omega) hQ))) (c2 (ad 537081888 (ad 855646338 (y41 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (ad 268502067 (y51 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (y56 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 537081888 (y53 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y61 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 16784577 (ad 537081888 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 33562803 (ad 855771168 (y39 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 537081888 (y39 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y57 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 537081888 (y31 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 537081888 (y52 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 855771168 (y30 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 537081888 (y54 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 855646338 (ad 537081888 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 268502067 (ad 855771168 (y13 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 537081888 (y51 (m + 2) (by omega) hQ))) (c2 (ad 537081888 (ad 33562803 (ad 268504272 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 268502067 (ad 16986177 (ad 855771168 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 33562803 (ad 855771168 (y52 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (ad 33562803 (y51 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (ad 33562803 (y53 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))))))))))) y63_c
theorem y59_b : SubRefuteFrom 855850227 (268502067 :: 16784577 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y59_c : cvC yA 855850227 (268502067 :: 16784577 :: yS) [(1025 :: 268502067 :: 16784577 :: yS, [(1025,0)]), (285285619 :: 268502067 :: 16784577 :: yS, [(285285619,0)]), (537081888 :: 268502067 :: 16784577 :: yS, [(537081888,0),(855646338,3)]), (855771168 :: 268502067 :: 16784577 :: yS, [(855771168,0)]), (268502067 :: 16784577 :: 1 :: yS, [(1,0)]), (268502067 :: 16784577 :: 2 :: yS, [(2,0),(4096,8)]), (33562803 :: 855771168 :: 2 :: yS, [(16,1),(64,15)]), (33562803 :: 855771168 :: 1 :: yS, [(32,1),(16777216,15)]), (268504272 :: 33562803 :: 1 :: yS, [(128,2),(65536,10)]), (855646338 :: 268502067 :: 2 :: yS, [(1024,6)]), (855646338 :: 268502067 :: 1 :: yS, [(2048,6),(268435456,13)]), (16784577 :: 268502067 :: 3315 :: yS, [(3315,0),(285283409,8)]), (537081888 :: 855646338 :: 1 :: yS, [(8192,5)]), (16986177 :: 268504272 :: 2 :: yS, [(131072,4),(33554432,12)]), (268504272 :: 16986177 :: 208947 :: yS, [(208947,4),(50344131,12)]), (855646338 :: 268502067 :: 3315 :: yS, [(212160,6),(302064786,13)]), (268502067 :: 16784577 :: 212211 :: yS, [(212211,0),(318846163,8)]), (268502067 :: 16784577 :: 16781427 :: yS, [(16781427,0)]), (268502067 :: 16784627 :: 16784577 :: yS, [(16784627,0),(285283443,8)]), (268502067 :: 16986177 :: 16784577 :: yS, [(16986177,0),(33562803,8)]), (268502067 :: 16989377 :: 16784577 :: yS, [(16989377,0),(302064819,8)]), (268504272 :: 16986177 :: 16781427 :: yS, [(33565890,12),(268645392,4)]), (855646338 :: 537081888 :: 16781427 :: yS, [(33763458,5)]), (268502067 :: 50347203 :: 16784577 :: yS, [(50347203,0),(268645427,8)]), (268504272 :: 16986177 :: 16784577 :: yS, [(268504272,4)]), (537081888 :: 16989377 :: 16784577 :: yS, [(268504307,3),(285285585,14)]), (16784577 :: 537081888 :: 2 :: yS, [(536870912,3)]), (855771168 :: 16986177 :: 16781427 :: yS, [(537004083,9),(855642177,7)]), (537081888 :: 16784577 :: 16781427 :: yS, [(537005280,14),(855704592,3)]), (537081888 :: 16784577 :: 3315 :: yS, [(553785441,14),(855638067,3)]), (537081888 :: 16784627 :: 16784577 :: yS, [(553786593,14),(855704627,3)]), (855771168 :: 16986177 :: 3315 :: yS, [(570566818,9),(855846912,7)]), (537081888 :: 839065650 :: 16784577 :: yS, [(587348160,3),(839065650,14)]), (855646338 :: 537081888 :: 212211 :: yS, [(587348195,11),(855846963,5)]), (855771168 :: 16986177 :: 208947 :: yS, [(805506096,9),(855641280,7)]), (537081888 :: 50347203 :: 16784577 :: yS, [(805506099,3),(855645377,14)]), (33562803 :: 268504272 :: 212211 :: yS, [(822287473,10),(855641331,2)]), (16986177 :: 855771168 :: 212211 :: yS, [(839068850,9),(855850176,7)])] = true := by decide +kernel
theorem y59 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (268502067 :: 16784577 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y59_b
  | m + 1, hm, hQ => cv (ad 268502067 (ad 16784577 hQ)) (c2 (y60 m (by omega) hQ) (c2 (y61 m (by omega) hQ) (c2 (y62 m (by omega) hQ) (c2 (y63 m (by omega) hQ) (c2 (ad 268502067 (ad 16784577 (y1 (m + 2) (by omega) hQ))) (c2 (ad 268502067 (ad 16784577 (y0 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 855771168 (y0 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 855771168 (y1 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 33562803 (y1 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 268502067 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 268502067 (y1 (m + 2) (by omega) hQ))) (c2 (ad 16784577 (y30 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (ad 855646338 (y1 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 268504272 (y0 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (y13 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y30 (m + 1) (by omega) hQ)) (c2 (ad 268502067 (ad 16784577 (y2 (m + 2) (by omega) hQ))) (c2 (ad 268502067 (y39 (m + 1) (by omega) hQ)) (c2 (ad 268502067 (y52 (m + 1) (by omega) hQ)) (c2 (y58 m (by omega) hQ) (c2 (ad 268502067 (y53 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y40 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y42 (m + 1) (by omega) hQ)) (c2 (ad 268502067 (y51 (m + 1) (by omega) hQ)) (c2 (y56 m (by omega) hQ) (c2 (ad 537081888 (y53 (m + 1) (by omega) hQ)) (c2 (ad 16784577 (ad 537081888 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y40 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y39 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y31 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y52 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y32 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y54 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (ad 537081888 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y13 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y51 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 268504272 (y2 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 855771168 (y2 (m + 2) (by omega) hQ))) c0)))))))))))))))))))))))))))))))))))))) y59_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y67_s : yR [855653571,855646338,16784577] 7 [855653571,63,258048,17452565520,34905131040] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,5),(587348195,5),(822287473,6),(839068850,6),(855641331,5),(855846963,6),(855850176,5)]
theorem y67 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (855653571 :: 855646338 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 34905131040 (ad 855653571 (ad 855646338 (ad 16784577 (sdn yx11 hm)))) (om 17452565520 (ad 855653571 (ad 855646338 (ad 16784577 (sdn yx10 hm)))) (om 258048 (ad 855653571 (ad 855646338 (ad 16784577 (sdn yx2 hm)))) (om 63 (ad 855653571 (ad 855646338 (ad 16784577 (sdn yx0 hm)))) (om 855653571 (ad 855646338 (ad 16784577 hQ)) (rfm y67_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y68_s : yR [16777344,855646338,16784577] 7 [16777344,63,258048,17452565520,34905131040] := gs (yL) [(79059,4),(203889,5),(212211,6),(318846163,5),(587348195,5),(822287473,6),(839068850,6),(855641331,5),(855846963,6),(855850176,5)]
theorem y68 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (16777344 :: 855646338 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 34905131040 (ad 16777344 (ad 855646338 (ad 16784577 (sdn yx11 hm)))) (om 17452565520 (ad 16777344 (ad 855646338 (ad 16784577 (sdn yx10 hm)))) (om 258048 (ad 16777344 (ad 855646338 (ad 16784577 (sdn yx2 hm)))) (om 63 (ad 16777344 (ad 855646338 (ad 16784577 (sdn yx0 hm)))) (om 16777344 (ad 855646338 (ad 16784577 hQ)) (rfm y68_s (by omega)))))))
theorem y66_b : SubRefuteFrom 855850227 (855646338 :: 16784577 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y66_c : cvC yA 855850227 (855646338 :: 16784577 :: yS) [(855653571 :: 855646338 :: 16784577 :: yS, [(855653571,0)]), (16777344 :: 855646338 :: 16784577 :: yS, [(16777344,0)]), (855646338 :: 16784577 :: 1 :: yS, [(1,0),(2048,14),(8192,5),(268435456,13)]), (855646338 :: 16784577 :: 2 :: yS, [(2,0),(1024,13),(4096,5),(536870912,14)]), (268504272 :: 855771168 :: 2 :: yS, [(16,1),(131072,4)]), (268504272 :: 855771168 :: 1 :: yS, [(32,1),(65536,4)]), (16986177 :: 33562803 :: 2 :: yS, [(64,2),(33554432,7)]), (16986177 :: 33562803 :: 1 :: yS, [(128,2),(16777216,7)]), (855646338 :: 16784577 :: 3315 :: yS, [(3315,0),(302064786,13),(553785441,14),(855846912,5)]), (855646338 :: 839065650 :: 16784577 :: yS, [(203889,5),(839065650,0)]), (855646338 :: 16784577 :: 208947 :: yS, [(208947,0),(805506096,13)]), (537081888 :: 268502067 :: 3315 :: yS, [(212160,6),(285283409,8),(570566818,11),(855638067,3)]), (855646338 :: 16784577 :: 212211 :: yS, [(212211,0),(822287473,14),(839068850,13),(855846963,5)]), (855646338 :: 16784577 :: 16781427 :: yS, [(16781427,0),(33763458,5),(537005280,14),(855704592,13)]), (855646338 :: 16784627 :: 16784577 :: yS, [(16784627,0),(553786593,14),(855712914,13),(855847042,5)]), (33562803 :: 16986177 :: 16784577 :: yS, [(16986177,7),(33562803,2),(268504272,12),(855771168,15)]), (855646338 :: 16989377 :: 16784577 :: yS, [(16989377,0),(285285585,14),(855646387,5),(855779490,13)]), (33562803 :: 16986177 :: 16781427 :: yS, [(33565890,2),(855642177,7)]), (33562803 :: 16986177 :: 208947 :: yS, [(50344131,12),(855641280,2)]), (855646338 :: 50347203 :: 16784577 :: yS, [(50347203,0),(855645377,14),(855649474,13),(855650499,5)]), (537081888 :: 268502067 :: 16784577 :: yS, [(268502067,3),(537081888,6)]), (855771168 :: 268504272 :: 16781427 :: yS, [(268645392,4),(537004083,1)]), (537081888 :: 268502067 :: 212211 :: yS, [(318846163,8),(587348195,11),(855641331,3),(855850176,6)])] = true := by decide +kernel
theorem y66 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (855646338 :: 16784577 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y66_b
  | m + 1, hm, hQ => cv (ad 855646338 (ad 16784577 hQ)) (c2 (y67 m (by omega) hQ) (c2 (y68 m (by omega) hQ) (c2 (ad 855646338 (ad 16784577 (y1 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (ad 16784577 (y0 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 855771168 (y0 (m + 2) (by omega) hQ))) (c2 (ad 268504272 (ad 855771168 (y1 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 33562803 (y0 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 33562803 (y1 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (y31 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y54 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y14 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (y30 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (ad 16784577 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (y39 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y52 (m + 1) (by omega) hQ)) (c2 (y57 m (by omega) hQ) (c2 (ad 855646338 (y53 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y40 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y13 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y51 (m + 1) (by omega) hQ)) (c2 (y62 m (by omega) hQ) (c2 (ad 855771168 (y41 (m + 1) (by omega) hQ)) (c2 (ad 537081888 (ad 268502067 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))) y66_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y70_s : yR [50347251,33562803,16784577] 7 [50347251,258048,17452565520,34905131040,1056964608] := gs (yL) [(79059,3),(203889,4),(212211,5),(318846163,5),(587348195,5),(822287473,6),(839068850,6),(855641331,5),(855846963,6),(855850176,6)]
theorem y70 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (50347251 :: 33562803 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 50347251 (ad 33562803 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 50347251 (ad 33562803 (ad 16784577 (sdn yx11 hm)))) (om 17452565520 (ad 50347251 (ad 33562803 (ad 16784577 (sdn yx10 hm)))) (om 258048 (ad 50347251 (ad 33562803 (ad 16784577 (sdn yx2 hm)))) (om 50347251 (ad 33562803 (ad 16784577 hQ)) (rfm y70_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y71_s : yR [129,33562803,16784577] 7 [129,258048,17452565520,34905131040,1056964608] := gs (yL) [(79059,3),(203889,4),(212211,5),(318846163,5),(587348195,5),(822287473,6),(839068850,6),(855641331,5),(855846963,6),(855850176,6)]
theorem y71 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 855850227 (129 :: 33562803 :: 16784577 :: yS) m := subRefuteFrom_of_rootFree (om 1056964608 (ad 129 (ad 33562803 (ad 16784577 (sdn yx4 hm)))) (om 34905131040 (ad 129 (ad 33562803 (ad 16784577 (sdn yx11 hm)))) (om 17452565520 (ad 129 (ad 33562803 (ad 16784577 (sdn yx10 hm)))) (om 258048 (ad 129 (ad 33562803 (ad 16784577 (sdn yx2 hm)))) (om 129 (ad 33562803 (ad 16784577 hQ)) (rfm y71_s (by omega)))))))
theorem y69_b : SubRefuteFrom 855850227 (33562803 :: 16784577 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y69_c : cvC yA 855850227 (33562803 :: 16784577 :: yS) [(50347251 :: 33562803 :: 16784577 :: yS, [(50347251,0)]), (129 :: 33562803 :: 16784577 :: yS, [(129,0)]), (33562803 :: 16784577 :: 1 :: yS, [(1,0),(128,2)]), (33562803 :: 16784577 :: 2 :: yS, [(2,0),(64,2)]), (268502067 :: 855771168 :: 2 :: yS, [(16,1),(1024,6)]), (268502067 :: 855771168 :: 1 :: yS, [(32,1),(2048,6)]), (33562803 :: 16784577 :: 3315 :: yS, [(3315,0)]), (16986177 :: 855646338 :: 2 :: yS, [(4096,5),(33554432,7)]), (16986177 :: 855646338 :: 1 :: yS, [(8192,5),(16777216,7)]), (537081888 :: 268504272 :: 1 :: yS, [(65536,4),(268435456,3)]), (537081888 :: 268504272 :: 2 :: yS, [(131072,4),(536870912,3)]), (855646338 :: 16986177 :: 208947 :: yS, [(208947,5),(855641280,7)]), (855771168 :: 268502067 :: 3315 :: yS, [(212160,6),(855638067,1)]), (33562803 :: 16784577 :: 212211 :: yS, [(212211,0),(855641331,2)]), (33562803 :: 16784577 :: 16781427 :: yS, [(16781427,0),(33565890,2)]), (33562803 :: 16784627 :: 16784577 :: yS, [(16784627,0),(33565939,2)]), (33562803 :: 16986177 :: 16784577 :: yS, [(16986177,0),(855646338,2)]), (33562803 :: 16989377 :: 16784577 :: yS, [(16989377,0),(855646387,2)]), (855646338 :: 16986177 :: 16781427 :: yS, [(33763458,5),(855642177,7)]), (855771168 :: 50347203 :: 16784577 :: yS, [(33763507,9),(855645377,14)]), (268502067 :: 16986177 :: 208947 :: yS, [(50344131,8)]), (33562803 :: 50347203 :: 16784577 :: yS, [(50344179,2),(50347203,0)]), (268502067 :: 16986177 :: 16784577 :: yS, [(268502067,8),(268504272,12)]), (537081888 :: 268504272 :: 16781427 :: yS, [(268645392,4),(855704592,3)]), (16986177 :: 268502067 :: 3315 :: yS, [(285283409,8),(302064786,12)]), (855771168 :: 16989377 :: 16784577 :: yS, [(285285585,14),(302064819,9)]), (16986177 :: 268502067 :: 212211 :: yS, [(318846163,8)]), (855771168 :: 16784577 :: 16781427 :: yS, [(537004083,9),(537005280,14)]), (855771168 :: 268502067 :: 16784577 :: yS, [(537081888,6),(855771168,1)]), (855771168 :: 16784577 :: 3315 :: yS, [(553785441,14),(570566818,9)]), (855771168 :: 16784627 :: 16784577 :: yS, [(553786593,14),(570566835,9)]), (33562803 :: 537081888 :: 212211 :: yS, [(587348195,11)]), (855771168 :: 16784577 :: 208947 :: yS, [(805506096,9)]), (33562803 :: 839065650 :: 16784577 :: yS, [(822287424,2),(839065650,0)]), (855646338 :: 268504272 :: 212211 :: yS, [(822287473,10),(839068850,13)]), (855646338 :: 16986177 :: 3315 :: yS, [(855846912,5)]), (268502067 :: 855771168 :: 212211 :: yS, [(855846963,1),(855850176,6)])] = true := by decide +kernel
theorem y69 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 855850227 (33562803 :: 16784577 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y69_b
  | m + 1, hm, hQ => cv (ad 33562803 (ad 16784577 hQ)) (c2 (y70 m (by omega) hQ) (c2 (y71 m (by omega) hQ) (c2 (ad 33562803 (ad 16784577 (y1 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (ad 16784577 (y0 (m + 2) (by omega) hQ))) (c2 (ad 268502067 (ad 855771168 (y0 (m + 2) (by omega) hQ))) (c2 (ad 268502067 (ad 855771168 (y1 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (y31 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (ad 855646338 (y0 (m + 2) (by omega) hQ))) (c2 (ad 16986177 (ad 855646338 (y1 (m + 2) (by omega) hQ))) (c2 (ad 537081888 (ad 268504272 (y1 (m + 2) (by omega) hQ))) (c2 (ad 537081888 (ad 268504272 (y0 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (y13 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y30 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 16784577 (y2 (m + 2) (by omega) hQ))) (c2 (ad 33562803 (y39 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y52 (m + 1) (by omega) hQ)) (c2 (y57 m (by omega) hQ) (c2 (ad 33562803 (y53 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (y40 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y51 (m + 1) (by omega) hQ)) (c2 (ad 268502067 (y13 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y51 (m + 1) (by omega) hQ)) (c2 (y58 m (by omega) hQ) (c2 (ad 537081888 (y41 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (y30 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y53 (m + 1) (by omega) hQ)) (c2 (ad 16986177 (ad 268502067 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y39 (m + 1) (by omega) hQ)) (c2 (y63 m (by omega) hQ) (c2 (ad 855771168 (y31 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y52 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (ad 537081888 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855771168 (y14 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y54 (m + 1) (by omega) hQ)) (c2 (ad 855646338 (ad 268504272 (y2 (m + 2) (by omega) hQ))) (c2 (ad 855646338 (y32 (m + 1) (by omega) hQ)) (c2 (ad 268502067 (ad 855771168 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))))) y69_c
theorem y50_b : SubRefuteFrom 855850227 (16784577 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y50_c : cvC yA 855850227 (16784577 :: yS) [(50347203 :: 16784577 :: yS, [(50347203,0),(855645377,14)]), (16784627 :: 16784577 :: yS, [(16784627,0),(553786593,14)]), (16989377 :: 16784577 :: yS, [(16989377,0),(285285585,14)]), (839065650 :: 16784577 :: yS, [(839065650,0)]), (16986177 :: 16784577 :: yS, [(16986177,0),(268504272,12)]), (268502067 :: 16784577 :: yS, [(268502067,0),(537081888,6)]), (855646338 :: 16784577 :: yS, [(855646338,0)]), (33562803 :: 16784577 :: yS, [(33562803,0),(855771168,14)]), (16784577 :: 1 :: yS, [(1,0),(2048,14)]), (16784577 :: 2 :: yS, [(2,0),(536870912,14)]), (855771168 :: 2 :: yS, [(16,1),(131072,9)]), (855771168 :: 1 :: yS, [(32,1)]), (33562803 :: 2 :: yS, [(64,2)]), (33562803 :: 1 :: yS, [(128,2),(16777216,15)]), (268502067 :: 2 :: yS, [(1024,6),(4096,8)]), (16784577 :: 3315 :: yS, [(3315,0),(553785441,14)]), (855646338 :: 1 :: yS, [(8192,5),(268435456,13)]), (268504272 :: 1 :: yS, [(65536,4)]), (16784577 :: 208947 :: yS, [(208947,0),(805506096,14)]), (268502067 :: 3315 :: yS, [(212160,6),(285283409,8)]), (16784577 :: 212211 :: yS, [(212211,0),(822287473,14)]), (16784577 :: 16781427 :: yS, [(16781427,0),(537005280,14)]), (16986177 :: 2 :: yS, [(33554432,7)]), (16986177 :: 16781427 :: yS, [(33565890,12),(855642177,7)]), (537081888 :: 16781427 :: yS, [(33763458,11),(855704592,3)]), (16986177 :: 208947 :: yS, [(50344131,12),(855641280,7)]), (268504272 :: 16781427 :: yS, [(268645392,4)]), (16986177 :: 3315 :: yS, [(302064786,12),(855846912,7)]), (268502067 :: 212211 :: yS, [(318846163,8),(855850176,6)]), (855771168 :: 16781427 :: yS, [(537004083,1)]), (537081888 :: 3315 :: yS, [(570566818,11),(855638067,3)]), (537081888 :: 212211 :: yS, [(587348195,11),(855641331,3)]), (855771168 :: 212211 :: yS, [(839068850,9),(855846963,1)])] = true := by decide +kernel
theorem y50 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 855850227 (16784577 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y50_b
  | m + 1, hm, hQ => cv (ad 16784577 hQ) (c2 (y51 m (by omega) hQ) (c2 (y52 m (by omega) hQ) (c2 (y53 m (by omega) hQ) (c2 (y54 m (by omega) hQ) (c2 (y55 m (by omega) hQ) (c2 (y59 m (by omega) hQ) (c2 (y66 m (by omega) hQ) (c2 (y69 m (by omega) hQ) (c2 (ad 16784577 (y1 (m + 1) (by omega) hQ)) (c2 (ad 16784577 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y0 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y1 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y0 (m + 1) (by omega) hQ)) (c2 (ad 33562803 (y1 (m + 1) (by omega) hQ)) (c2 (ad 268502067 (y0 (m + 1) (by omega) hQ)) (c2 (y31 m (by omega) hQ) (c2 (ad 855646338 (y1 (m + 1) (by omega) hQ)) (c2 (ad 268504272 (y1 (m + 1) (by omega) hQ)) (c2 (y14 m (by omega) hQ) (c2 (y30 m (by omega) hQ) (c2 (ad 16784577 (y2 (m + 1) (by omega) hQ)) (c2 (y39 m (by omega) hQ) (c2 (ad 16986177 (y0 (m + 1) (by omega) hQ)) (c2 (y40 m (by omega) hQ) (c2 (y42 m (by omega) hQ) (c2 (y13 m (by omega) hQ) (c2 (y41 m (by omega) hQ) (c2 (y32 m (by omega) hQ) (c2 (ad 268502067 (y2 (m + 1) (by omega) hQ)) (c2 (y45 m (by omega) hQ) (c2 (y33 m (by omega) hQ) (c2 (ad 537081888 (y2 (m + 1) (by omega) hQ)) (c2 (ad 855771168 (y2 (m + 1) (by omega) hQ)) c0))))))))))))))))))))))))))))))))) y50_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y_c : cvC yA 855850227 (yS) [(2 :: yS, [(2,0),(16,1),(64,2),(1024,6),(4096,5),(131072,4),(33554432,7),(536870912,3)]), (1 :: yS, [(1,0),(32,1),(128,2),(2048,6),(8192,5),(65536,4),(16777216,7),(268435456,3)]), (212211 :: yS, [(212211,0),(318846163,8),(587348195,11),(822287473,10),(839068850,9),(855641331,2),(855846963,1),(855850176,6)]), (208947 :: yS, [(208947,0),(50344131,8),(805506096,9),(855641280,2)]), (3315 :: yS, [(3315,0),(212160,4),(285283409,8),(302064786,12),(553785441,14),(570566818,9),(855638067,1),(855846912,5)]), (16781427 :: yS, [(16781427,0),(33565890,2),(33763458,5),(268645392,4),(537004083,1),(537005280,6),(855642177,7),(855704592,3)]), (16784577 :: yS, [(16784577,0),(16986177,7),(33562803,2),(268502067,3),(268504272,4),(537081888,6),(855646338,5),(855771168,1)])] = true := by decide +kernel
theorem y_q : X 855850227 3287 10 := indQ yB fun m hm hQ => cv hQ (c2 (y0 m (by omega) hQ) (c2 (y1 m (by omega) hQ) (c2 (y2 m (by omega) hQ) (c2 (y3 m (by omega) hQ) (c2 (y15 m (by omega) hQ) (c2 (y34 m (by omega) hQ) (c2 (y50 m (by omega) hQ) c0))))))) y_c
def f24 : X 855850227 4095 10 := tP 0 y_q
def f25 : X 25087967255 3983 9 := xx ee
def f26 : X 25087967255 3999 9 := fin (sp 1056964608 f25 (zz (sm f9 ee)))
def f27 : X 55616474355 2014 9 := xx ee
def t49 : X 24702091287 3935 8 := tP 0x1305209611479f822 f9
def t50 : X 25087967255 3919 9 := tP 0x1e06208512015f1921d62942d34d661e66069d71f762823 f27
def f28 : X 25087967255 3935 9 := fin (sp 1056964608 t50 (zz (sm t49 ee)))
def f29 : X 55616683200 2011 9 := xx ee
def f30 : X 55616683200 2015 9 := fin (sp 258048 f29 (zz (sm f20 ee)))
def f31 : X 55616474355 2015 9 := fin (sp 63 f27 (zz (sm f20 ee)))
def t51 : X 19629342720 4063 3 := tP 0x2992df762 f6
def t52 : X 24702091287 4063 7 := tP 0x5208510c15e3564625165a25df61e66276079f822 f3
def t53 : X 25087967255 3807 9 := tP 0x604708a10b18728b31935841c45a4994d851c59a69d71d79f823 f30
def t54 : X 25087967255 3039 9 := tP 0x1805908511a15c1921d32942d669d8238a3 f31
def f32 : X 25087967255 4063 9 := fin (sp 17452565520 t54 (sp 4363141380 t53 (sp 2181570690 f28 (sp 1090785345 f26 (zz (sm t51 (sm t52 ee)))))))
def t55 : X 13958643725 3999 4 := tP 0x210430830d24a04e07e1 f7
def t56 : X 27262976000 3999 4 := tP 0x2105b4a24dc6217227e1862 f7
def f33 : X 31625052189 3999 8 := xx (sm t55 (sm t56 ee))
def f34 : X 20724842496 3999 7 := xx ee
def t57 : X 3272343552 3999 4 := tP 0x18059 f7
def t58 : X 20719861760 3999 4 := tP 0x1f0594a24dc61f722 f7
def t59 : X 25081937943 3999 8 := tP 0x4365b7e1 f33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f35 : X 25087967255 3999 10 := xx (sm f8 (sm t57 (sm t58 (sm f34 (sm f9 (sm t59 ee))))))
def f36 : X 55616683251 3997 11 := xx ee
def t60 : X 55616679987 3999 10 := tP 0x8531235341445651669d823 f35
def f37 : X 55616683251 3999 11 := fin (sp 4032 f36 (zz (sm t60 ee)))
def f38 : X 61069069824 2015 7 := xx ee
def f39 : X 55616679936 2015 7 := xx ee
def t61 : X 52613553216 2015 7 := tP 0x18931b41c45d7a1 f38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f40 : X 55616683200 2015 10 := xx (sm t12 (sm t61 (sm f20 (sm f39 ee))))
def f41 : X 55616683251 2014 11 := xx ee
def f42 : X 55616683251 2015 11 := fin (sp 63 f41 (zz (sm f40 ee)))
def t62 : X 18253680640 4063 3 := tP 0x28c2de41e71e762 f6
def t63 : X 35433482304 4063 3 := tP 0x18a2de71e763 f6
def t64 : X 36507222050 4063 3 := tP 0x4a14b2df71f763 f6
def t65 : X 54761045235 4063 9 := tP 0xd04c0901111501921d32942d631835941a45c4984d951c59a61969c79f8228a3 f32
def t66 : X 55616474355 4063 9 := tP 0x1805909c11d15c1921d32942d669d8228a3 f32
def t67 : X 55616679987 4063 9 := tP 0x8531235341445651669d823 f32
def t68 : X 55616683200 4063 9 := tP 0x704608b10a18728b3123534144564994d851d59c69c71d79f823 f32
def t69 : X 55616683251 3935 11 := tP 0x704610a14b31935841c45d79f f37
def t70 : X 55616683251 3039 11 := tP 0xd04c1111501991d829d2dc79f8a3 f42
abbrev n43_f (k : ℕ) (s : St) : Bool := !noptF 55616683251 3506514081 52110169170 0xfffffffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev n43_L : List St := ((rootsQ 0xfffffffffffffffffffffffffffffffffffffffff (mkInpwF 55616683251 3506514081 [(18253680640,4),(19629342720,4),(35433482304,4),(36507222050,4),(54761045235,10),(55616474355,10),(55616679987,10),(55616683200,10)] (inpA 4063)) (fun l => reqIn 55616683251 [1090785345,2181570690,17452565520,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffff 142971416741920 147439275112935 11 l)).map (fun l => (⟨0, Nat.sub 147439275112935 (sumC l), l⟩ : St)))
abbrev n43_I : List W := [⟨51, 0xfffff4104182083041041, 0xc0300c0300c0300c0300c03014210210a401421, 0xff3fc4004080081040040, 0xc0300c0300c0300c03ff3fc4046080189440460, 4398046515265, 0, 4398046515265⟩, ⟨3264, 0xfffff000002083041060820830, 0x300c0300c0300c0300c0300c2894840040128948, 0xfcff3000000003001020800030, 0x300c0300c0300cfcff30300c0817801020908178, 68719738945, 0, 68719738945⟩, ⟨208896, 0xfffff00000000001060820c10410608, 0xc0300c0300c0300c0300c0305020210890850202, 0xf3fcf00000000000040820400400408, 0xc0300c030f3fcf0c0300c0304040a30480c4040a, 1074008128, 0, 1074008128⟩, ⟨855638016, 0xfffff0000000000000000c1041820820c104, 0x300c0300c0300c0300c0300c006014a1200206014, 0xcff3f0000000000000000810018008008100, 0x300c0cff3f300c0300c0300c00a110b900800a110, 17043457, 0, 17043457⟩, ⟨1090523201, 0x3ff003ff0000000000003ff080c7100863080c7, 0x50140501405014050140501428042108d0128042, 0x3eb003eb0000000000003eb0008500006200085, 0x53eb053eb0501405014053eb2008500856220085, 262208, 0, 262208⟩, ⟨2181046402, 0xffc0000000003ff003ff0000092c2025940092c20, 0x10441104411044110441104410342121300203421, 0xef80000000003be003be000009080004840090800, 0xef84110441107be107be104419180104a40291801, 4097, 0, 4097⟩, ⟨17448371216, 0xffc00ffc0000000000000430808618404308, 0x4290a4290a4290a4290a4290a009084e40e400908, 0xbd400bd40000000000000420000210004200, 0x4290abd50abd50a4290a4290a04a0046216004a00, 266240, 0, 266240⟩, ⟨34896742432, 0xffc00ffc0061010c2021861010, 0xa82a0a82a0a82a0a82a0a82a0d4294800218d4294, 0x57c0057c002100042000021000, 0xa82a0a82a0a82a057ea057ea0b5284420000b5284, 65, 0, 65⟩]
abbrev n43_R : List St := [255].map (rootM 147439275112935 n43_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n43_e : n43_L = n43_R := by decide +kernel
abbrev n43_Y1 : List St := (n43_R).flatMap (kidsL 55616683251 0xfffffffffffffffffffffffffffffffffffffffff 142971416741920 10)
def n43_h2 : (n43_Y1.take 1).all (n43_f 10) = true := by decide +kernel
def n43_h3 : ((n43_Y1.drop 1).take 3).all (n43_f 10) = true := by decide +kernel
def n43_h4 : ((n43_Y1.drop 4).take 4).all (n43_f 10) = true := by decide +kernel
def n43_h5 : ((n43_Y1.drop 8).take 4).all (n43_f 10) = true := by decide +kernel
def n43_h6 : ((n43_Y1.drop 12).take 1).all (n43_f 10) = true := by decide +kernel
def n43_h7 : (n43_Y1.drop 13).all (n43_f 10) = true := by decide +kernel
def n43_h1 : (n43_R).all (n43_f 11) = true := expand_refute 55616683251 3506514081 52110169170 0xfffffffffffffffffffffffffffffffffffffffff 142971416741920 8 (n43_R) (by decide +kernel) (all_first n43_Y1 (n43_f 10) 1 n43_h2 (all_next n43_Y1 (n43_f 10) 1 3 n43_h3 (all_next n43_Y1 (n43_f 10) 4 4 n43_h4 (all_next n43_Y1 (n43_f 10) 8 4 n43_h5 (all_next n43_Y1 (n43_f 10) 12 1 n43_h6 n43_h7)))))
def n43_h0 : (n43_L).all (n43_f 11) = true := all_of_eq n43_e n43_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n43_c : checkNodeS 55616683251 3506514081 52110169170 0xfffffffffffffffffffffffffffffffffffffffff 142971416741920 147439275112935 11 [(18253680640,4),(19629342720,4),(35433482304,4),(36507222050,4),(54761045235,10),(55616474355,10),(55616679987,10),(55616683200,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n43_u : E 55616683251 4063 11 [1090785345,2181570690,17452565520,34905131040] := prove_rootFreeF n43_c (sm t62 (sm t51 (sm t63 (sm t64 (sm t65 (sm t66 (sm t67 (sm t68 ee)))))))) (rootsQ_all n43_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f43 : X 55616683251 4063 11 := fin (sp 34905131040 f42 (sp 17452565520 t70 (sp 2181570690 t69 (sp 1090785345 f37 n43_u))))
def f44 : X 55616683251 4095 11 := fin (sp 67645734912 f43 (zz (sm f24 ee)))
def t71 : X 562298880 2047 3 := tP 0x2922d761c f6
def f45 : X 55629840384 2047 7 := xx (sm t71 ee)
def f46 : X 56922427445 1787 9 := xx ee
def t72 : X 52626395185 2043 8 := tP 0x610714a1871d62a22d031041845949c59d5df61d65c71e7a28a3 f20
def f47 : X 56922427445 2043 9 := fin (sp 4363141380 f46 (zz (sm t72 ee)))
def f48 : X 59056029175 1759 10 := xx ee
def t73 : X 24696157655 3807 9 := tP 0xd04508710515f1911d221429630e3573944124604945205975de7a07e38a3 f47
def f49 : X 59056029175 3807 10 := fin (sp 34905131040 f48 (zz (sm t73 ee)))
def t74 : X 216372 2043 6 := tP 0x8911515621724a2973a1422463597862 f21
def f50 : X 889412981 2043 9 := xx (sm t74 (sm t15 ee))
def f51 : X 59056029175 1787 10 := xx ee
def t75 : X 57982283190 3835 9 := tP 0x704709f10714d18a1ca2222d03223623a041f46061f6a3722760823 f50
def t76 : X 59056029175 3771 10 := tP 0x51a31df2202a22de311 f51
def f52 : X 59056029175 3835 10 := fin (sp 1090785345 t76 (zz (sm t75 ee)))
def t77 : X 81940 3839 3 := tP 0x8a10b28b39c41d71d f6
def t78 : X 91542 3839 6 := tP 0x4608b10c18c1d121828c35c39d411458 f5
def t79 : X 23622410262 3839 6 := tP 0x4608a10b18b28b32236239141f46061f722760822 f5
def t80 : X 41875933671 3839 7 := tP 0x120530961571981d921c2dd49359761971d79f8228a3 f45
def t81 : X 59056029175 3837 10 := tP 0x51a31df2202a22de311 f49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f53 : X 59056029175 3839 10 := fin (sp 67645734912 f49 (sp 258048 f52 (sp 4032 t81 (zz (sm t77 (sm t78 (sm t79 (sm t80 ee))))))))
def f54 : X 23991508992 3839 4 := xx ee
def f55 : X 34368129024 4063 0 := xx ee
def t82 : X 6815744 3583 0 := tP 0x2d35575a35e3 f55
def t83 : X 419430400 3583 0 := tP 0x2d85dc6dc723 f55
def t84 : X 443025024 3583 4 := tP 0x1cd24e2903563954134da55f5a065a69f6e27207e0822 f54
def f56 : X 460064448 3583 6 := xx (sm t82 (sm t83 (sm t84 ee)))
def f57 : X 3072 2047 0 := xx ee
def t85 : X 2560 2047 0 := tP 0x24a f57
def t86 : X 204800 2047 0 := tP 0x2cd417463 f55
def t87 : X 45097156608 2047 0 := tP 0x2df5e1 f55
def t88 : X 42949675520 2047 3 := tP 0x24a721763 f6
def t89 : X 28353496704 4095 5 := tP 0x5b09c1191db25c2994e152259f65c69c6e17217e2862 f0
def t90 : X 28353601536 4095 5 := tP 0x19b1dc29935b3dc41949c4d959b6216626dc71f7e2862 f1
def t91 : X 54526156800 2047 4 := tP 0x39169d823 f54
def t92 : X 63250341888 2047 6 := tP 0x19b1dc25d29935b3dc41d45949c4dd55959b6216626e371f75f8628a3 f56
def f58 : X 63250345600 2047 8 := xx (sm t85 (sm f57 (sm t86 (sm t87 (sm t23 (sm f6 (sm t88 (sm t89 (sm t90 (sm t91 (sm t92 ee)))))))))))
def f59 : X 63250341888 2015 7 := xx ee
def t93 : X 26172456960 3567 3 := tP 0x5625e16e27218a3 f19
def t94 : X 28353496704 3567 6 := tP 0x1d525629756259f5e165d6e172275f7e38628a3 f18
def t95 : X 460064448 3567 7 := tP 0x18d1cf2502913563d241345549d4df5615a26236616e271d75f8638a3 f59
def f60 : X 29451093696 3567 9 := xx (sm t93 (sm t94 (sm t95 ee)))
def f61 : X 64340868800 1519 10 := xx ee
def t96 : X 29451091995 3575 9 := tP 0x60470c910a1874994d855b59c79f f60
def t97 : X 33814216735 3319 10 := tP 0x60470890ca10b18724a28b3193583db41c45a4994d851b55c59a69d6dc71d79f823 f61
def f62 : X 33814216735 3575 10 := fin (sp 4363141380 t97 (zz (sm t96 ee)))
def f63 : X 58888031670 1759 9 := xx ee
def t98 : X 30534533148 3567 7 := tP 0x890ca10b2622a02e169d6e17227608238628a3 f38
def t99 : X 32723435550 3559 9 := tP 0x6209c0c51561df2192a22d34df51956259f6606dd7607e18638a3 f63
def t100 : X 32723435550 3439 9 := tP 0x620a10c512015f1d62152942d34d651566069f6dd7217627e18228638a3 f63
def f64 : X 32723435550 3567 9 := fin (sp 16515072 t99 (sp 2181570690 t100 (zz (sm t98 ee))))
def f65 : X 33814216735 3503 10 := xx ee
def f66 : X 33814216735 3567 10 := fin (sp 1090785345 f65 (zz (sm f64 ee)))
def f67 : X 53435636800 2015 8 := xx (sm t61 ee)
def f68 : X 63250341946 1519 9 := xx ee
def t101 : X 54526156850 2031 8 := tP 0x4610a14b18a32236241f46361f65f7227637a27e2 f67
def f69 : X 63250341946 2031 9 := fin (sp 8726282760 f68 (zz (sm t101 ee)))
def f70 : X 64340627195 3503 10 := xx ee
def t102 : X 63250108090 3567 9 := tP 0x4a0c412215c1cd24f2902d13d041f45965f6e27217628a3 f69
def f71 : X 64340627195 3567 10 := fin (sp 1090785345 f70 (zz (sm t102 ee)))
def t103 : X 25776095232 3551 3 := tP 0x4957a1 f8
def t104 : X 26172456960 3551 3 := tP 0x49b59c7a1 f8
def f72 : X 27269529625 3551 8 := xx (sm t103 (sm t104 ee))
def f73 : X 31632654365 3295 9 := xx ee
def f74 : X 31632654365 3551 9 := fin (sp 4363141380 f73 (zz (sm f72 ee)))
def f75 : X 33814216735 3423 10 := xx ee
def f76 : X 33814216735 3551 10 := fin (sp 2181570690 f75 (zz (sm f74 ee)))
def t105 : X 25769902080 3583 3 := tP 0x2a22e13e2421721762 f6
def t106 : X 42949675520 3583 3 := tP 0x24a2a32e1721763 f6
def t107 : X 46170901227 3583 7 := tP 0x120530d61571981d925c2dd4a34df59e5e162165f72375e862 f45
def t108 : X 62277267130 3583 8 := tP 0x590db11c15d1df2622a32e135f3e34214626dc71d f58
def t109 : X 63351013115 3582 10 := tP 0xd04c0900cf1111501921d32542952d63183593da41b45c4984d951c55a59b6196dc79f8228a3 f62
def t110 : X 63351013115 3581 10 := tP 0xd04c0900cf1111501921d32542952d63183593da41b45c4984d951c55a59b6196dc79f8228a3 f66
def t111 : X 63351013115 3579 10 := tP 0x70460c910a14b3183593db41c45d61979f f71
def t112 : X 63351013115 3551 10 := tP 0xd04c0900cf1111501921d32542952d63183593da41b45c4984d951c55a59b6196dc79f8228a3 f76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f77 : X 63351013115 3583 10 := fin (sp 67645734912 t112 (sp 258048 t111 (sp 4032 t110 (sp 63 t109 (zz (sm t105 (sm t106 (sm t107 (sm t108 ee)))))))))
def t113 : X 195 4093 3 := tP 0xa04b19c1dd28b2dd71d f6
def t114 : X 390 4093 3 := tP 0x4a08b1dc21d2dc f6
def t115 : X 50331840 4093 3 := tP 0x18a1cb29961c65d f6
def t116 : X 301991040 4093 3 := tP 0x1cb29965d f6
def t117 : X 117440967 4093 6 := tP 0xa04b08c1991d021128b2d031a41a65c69d71d f5
def t118 : X 318768339 4093 6 := tP 0xb04c11018c1d12992d131041c45961965d71d f5
def f78 : X 385877463 4093 8 := xx (sm t113 (sm t114 (sm t115 (sm t116 (sm t117 (sm t118 ee))))))
def f79 : X 906194358 1791 9 := xx ee
def t119 : X 391906775 4085 9 := tP 0x505908711915318b1dc20a2992d63583964134524984d651659861d65a f79
def f80 : X 391906775 4093 9 := fin (sp 16515072 t119 (zz (sm f78 ee)))
def f81 : X 55616679936 2047 6 := xx ee
def f82 : X 511180830 3583 5 := xx ee
def t120 : X 54525955200 4095 5 := tP 0x5d09c1191dd29c2d94d951c59d6636a271f7638a3 f0
def t121 : X 7633661952 3839 4 := tP 0x31035e3a041f61c65f6a071e7a27e2 f54
def t122 : X 385971648 3839 6 := tP 0x20931235339541669b f56
def t123 : X 906194304 3839 6 := tP 0x19d1dc21d25a2992da3523934154564964d561a6dd f56
def t124 : X 25081939392 3839 6 := tP 0x18a2094a24df56059e61c6a26e279f7e0 f56
def t125 : X 25082032128 3839 6 := tP 0x39169d823 f81
def t126 : X 42530245056 3839 6 := tP 0x19d1d820925a2992d94a34de56059f61965d6a36e371d75e7a0823 f56
def t127 : X 654473664 3839 5 := tP 0x5d0980da11919d1d821a2d93133543954564d951d55a59861b65b69b71d f82
def t128 : X 57797512512 3839 5 := tP 0x4a08b0c810618a20b28b4dc51d55a59861c6626a36e071e7a3823 f82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f83 : X 59978776000 3839 9 := xx (sm t120 (sm t121 (sm f54 (sm t122 (sm t123 (sm t124 (sm t125 (sm t126 (sm t127 (sm t128 ee))))))))))
def f84 : X 24702092759 4093 8 := xx (sm t113 (sm t114 ee))
def t129 : X 25769902080 3551 3 := tP 0x3d24167a1 f8
def t130 : X 42949673000 3551 3 := tP 0xd21567a18a3 f8
def t131 : X 42960158720 3551 3 := tP 0x4955977a18a3 f8
def t132 : X 60144222264 3551 7 := tP 0xc610a14b1a22a32e13234214625635a15e2621722763 f10
def t133 : X 60144451584 3551 7 := tP 0x1a32a22e13113e34635625a15e36237217628638a3 f10
def t134 : X 61083746304 3551 7 := tP 0x1a32a22e131d41c45b5635a25e16216dd7227638628a3 f10
def t135 : X 27263078400 3551 6 := tP 0x3133d54164d855b59c61979f f13
def t136 : X 27269529600 3551 6 := tP 0x4934d855b59c61979f f13
def t137 : X 44034162729 3551 6 := tP 0x130d615949b5565995dc65b79f8a3 f13
def t138 : X 52626395136 4063 6 := tP 0x18c2922de3114174634a35a35de61e7237628a3 f5
def t139 : X 27263078425 3551 8 := tP 0x3123d5416 f72
def t140 : X 44722028585 3551 8 := tP 0x180db11d15d59771d8a3 f72
def t141 : X 61218226233 3551 8 := tP 0x60c710a14b1a21de2a32e132336242145e4a35625a15de62166371e7627a18638a3 f12
def t142 : X 62174527488 3551 8 := tP 0x1a31de2a22e131d35841c45b4a355e5a25e16216636dd72275e7a1862 f12
def t143 : X 53448278065 4063 7 := tP 0x1311915f5985de762 f45
def t144 : X 62159818809 3551 9 := tP 0x853123d441545651655669d823 f74
def f85 : X 62174761017 3551 11 := xx (sm t129 (sm t103 (sm t104 (sm t130 (sm t131 (sm t132 (sm t133 (sm t134 (sm t135 (sm t136 (sm t137 (sm t138 (sm t139 (sm f72 (sm t140 (sm t141 (sm t142 (sm t143 (sm t144 ee)))))))))))))))))))
def f86 : X 59978776055 1790 12 := xx ee
def t145 : X 25082033623 3838 11 := tP 0x180430850da11915c18f1d121229530f3563973d241145555761e65b69d6e071f7627e1823 f85
def f87 : X 59978776055 3838 12 := fin (sp 34905131040 f86 (zz (sm t145 ee)))
def t146 : X 60129771576 2043 7 := tP 0xc910a14b24a3db41c45d6e2721763 f38
def t147 : X 44034330665 2043 7 := tP 0xd0d015931b3d241e45b49c55d5df65e6dd7217617a27e28628a3 f59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f88 : X 61218459705 2043 10 := xx (sm t14 (sm t146 (sm t72 (sm t147 ee))))
def f89 : X 59978776055 3805 12 := xx ee
def f90 : X 59978776055 3773 12 := xx ee
def t148 : X 906194358 3837 10 := tP 0xd04d0830d910d1471cc20f2922d530e3563973da41945a49a55d5975dd65e6a17227638628a3 f88
def f91 : X 59978776055 3837 12 := fin (sp 67645734912 f89 (sp 1090785345 f90 (zz (sm t148 ee))))
def t149 : X 42949673000 2015 3 := tP 0xd5157 f19
def t150 : X 47256174636 2015 6 := tP 0x890ca14b2552942d7516556822 f21
def t151 : X 60144222264 2015 6 := tP 0xc910a14b f21
def f92 : X 64440238140 2015 8 := xx (sm t149 (sm f19 (sm t150 (sm t151 ee))))
def t152 : X 553650240 2031 3 := tP 0x1952d7621763 f19
def t153 : X 805309440 2031 3 := tP 0x2952d7721763 f19
def t154 : X 587348160 2031 6 := tP 0x1951d62d731b35c4616226637618628a3 f18
def t155 : X 54525955200 2031 6 := tP 0x1d52962d755665b6e271f7637e1 f18
def t156 : X 53435636800 2031 8 := tP 0x900ca12215c1902e231c41445551c55c59e5d861e71e7607a18218628a3 f92
def t157 : X 55616679936 2031 7 := tP 0x35061e66271f763 f39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f93 : X 55616683200 2031 10 := xx (sm t152 (sm t153 (sm t154 (sm t155 (sm t156 (sm t157 ee))))))
def f94 : X 62174761017 3571 11 := xx ee
def t158 : X 62174527545 3575 10 := tP 0x60c710a14b1a21de2a32e132336242145e4a35625a15de6216636e371e7627e1 f93
def f95 : X 62174761017 3575 11 := fin (sp 258048 f94 (zz (sm t158 ee)))
def f96 : X 59978776055 1787 12 := xx ee
def t159 : X 25082033623 3835 11 := tP 0x180430850da11915c18f1d121229530f3563973d241145555761e65b69d6e071f7627e1823 f95
def f97 : X 59978776055 3835 12 := fin (sp 34905131040 f96 (zz (sm t159 ee)))
def t160 : X 42949675520 2015 3 := tP 0x2552d7 f19
def t161 : X 60129775104 2015 7 := tP 0x3db41c45d f38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f98 : X 63250345600 2015 10 := xx (sm t160 (sm t161 (sm f38 (sm f59 ee))))
def f99 : X 66537652285 1759 11 := xx ee
def t162 : X 62159588985 3567 10 := tP 0x70cd10f1501911de2622a32e135e45e61965e6e372176279f f98
def t163 : X 64340627195 3439 11 := tP 0x1e0420a10e212315f1921d42552962d751555659761e65a6a26e371f7617e08238638a3 f99
def f100 : X 64340627195 3567 11 := fin (sp 2181570690 t163 (zz (sm t162 ee)))
def f101 : X 59978776055 3819 12 := xx ee
def t164 : X 59978550775 3823 11 := tP 0x1e0630830e012215f1cb20965d69b821 f100
def f102 : X 59978776055 3823 12 := fin (sp 258048 f101 (zz (sm t164 ee)))
def f103 : X 25087968727 3805 11 := xx ee
def t165 : X 25087967255 3807 10 := tP 0x604708a10b18728b31935841c45a4994d851c59a69d71d79f823 f40
def f104 : X 25087968727 3807 11 := fin (sp 4032 f103 (zz (sm t165 ee)))
def f105 : X 59978776055 1759 12 := xx ee
def t166 : X 25082033623 3807 11 := tP 0x312353394416 f104
def f106 : X 59978776055 3807 12 := fin (sp 34905131040 f105 (zz (sm t166 ee)))
def t167 : X 6442450950 3839 3 := tP 0x4a08b71f760 f6
def t168 : X 23991509014 3839 8 := tP 0x1004409c12218e1dc21a2a035041c61c6626a271f7e2 f78
def t169 : X 385971671 3839 9 := tP 0xd08711918e29a312353394416598 f80
def t170 : X 654473703 3839 8 := tP 0x708d1191591881cd20e29a2da31235339445649459861e65f6a07627a0 f84
def t171 : X 889412981 3839 8 := tP 0x1c04409010a14a19a1d020e28e2d031239341445649d51661e69f7207627e0822 f84
def t172 : X 59978550775 3839 10 := tP 0xb0460830c810a1471a31de2092602a22df31d3583da41c45961d65d821 f77
abbrev n107_f (k : ℕ) (s : St) : Bool := !noptF 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n107_L : List St := ((rootsQ 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 59978776055 3506514085 [(81940,4),(6442450950,4),(23991509014,9),(42530245056,7),(385971671,10),(654473703,9),(889412981,9),(59056029175,11),(59978550775,11),(59978776000,10)] (inpA 3839)) (fun l => reqIn 59978776055 [63,4032,258048,1056964608,67645734912] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 621925802431625768 12 l)).map (fun l => (⟨0, Nat.sub 621925802431625768 (sumC l), l⟩ : St)))
abbrev n107_I : List W := [⟨55, 0x3ffffffffff8490124248490921, 0x3000c003000c003000c003000c003000c003a5da100000000829, 0x3ffcfff3ffc0000024248490100, 0x3000c003000c003000c003000fffcfff3ffc214a024248490108, 18014398509744128, 0, 18014398509744128⟩, ⟨3520, 0x3ffffffc00000000001202480901202404, 0x1c007001c007001c007001c007001c007001c5a00400001402756, 0x3fe3ff8c00000000000002080900200000, 0x1c007001c007001c0073fe3ff8c01c007001c4802080900600352, 4161, 0, 4161⟩, ⟨225280, 0x3ffffffc000000000000000004049012024048090, 0xe003800e003800e003800e003800e003800e000000022242f9080, 0x3f1ffc7c000000000000000004049010000000010, 0xe003800e00383f1ffc7c0e003800e003800e040490102002b1010, 281474976972864, 0, 281474976972864⟩, ⟨922746880, 0x3ffffffc0000000000000000000000000920240480901202, 0x7001c007001c007001c007001c007001c007000000250dc8904000, 0x38ffe3fc0000000000000000000000000920000000001202, 0x7001c038ffe3fc7001c007001c007001c007000920010948005202, 4398046511169, 0, 4398046511169⟩, ⟨59055800320, 0x3ffffffc00000000000000000000000000000002004809012024048, 0x3800e003800e003800e003800e003800e00380000258ad012000000, 0x7ff1ffc00000000000000000000000000000002000000000024048, 0x7ff1fff800e003800e003800e003800e00380020210a4000024048, 69809995777, 0, 69809995777⟩, ⟨1090523201, 0xfffc000fffc000000000000000000003fff0c04208610c21843, 0x240090024009002400900240090024009002418004002004290c6, 0xff6c000ff6c000000000000000000003fdb0404208410800801, 0x24ff6c024ff6c024009002400900240093fdb1404608410808885, 4161, 0, 4161⟩, ⟨2181046402, 0x3fff00000000000000fffc000fffc0000000000304281182304608c, 0x101040410104041010404101040410104041012452110800904009, 0x3efe00000000000000fbf8000fbf800000000001000801023042084, 0x3efe04041010404101fbf8101fbf810104041011410901023942085, 68719476737, 0, 68719476737⟩, ⟨17448371216, 0x3fff0003fff0000000000000000000004129042084108210, 0x101240490124049012404901240490124049012c1a9009001000e30, 0x2fed0002fed0000000000000000000000000042084108000, 0x1012404afed404afed404901240490124049012808004b085108c20, 1074004032, 0, 1074004032⟩, ⟨34896742432, 0x3fff0003fff00000008210484108210420, 0x2480920248092024809202480920248092024800004ac6128210000, 0x1b7f0001b7f00000008210400000000420, 0x2480920248092024809201b7f9201b7f92024808214e42020000420, 16781377, 0, 16781377⟩]
abbrev n107_R : List St := [511].map (rootM 621925802431625768 n107_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n107_e : n107_L = n107_R := by decide +kernel
abbrev n107_Y1 : List St := (n107_R).flatMap (kidsL 59978776055 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 11)
def n107_h2 : (n107_Y1.take 4).all (n107_f 11) = true := by decide +kernel
def n107_h3 : ((n107_Y1.drop 4).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h4 : ((n107_Y1.drop 5).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h5 : ((n107_Y1.drop 6).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h6 : ((n107_Y1.drop 7).take 2).all (n107_f 11) = true := by decide +kernel
def n107_h7 : ((n107_Y1.drop 9).take 3).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y8 : List St := ((n107_Y1.drop 12).take 1).flatMap (kidsL 59978776055 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n107_h9 : (n107_Y8.take 11).all (n107_f 10) = true := by decide +kernel
def n107_h10 : ((n107_Y8.drop 11).take 9).all (n107_f 10) = true := by decide +kernel
def n107_h11 : (n107_Y8.drop 20).all (n107_f 10) = true := by decide +kernel
def n107_h8 : ((n107_Y1.drop 12).take 1).all (n107_f 11) = true := expand_refute 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n107_Y1.drop 12).take 1) (by decide +kernel) (all_first n107_Y8 (n107_f 10) 11 n107_h9 (all_next n107_Y8 (n107_f 10) 11 9 n107_h10 n107_h11))
def n107_h12 : ((n107_Y1.drop 13).take 1).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y13 : List St := ((n107_Y1.drop 14).take 1).flatMap (kidsL 59978776055 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n107_h14 : (n107_Y13.take 6).all (n107_f 10) = true := by decide +kernel
def n107_h15 : ((n107_Y13.drop 6).take 4).all (n107_f 10) = true := by decide +kernel
def n107_h16 : (n107_Y13.drop 10).all (n107_f 10) = true := by decide +kernel
def n107_h13 : ((n107_Y1.drop 14).take 1).all (n107_f 11) = true := expand_refute 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n107_Y1.drop 14).take 1) (by decide +kernel) (all_first n107_Y13 (n107_f 10) 6 n107_h14 (all_next n107_Y13 (n107_f 10) 6 4 n107_h15 n107_h16))
def n107_h17 : ((n107_Y1.drop 15).take 1).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y18 : List St := ((n107_Y1.drop 16).take 1).flatMap (kidsL 59978776055 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n107_h19 : (n107_Y18.take 17).all (n107_f 10) = true := by decide +kernel
def n107_h20 : ((n107_Y18.drop 17).take 1).all (n107_f 10) = true := by decide +kernel
def n107_h21 : ((n107_Y18.drop 18).take 7).all (n107_f 10) = true := by decide +kernel
def n107_h22 : (n107_Y18.drop 25).all (n107_f 10) = true := by decide +kernel
def n107_h18 : ((n107_Y1.drop 16).take 1).all (n107_f 11) = true := expand_refute 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n107_Y1.drop 16).take 1) (by decide +kernel) (all_first n107_Y18 (n107_f 10) 17 n107_h19 (all_next n107_Y18 (n107_f 10) 17 1 n107_h20 (all_next n107_Y18 (n107_f 10) 18 7 n107_h21 n107_h22)))
def n107_h23 : ((n107_Y1.drop 17).take 3).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y24 : List St := ((n107_Y1.drop 20).take 1).flatMap (kidsL 59978776055 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n107_h25 : (n107_Y24.take 11).all (n107_f 10) = true := by decide +kernel
def n107_h26 : ((n107_Y24.drop 11).take 3).all (n107_f 10) = true := by decide +kernel
def n107_h27 : (n107_Y24.drop 14).all (n107_f 10) = true := by decide +kernel
def n107_h24 : ((n107_Y1.drop 20).take 1).all (n107_f 11) = true := expand_refute 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n107_Y1.drop 20).take 1) (by decide +kernel) (all_first n107_Y24 (n107_f 10) 11 n107_h25 (all_next n107_Y24 (n107_f 10) 11 3 n107_h26 n107_h27))
abbrev n107_Y28 : List St := ((n107_Y1.drop 21).take 1).flatMap (kidsL 59978776055 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n107_h29 : (n107_Y28.take 13).all (n107_f 10) = true := by decide +kernel
def n107_h30 : ((n107_Y28.drop 13).take 4).all (n107_f 10) = true := by decide +kernel
def n107_h31 : (n107_Y28.drop 17).all (n107_f 10) = true := by decide +kernel
def n107_h28 : ((n107_Y1.drop 21).take 1).all (n107_f 11) = true := expand_refute 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n107_Y1.drop 21).take 1) (by decide +kernel) (all_first n107_Y28 (n107_f 10) 13 n107_h29 (all_next n107_Y28 (n107_f 10) 13 4 n107_h30 n107_h31))
def n107_h32 : ((n107_Y1.drop 22).take 6).all (n107_f 11) = true := by decide +kernel
def n107_h33 : ((n107_Y1.drop 28).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h34 : ((n107_Y1.drop 29).take 3).all (n107_f 11) = true := by decide +kernel
def n107_h35 : ((n107_Y1.drop 32).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h36 : (n107_Y1.drop 33).all (n107_f 11) = true := by decide +kernel
def n107_h1 : (n107_R).all (n107_f 12) = true := expand_refute 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9 (n107_R) (by decide +kernel) (all_first n107_Y1 (n107_f 11) 4 n107_h2 (all_next n107_Y1 (n107_f 11) 4 1 n107_h3 (all_next n107_Y1 (n107_f 11) 5 1 n107_h4 (all_next n107_Y1 (n107_f 11) 6 1 n107_h5 (all_next n107_Y1 (n107_f 11) 7 2 n107_h6 (all_next n107_Y1 (n107_f 11) 9 3 n107_h7 (all_next n107_Y1 (n107_f 11) 12 1 n107_h8 (all_next n107_Y1 (n107_f 11) 13 1 n107_h12 (all_next n107_Y1 (n107_f 11) 14 1 n107_h13 (all_next n107_Y1 (n107_f 11) 15 1 n107_h17 (all_next n107_Y1 (n107_f 11) 16 1 n107_h18 (all_next n107_Y1 (n107_f 11) 17 3 n107_h23 (all_next n107_Y1 (n107_f 11) 20 1 n107_h24 (all_next n107_Y1 (n107_f 11) 21 1 n107_h28 (all_next n107_Y1 (n107_f 11) 22 6 n107_h32 (all_next n107_Y1 (n107_f 11) 28 1 n107_h33 (all_next n107_Y1 (n107_f 11) 29 3 n107_h34 (all_next n107_Y1 (n107_f 11) 32 1 n107_h35 n107_h36))))))))))))))))))
def n107_h0 : (n107_L).all (n107_f 12) = true := all_of_eq n107_e n107_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n107_c : checkNodeS 59978776055 3506514085 56472261970 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 621925802431625768 12 [(81940,4),(6442450950,4),(23991509014,9),(42530245056,7),(385971671,10),(654473703,9),(889412981,9),(59056029175,11),(59978550775,11),(59978776000,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n107_u : E 59978776055 3839 12 [63,4032,258048,1056964608,67645734912] := prove_rootFreeF n107_c (sm t77 (sm t167 (sm t168 (sm t126 (sm t169 (sm t170 (sm t171 (sm f53 (sm t172 (sm f83 ee)))))))))) (rootsQ_all n107_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f107 : X 59978776055 3839 12 := fin (sp 67645734912 f106 (sp 1056964608 f102 (sp 258048 f97 (sp 4032 f91 (sp 63 f87 n107_u)))))
def f108 : X 59978776055 4095 12 := fin (sp 4363141380 f107 (zz (sm f44 ee)))
def t173 : X 51118080 4079 3 := tP 0x2922d84d861c65d f6
def t174 : X 19629342720 4079 3 := tP 0x2a22dc66271f762 f6
def t175 : X 323749056 4079 6 := tP 0x1cb2922d84d75dc65d f4
def t176 : X 20719862976 4079 6 := tP 0x18a1cb2a22dc4a259e5d861c66271f762 f4
def f109 : X 20724843712 4079 8 := xx (sm t173 (sm t174 (sm t175 (sm t176 ee))))
def f110 : X 55616683200 1903 9 := xx ee
def f111 : X 55616683200 2031 9 := fin (sp 2181570690 f110 (zz (sm t156 ee)))
def t177 : X 20724842515 4087 8 := tP 0x604710a1874994d859c79f f109
def t178 : X 25087967255 3831 9 := tP 0x604708a10b18728b31935841c45a4994d851c59a69d71d79f823 f111
def f112 : X 25087967255 4087 9 := fin (sp 4363141380 t178 (zz (sm t177 ee)))
def f113 : X 33814216735 4087 10 := fin (sp 8726282760 f62 (zz (sm f112 ee)))
def f114 : X 46903767083 2027 10 := xx ee
def t179 : X 46903590955 2031 9 := tP 0x60470c914a1891e125b2954a14df55959f5df6196636dd71f75f79f8638a3 f60
def f115 : X 46903767083 2031 10 := fin (sp 258048 f114 (zz (sm t179 ee)))
def t180 : X 46170901227 2047 8 := tP 0xa0520d31561931e12582982d94df5a16216637237a17e18638a3 f109
def t181 : X 46892497643 2043 10 := tP 0x70460c914b1921d32552d73193583db45d79f f115
def t182 : X 46892497643 2031 10 := tP 0x1921d32552d7 f115
def f116 : X 46892497643 2047 10 := fin (sp 258048 t181 (sp 1056964608 t182 (zz (sm t180 ee))))
def f117 : X 65446871100 1999 9 := xx ee
def f118 : X 65446871100 2015 9 := fin (sp 1056964608 f117 (zz (sm f92 ee)))
def f119 : X 67628433470 3447 10 := xx ee
def t183 : X 65446871100 3575 9 := tP 0x9c0e215651d5636e0 f118
def f120 : X 67628433470 3575 10 := fin (sp 2181570690 f119 (zz (sm t183 ee)))
def f121 : X 25081939415 4028 9 := xx ee
def t184 : X 25081937943 4030 8 := tP 0x1804309c0da11961e65b6a26e071f7e1 f33
def f122 : X 25081939415 4030 9 := fin (sp 4032 f121 (zz (sm t184 ee)))
def t185 : X 63250345600 3965 9 := tP 0x704a08b1091991dc21d25c29b2db35b3dc41945d61f6626a36df72176379f7e2823862 f122
def t186 : X 63250345658 3964 10 := tP 0x4a09c0c41221501dc2532942d53563d741a4604dc51955959f5df65c69b6e272175f7e18218628a3 f119
def f123 : X 63250345658 3965 10 := fin (sp 63 t186 (zz (sm t185 ee)))
def f124 : X 63250345658 3934 10 := xx ee
def t187 : X 63250345600 3935 9 := tP 0x1f0620a11231991dc21b25f29d2e23613e341945b61c65d69f6dc72275f7a1823 f122
def f125 : X 63250345658 3935 10 := fin (sp 63 f124 (zz (sm t187 ee)))
def f126 : X 63250345658 3455 10 := xx ee
def f127 : X 63250345658 2943 10 := xx ee
def t188 : X 640 3967 0 := tP 0x1ca24b28b f57
def t189 : X 19629342720 3967 3 := tP 0x2a22df662762 f6
def t190 : X 36507222050 3967 3 := tP 0x4a14b2a32df71f763 f6
def t191 : X 839068850 3967 7 := tP 0x1005111014d1cc2922d331041761c65d f3
def t192 : X 63250345658 3966 10 := tP 0x4a09c0c41221501dc2532942d53563d741a4604dc51955959f5df65c69b6e272175f7e18218628a3 f120
def t193 : X 63250345658 3963 10 := tP 0x590db11d15c1cd24f2912d08a3 f123
def t194 : X 63250345658 3951 10 := tP 0x510850dd12314b1cb2532942d53563d741a4604d652055959f5d969d72175f823 f120
def t195 : X 63250345658 1919 10 := tP 0x590db11d15c1cd24f2912d08a3 f127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f128 : X 63250345658 3967 10 := fin (sp 34905131040 t195 (sp 17452565520 f127 (sp 8726282760 f126 (sp 67645734912 f125 (sp 1056964608 t194 (sp 258048 t193 (sp 4032 f123 (sp 63 t192 (zz (sm t188 (sm t189 (sm t190 (sm t191 ee)))))))))))))
def t196 : X 18258067456 4063 3 := tP 0x2922de59e71e762 f6
def t197 : X 25776095232 4063 3 := tP 0x2952e15a1721762 f6
def t198 : X 26172456960 4063 3 := tP 0x29b2e1762 f6
def t199 : X 27269529600 4063 6 := tP 0x19529b2e15985de7627a1 f4
def t200 : X 28360310784 4063 6 := tP 0x19b2952e14994db59b5df61c6616e1721762 f4
def f129 : X 29451091968 4063 8 := xx (sm t196 (sm t51 (sm t197 (sm t198 (sm t199 (sm t200 ee))))))
def t201 : X 35442130944 2015 3 := tP 0x4957a1 f19
def f130 : X 46903590912 2015 8 := xx (sm t201 (sm f19 ee))
def f131 : X 64356089856 2015 9 := xx (sm t201 (sm f18 (sm f130 ee)))
def t202 : X 834931825 2047 8 := tP 0x1311515919b29e2df4954d655e59c5e161c65e7627e1 f129
def t203 : X 835132529 2043 9 := tP 0x1311515919b29e2df3214224634954d655e59c5e261c65e7617e2862 f131
def f132 : X 835132529 2047 9 := fin (sp 258048 t203 (zz (sm t202 ee)))
def f133 : X 45812809770 1999 8 := xx ee
def f134 : X 45812809770 2015 8 := fin (sp 1056964608 f133 (zz (sm f15 ee)))
def f135 : X 45812981802 2011 9 := xx ee
def f136 : X 45812981802 2015 9 := fin (sp 258048 f135 (zz (sm f134 ee)))
def f137 : X 46903767040 2011 9 := xx ee
def f138 : X 46903767040 2015 9 := fin (sp 258048 f137 (zz (sm f130 ee)))
def f139 : X 45108338730 2011 8 := xx ee
def f140 : X 45108338730 2015 8 := fin (sp 258048 f139 (zz (sm f15 ee)))
def t204 : X 44722196521 2015 9 := tP 0x10520d515730d3583db45d49361979f f136
def t205 : X 46892494891 2015 9 := tP 0x120530d51573193583db45d49379f f138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f141 : X 46903767083 2015 11 := xx (sm t201 (sm t149 (sm f19 (sm f140 (sm f134 (sm t204 (sm t205 (sm f138 ee))))))))
def f142 : X 68719214655 2999 12 := xx ee
def t206 : X 51266715695 4023 11 := tP 0x506308c0dd15731d3613db4554a34df5215595df61d66069b76179f f141
def f143 : X 68719214655 4023 12 := fin (sp 17452565520 f142 (zz (sm t206 ee)))
def t207 : X 869007411 4087 8 := tP 0x1505b11e15f49e4df55b59b5e161c65d6dd7627a27e1 f129
def t208 : X 55629840384 4087 8 := tP 0x4994dc55d5985dd61f6626e371e763863 f129
def t209 : X 937164855 4087 9 := tP 0x1c04608a1561992992d331a41945449d51a f132
def t210 : X 59070218295 4087 9 := tP 0x1f04608a1061531a22a22d63204224544a34d652061e71f7637a27e0822 f132
def t211 : X 63366234171 4087 9 := tP 0x50460ca1231571a32a22d63224214554a34d656259f5df61f71e7637a17e2862 f132
def t212 : X 64356089856 4087 9 := tP 0x1c12215619d2a32d731b4214554994dc56259f5dc65f6dd71e75f7a37e38638a3 f132
def t213 : X 51266715695 4087 10 := tP 0x50630860dd1571a31df2592d331d3613db45549f4d951955d5e162366069b7607a17e1863 f116
def t214 : X 66537652285 4087 10 := tP 0x1e0630a10e01221634d751565d69b7e3 f113
def t215 : X 67628433470 4087 10 := tP 0x550870db11b1611d32592952df3573dd4214634d951555f5975dd65f6a16e171f7607e08238638a3 f128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f144 : X 68719214655 4087 12 := fin (sp 1090785345 f143 (zz (sm t207 (sm t208 (sm t209 (sm t210 (sm t211 (sm t212 (sm f113 (sm t213 (sm t214 (sm t215 ee))))))))))))
def f145 : X 68719476735 4085 14 := xx ee
def f146 : X 68719476735 4083 14 := xx ee
def f147 : X 68719476735 4087 14 := fin (sp 4032 f145 (sp 258048 f146 (zz (sm f144 ee))))
def f148 : X 55616683200 1919 9 := xx ee
def t216 : X 53435636800 2047 8 := tP 0x1c04a09012219d1cb2112a32dc32346265d6a371e75e7a2 f78
def f149 : X 55616683200 2047 9 := fin (sp 2181570690 f148 (zz (sm t216 ee)))
def t217 : X 390 4094 3 := tP 0x4a08b1dc21d29d f6
def t218 : X 24582 4094 3 := tP 0x4a08b28e35c39d f6
def t219 : X 335544340 4094 3 := tP 0x8a10b29a2da69d f6
def t220 : X 91542 4094 6 := tP 0x4608b10c1881d121828e30e35c39d45d61d f5
def t221 : X 369188886 4094 6 := tP 0x4608a10b19a28e2ce31935939141945a61c65c69d f5
def f150 : X 369190294 4094 8 := xx (sm t217 (sm t218 (sm t219 (sm t220 (sm t221 ee)))))
def t222 : X 62159588928 2047 8 := tP 0x5d08b12319d1dc20a24b2a22e335839d41e61c65b6a36e27217617a1 f150
def t223 : X 62159822400 2043 9 := tP 0x460c910a14b30d3583db41c45d61979f f69
def f151 : X 62159822400 2047 9 := fin (sp 258048 t223 (zz (sm t222 ee)))
def f152 : X 922750455 1919 9 := xx ee
def t224 : X 62277263418 2047 8 := tP 0x510850c51231471d02232a23913e341f46266369f7217e2863 f150
def t225 : X 63351009339 1983 9 := tP 0x1f0630a10e112215e1a31de2212a22df32335e3e142245f61e65f6a1722763 f152
def f153 : X 63351009339 2047 9 := fin (sp 1090785345 t225 (zz (sm t224 ee)))
def f154 : X 66537652224 1783 9 := xx ee
def t226 : X 62174527488 2039 8 := tP 0x1951d62922d731b35c41845d49555662166271e7638a3 f12
def f155 : X 66537652224 2039 9 := fin (sp 4363141380 f154 (zz (sm t226 ee)))
def f156 : X 44722196480 2035 8 := xx ee
def t227 : X 44722028544 2039 7 := tP 0x1952922d731b41845d49562171e7637a1863 f10
def f157 : X 44722196480 2039 8 := fin (sp 258048 f156 (zz (sm t227 ee)))
def t228 : X 199680 2045 3 := tP 0x2922d641e4624a259e f8
def t229 : X 553650240 2045 3 := tP 0x1922d649d59861e762 f8
def t230 : X 35433482304 2045 3 := tP 0x1922d64a359e8a3 f8
def t231 : X 42949675520 2045 3 := tP 0x2522d64a35a17a18a3 f8
def t232 : X 44711451200 2045 8 := tP 0x1922552d7 f157
def t233 : X 55616474304 2045 8 := tP 0x18a32235f41e46361c7a2 f12
def t234 : X 990101184 2045 9 := tP 0x1921d42552962d731a35e3e04214624965155566216636a06e071e7628a3 f155
def t235 : X 63250345600 2045 9 := tP 0x1f0a10e31221df2612a32e23523d441545649951b55d59c61969b6dc71d79f8218628a3 f74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f158 : X 64340868800 2045 11 := xx (sm t228 (sm t229 (sm t230 (sm t231 (sm t232 (sm t233 (sm t234 (sm t235 ee))))))))
def f159 : X 64340865083 1519 11 := xx ee
def t236 : X 55616679987 2031 10 := tP 0x604710a14b18a1ca32235e41f46361f66271e763 f40
def f160 : X 64340865083 2031 11 := fin (sp 8726282760 f159 (zz (sm t236 ee)))
def t237 : X 61069069824 2031 7 := tP 0x24a6e2721763 f38
def f161 : X 64340868800 2031 11 := xx (sm t237 (sm t154 (sm t155 (sm t157 (sm f93 ee)))))
def f162 : X 59978550775 1022 11 := xx ee
def t238 : X 64340868800 1951 11 := tP 0x1f0620a112315e1991dc21b25f29d2d83223613e341e45b61c65d69f6df7a17e18238638a3 f162
def f163 : X 64340868800 2015 11 := fin (sp 1090785345 t238 (zz (sm f98 ee)))
def t239 : X 44711283264 2047 6 := tP 0x18924a31b41845d62171e7637a1863 f5
def t240 : X 64340627136 2047 9 := tP 0x70460c910a14b1873193583db41c45d61979f f153
def t241 : X 64340868800 2043 11 := tP 0x70460c910a14b1873193583db41c45d79f f160
abbrev n164_f (k : ℕ) (s : St) : Bool := !noptF 64340868800 12096448640 52244420160 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n164_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffffff (mkInpwF 64340868800 12096448640 [(199680,4),(553650240,4),(805309440,4),(42949675520,4),(44711283264,7),(63250341888,7),(64340627136,10),(55616683200,10),(62159822400,10),(63250345600,9)] (inpA 2047)) (fun l => reqIn 64340868800 [4032,258048,1056964608,67645734912] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 621925666100509159 11 l)).map (fun l => (⟨0, Nat.sub 621925666100509159 (sumC l), l⟩ : St)))
abbrev n164_I : List W := [⟨3776, 0x3fffff300e038060180701, 0x700e01c0380700e01c03807340c1309041a0609, 0x3fc7f80002008060000100, 0x700e01c0380700e01ffc7f80402108964020108, 1073741824, 0, 1073741824⟩, ⟨241664, 0xfffffc000000e018060180700c0, 0x380700e01c0380700e01c0380840847038042042, 0xf8ff1c000000601000000030080, 0x380700e01c038f8ff1c1c0380641041020032082, 68736520256, 0, 68736520256⟩, ⟨989855744, 0x3fffff000000000000180601c0700c030, 0x1c0380700e01c0380700e01c0019168804300c8b4, 0x31fe3f000000000000000001c04000000, 0x1c03807031fe3f380700e01c00011089c44000884, 262145, 0, 262145⟩, ⟨63350767616, 0x7fffffffc0000000000000000c0701c0380e0380e, 0x600c0180300600c0180300600c222000680e11100, 0x1ff3fe7fc000000000000000000501c010000280e, 0x1ff3fe7ff00600c018030060002521c050001290e, 4161, 0, 4161⟩, ⟨1090523200, 0x1ffc007ff00000000000014050120680a028, 0x90120240480901202404809084013100c042009, 0x1fd8007f6000000000000100400202808020, 0x9013fd804ff601202404809090043020a848021, 18014399583490049, 0, 18014399583490049⟩, ⟨2181046400, 0xffe00000000001ffc007ffa8290a4050541485, 0x40080100200400801002004000016800400000b4, 0xf7e00000000001efc007bfa828024010541401, 0x40f7e10020040081efc207bfa828624010541431, 281474993754177, 0, 281474993754177⟩, ⟨8724185600, 0x7ff00000000000000000000004010040180200802, 0x921242484909212424849092019c04211000ce02, 0x76d00000000000000000000004000000080200000, 0x76d1242484909212424849092418c00209020c600, 4398046515265, 0, 4398046515265⟩, ⟨17448371200, 0x3ff800ffe000000000680a02c09034050, 0x20440881102204408811022047620000c00bb1000, 0x2fd800bf6000000000080a02009004050, 0x204408812fda04bf68110220470a0a02009b85050, 17039424, 0, 17039424⟩]
abbrev n164_R : List St := [255].map (rootM 621925666100509159 n164_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n164_e : n164_L = n164_R := by decide +kernel
abbrev n164_Y1 : List St := (n164_R).flatMap (kidsL 64340868800 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n164_h2 : (n164_Y1.take 9).all (n164_f 10) = true := by decide +kernel
def n164_h3 : ((n164_Y1.drop 9).take 6).all (n164_f 10) = true := by decide +kernel
def n164_h4 : ((n164_Y1.drop 15).take 2).all (n164_f 10) = true := by decide +kernel
def n164_h5 : ((n164_Y1.drop 17).take 7).all (n164_f 10) = true := by decide +kernel
def n164_h6 : ((n164_Y1.drop 24).take 2).all (n164_f 10) = true := by decide +kernel
def n164_h7 : ((n164_Y1.drop 26).take 10).all (n164_f 10) = true := by decide +kernel
def n164_h8 : ((n164_Y1.drop 36).take 12).all (n164_f 10) = true := by decide +kernel
def n164_h9 : (n164_Y1.drop 48).all (n164_f 10) = true := by decide +kernel
def n164_h1 : (n164_R).all (n164_f 11) = true := expand_refute 64340868800 12096448640 52244420160 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 (n164_R) (by decide +kernel) (all_first n164_Y1 (n164_f 10) 9 n164_h2 (all_next n164_Y1 (n164_f 10) 9 6 n164_h3 (all_next n164_Y1 (n164_f 10) 15 2 n164_h4 (all_next n164_Y1 (n164_f 10) 17 7 n164_h5 (all_next n164_Y1 (n164_f 10) 24 2 n164_h6 (all_next n164_Y1 (n164_f 10) 26 10 n164_h7 (all_next n164_Y1 (n164_f 10) 36 12 n164_h8 n164_h9)))))))
def n164_h0 : (n164_L).all (n164_f 11) = true := all_of_eq n164_e n164_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n164_c : checkNodeS 64340868800 12096448640 52244420160 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 621925666100509159 11 [(199680,4),(553650240,4),(805309440,4),(42949675520,4),(44711283264,7),(63250341888,7),(64340627136,10),(55616683200,10),(62159822400,10),(63250345600,9)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n164_u : E 64340868800 2047 11 [4032,258048,1056964608,67645734912] := prove_rootFreeF n164_c (sm t23 (sm t24 (sm f6 (sm t88 (sm t239 (sm t92 (sm t240 (sm f149 (sm f151 (sm f58 ee)))))))))) (rootsQ_all n164_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f164 : X 64340868800 2047 11 := fin (sp 67645734912 f163 (sp 1056964608 f161 (sp 258048 t241 (sp 4032 f158 n164_u))))
def f165 : X 68719214655 1791 12 := xx ee
def t242 : X 66537652285 3583 11 := tP 0x60870c910a14b1a31de2602a22e131d3583da41c45b49d51855a59c5db61b65d69d7a17e3823 f164
def t243 : X 68719214655 3455 12 := tP 0x1e0630a10e012215f4d751565d69b f165
def f166 : X 68719214655 3583 12 := fin (sp 2181570690 t243 (zz (sm t242 ee)))
def f167 : X 64340868859 3563 12 := xx ee
def f168 : X 64340868859 3567 12 := fin (sp 258048 f167 (zz (sm f100 ee)))
def f169 : X 68719476735 3573 14 := xx ee
def f170 : X 68719476735 3325 14 := xx ee
def t244 : X 64340868859 3581 12 := tP 0xd04c0cf1111501991d825b29d2dc79f8a3 f168
def f171 : X 68719476735 3581 14 := fin (sp 16515072 f169 (sp 4363141380 f170 (zz (sm t244 ee))))
def f172 : X 68719476735 3571 14 := xx ee
def f173 : X 68719476735 3323 14 := xx ee
def t245 : X 64340868859 3579 12 := tP 0x70460c910a14b3193583db41c45d79f f168
def f174 : X 68719476735 3579 14 := fin (sp 16515072 f172 (sp 4363141380 f173 (zz (sm t245 ee))))
def f175 : X 68719476735 3583 14 := fin (sp 4032 f171 (sp 258048 f174 (zz (sm f166 ee))))
def f176 : X 68719476735 4095 14 := fin (sp 16515072 f147 (sp 8726282760 f175 (zz (sm f108 ee))))
lemma main_refute : SubRefute CELL_FULL 14 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) f176)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (12109555877 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.or, [4, 11]⟩,
      ⟨GateOp.or, [13, 16]⟩,
      ⟨GateOp.or, [8, 17]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.and, [14, 19]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.or, [20, 21]⟩,
      ⟨GateOp.or, [12, 17]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [22, 24]⟩,
      ⟨GateOp.and, [23, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125410__k15_aux
theorem PEqualNP.Outside.V_meta_125410__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12109555877 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12109555877 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125410__k15_aux.wit, PEqualNP.Outside.V_meta_125410__k15_aux.legal, PEqualNP.Outside.V_meta_125410__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125410__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
