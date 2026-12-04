import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_136026_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section LiveT
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def buildT : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, t, av => buildT k t av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildT k t (insert z av)) ∨
      (1 ≤ t ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildT k (t - 1) (insert z av))
def reachAvT : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, t, av0, av => reachAvT u t av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvT u t (insert z av0) av) ∨
      (1 ≤ t ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvT u (t - 1) (insert z av0) av)
def stepOkT (isUop : Bool) (A : Finset α) (z : α) : Prop :=
  match isUop with
  | false => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true => ∃ a, A = {a} ∧ z ∈ uop a
def liveStepT (s : Finset α) (isUop : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkT bop uop isUop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTraceT : List (Bool × α) → ℕ → Finset α → Prop
  | [], _, s => s = {goal}
  | (false, z) :: zs, t, s => ∃ s', liveStepT bop uop s false z s' ∧ liveTraceT zs t s'
  | (true, z) :: zs, t, s => 1 ≤ t ∧ ∃ s', liveStepT bop uop s true z s' ∧ liveTraceT zs (t - 1) s'
variable {bop uop goal}
theorem buildT_mono_k {k n t : ℕ} {av : Finset α} (h : buildT bop uop goal k t av) (hle : k ≤ n) :
    buildT bop uop goal n t av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem buildT_mono_t {k t1 t2 : ℕ} {av : Finset α} (h : buildT bop uop goal k t1 av) (hle : t1 ≤ t2) :
    buildT bop uop goal k t2 av := by
  induction k generalizing t1 t2 av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem buildT_trim_t {k t : ℕ} {av : Finset α} (h : buildT bop uop goal k t av) :
    buildT bop uop goal k (min t k) av := by
  induction k generalizing t av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (buildT_mono_t (ih skip) (by omega))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, buildT_mono_t (ih tail) (by omega)⟩)
    · have hsub : min (t - 1) k = min t (k + 1) - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)
theorem buildT_subset {k t : ℕ} {av1 av2 : Finset α} (h : buildT bop uop goal k t av1) (hsub : av1 ⊆ av2) :
    buildT bop uop goal k t av2 := by
  induction k generalizing t av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨ht, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAvT_mono_t {u t1 t2 : ℕ} {av0 av : Finset α}
    (h : reachAvT bop uop u t1 av0 av) (hle : t1 ≤ t2) : reachAvT bop uop u t2 av0 av := by
  induction u generalizing t1 t2 av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem reachAvT_subset_right {u t : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvT bop uop u t av0 av1) (hsub : av2 ⊆ av1) : reachAvT bop uop u t av0 av2 := by
  induction u generalizing t av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨ht, a, ha, z, hz, ih tail⟩)
theorem reachAvT_buildT {u m tu tm : ℕ} {av0 av : Finset α}
    (hr : reachAvT bop uop u tu av0 av) (hb : buildT bop uop goal m tm av) :
    buildT bop uop goal (u + m) (tu + tm) av0 := by
  induction u generalizing tu av0 with
  | zero => simpa using buildT_mono_t (buildT_subset hb hr) (Nat.le_add_left tm tu)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · have hsub : tu - 1 + tm = tu + tm - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)
theorem reachAvT_snoc_noop {u t : ℕ} {av0 av : Finset α} (h : reachAvT bop uop u t av0 av) :
    reachAvT bop uop (u + 1) t av0 av := Or.inl h
theorem reachAvT_snoc_bop {u t : ℕ} {av0 av : Finset α} (h : reachAvT bop uop u t av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvT bop uop (u + 1) t av0 (insert z av) := by
  induction u generalizing t av0 with
  | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨ht, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨ht, x, hx, w, hw, ih tail⟩)
theorem reachAvT_snoc_uop {u t : ℕ} {av0 av : Finset α} (h : reachAvT bop uop u t av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvT bop uop (u + 1) (t + 1) av0 (insert z av) := by
  induction u generalizing t av0 with
  | zero => exact Or.inr (Or.inr ⟨Nat.succ_pos t, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨ht, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · have hsub : t - 1 + 1 = t := by omega
      exact Or.inr (Or.inr ⟨by omega, x, hx, w, hw, by simpa [hsub] using ih tail⟩)
theorem liveStepT_reachAvT {u t : ℕ} {av0 s s' : Finset α} {isUop : Bool} {z : α}
    (hr : reachAvT bop uop u t av0 s) (hs : liveStepT bop uop s isUop z s') :
    reachAvT bop uop (u + 1) (t + isUop.toNat) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isUop with
  | false =>
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvT_subset_right (reachAvT_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  | true =>
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvT_subset_right (reachAvT_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem liveTraceT_mono_t {zs : List (Bool × α)} {t1 t2 : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t1 s) (hle : t1 ≤ t2) : liveTraceT bop uop goal zs t2 s := by
  induction zs generalizing t1 t2 s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', hs, htl⟩
      exact ⟨s', hs, ih htl hle⟩
    | true =>
      rcases h with ⟨ht, s', hs, htl⟩
      exact ⟨by omega, s', hs, ih htl (by omega)⟩
theorem compress_traceT {k t : ℕ} {av : Finset α} (h : buildT bop uop goal k t av) :
    ∃ zs : List (Bool × α), zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceT bop uop goal zs t s := by
  induction k generalizing t av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, s1, hs1, htr⟩ := ih tail
      by_cases sub : s1 ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, s1, sub, htr⟩
      · have hzmem : z ∈ s1 := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (hs1 hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ hs1)
        let rest := s1.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hs1 hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨(false, z) :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, s1, hs1, htr⟩ := ih tail
      by_cases sub : s1 ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, s1, sub, liveTraceT_mono_t htr (by omega)⟩
      · have hzmem : z ∈ s1 := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (hs1 hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ hs1)
        let rest := s1.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hs1 hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨(true, z) :: zs, Nat.succ_le_succ hlen, s, hs, ht, insert z rest,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTraceT_to_buildT {zs : List (Bool × α)} {t : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t s) : buildT bop uop goal zs.length t s := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, _, hseq, rfl⟩, htl⟩
      have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildT_subset hb hsub⟩)
    | true =>
      rcases h with ⟨ht, s', ⟨A, rest, ⟨a, rfl, hz⟩, _, hseq, rfl⟩, htl⟩
      have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inr ⟨ht, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildT_subset hb hsub⟩)
theorem liveTraceT_card {zs : List (Bool × α)} {t : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t s) : s.card ≤ zs.length + 1 := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; simp [h]
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, _⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    | true =>
      rcases h with ⟨_, s', ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTraceT_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List (Bool × α)} {t : ℕ} {s : Finset α} (h : liveTraceT bop uop goal zs t s) :
    ∃ w ∈ s, D w := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    | true =>
      rcases h with ⟨_, s', ⟨A, rest, ⟨a, rfl, hz⟩, _, rfl, rfl⟩, htl⟩
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTraceT_mono0 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List (Bool × α)} {s : Finset α} (h : liveTraceT bop uop goal zs 0 s) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    | true =>
      rcases h with ⟨ht, _⟩; omega
theorem liveTraceT_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List (Bool × α)} {t : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, hz⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    | true =>
      rcases h with ⟨_, s', ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end LiveT
section PorT
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPorT (ls : ℕ) (s : Finset ℕ) (isUop : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkT bop uop isUop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePorT : ℕ → List (Bool × ℕ) → ℕ → Finset ℕ → Prop
  | _, [], _, s => s = {goal}
  | ls, (false, z) :: zs, t, s => ∃ s', liveStepPorT bop uop ls s false z s' ∧ livePorT z zs t s'
  | ls, (true, z) :: zs, t, s => 1 ≤ t ∧ ∃ s', liveStepPorT bop uop ls s true z s' ∧ livePorT z zs (t - 1) s'
variable {bop uop goal}
theorem livePorT_to_traceT {ls : ℕ} {zs : List (Bool × ℕ)} {t : ℕ} {s : Finset ℕ}
    (h : livePorT bop uop goal ls zs t s) : liveTraceT bop uop goal zs t s := by
  induction zs generalizing ls t s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
      exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    | true =>
      rcases h with ⟨ht, s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
      exact ⟨ht, s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
theorem livePorT_mono_t {ls : ℕ} {zs : List (Bool × ℕ)} {t1 t2 : ℕ} {s : Finset ℕ}
    (h : livePorT bop uop goal ls zs t1 s) (hle : t1 ≤ t2) : livePorT bop uop goal ls zs t2 s := by
  induction zs generalizing ls t1 t2 s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', hs, htl⟩
      exact ⟨s', hs, ih htl hle⟩
    | true =>
      rcases h with ⟨ht, s', hs, htl⟩
      exact ⟨by omega, s', hs, ih htl (by omega)⟩
theorem livePorT_trim_t {ls : ℕ} {zs : List (Bool × ℕ)} {t : ℕ} {s : Finset ℕ}
    (h : livePorT bop uop goal ls zs t s) : livePorT bop uop goal ls zs (min t zs.length) s := by
  induction zs generalizing ls t s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', hs, htl⟩
      exact ⟨s', hs, livePorT_mono_t (ih htl) (by simp only [List.length_cons]; omega)⟩
    | true =>
      rcases h with ⟨ht, s', hs, htl⟩
      have hsub : min (t - 1) zs.length = min t (zs.length + 1) - 1 := by omega
      exact ⟨by simp only [List.length_cons]; omega, s', hs, by simpa [List.length_cons, hsub] using ih htl⟩
lemma swap_or_shortenT {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStepT bop uop s0 u1 z1 s1) (h2 : liveStepT bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPorT bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStepT bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepT bop uop s0 u2 z2 sm ∧ liveStepT bop uop sm u1 z1 s2) := by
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
def uopCount : List (Bool × ℕ) → ℕ
  | [] => 0
  | (u, _) :: zs => u.toNat + uopCount zs
lemma uopCount_append (p q : List (Bool × ℕ)) : uopCount (p ++ q) = uopCount p + uopCount q := by
  induction p with
  | nil => simp [uopCount]
  | cons a p ih => rcases a with ⟨u, z⟩; simp [uopCount, ih, Nat.add_assoc]
def traceReachT (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) :
    List (Bool × ℕ) → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | (u, z) :: zs, s0, s => ∃ sm, liveStepT bop uop s0 u z sm ∧ traceReachT bop uop zs sm s
lemma traceReachT_append {p q : List (Bool × ℕ)} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReachT bop uop p s0 s1) (h2 : traceReachT bop uop q s1 s2) :
    traceReachT bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons a p ih =>
    rcases a with ⟨u, z⟩
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReachT_to_liveTraceT {p q : List (Bool × ℕ)} {t : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReachT bop uop p s0 s1) (h2 : liveTraceT bop uop goal q t s1) :
    liveTraceT bop uop goal (p ++ q) (uopCount p + t) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; simpa [uopCount] using h2
  | cons a p ih =>
    rcases a with ⟨u, z⟩
    rcases h1 with ⟨sm, hs, htr⟩
    cases u with
    | false =>
      simpa [uopCount] using ⟨sm, hs, ih htr⟩
    | true =>
      have hsub : 1 + uopCount p + t - 1 = uopCount p + t := by omega
      exact ⟨by simp [uopCount]; omega, sm, hs, by simpa [uopCount, Nat.add_assoc, hsub] using ih htr⟩
lemma traceReachT_reachAvT {p : List (Bool × ℕ)} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachT bop uop p s0 s) :
    reachAvT bop uop p.length (uopCount p) av0 s := by
  have go : ∀ (p : List (Bool × ℕ)) (u tu : ℕ) (s1 s2 : Finset ℕ),
      reachAvT bop uop u tu av0 s1 → traceReachT bop uop p s1 s2 →
      reachAvT bop uop (u + p.length) (tu + uopCount p) av0 s2 := by
    intro p; induction p with
    | nil => intro u tu s1 s2 hr heq; subst heq; simpa [uopCount] using hr
    | cons a p ih =>
      rcases a with ⟨isU, z⟩
      intro u tu s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStepT_reachAvT hr hst
      have res := ih (u + 1) (tu + isU.toNat) sm s2 hr' htr
      simpa [List.length_cons, uopCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 0 s0 s hsub h
lemma suffix_porT_of_min {len_min t_tot : ℕ} {av0 s0 : Finset ℕ} {full_zs : List (Bool × ℕ)}
    (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < len_min → ∀ s ⊆ av0, ¬ liveTraceT bop uop goal zs t_tot s)
    (hmin_lex : ∀ ys, ys.length = len_min →
      (∃ s' ⊆ av0, liveTraceT bop uop goal ys t_tot s') → ¬ listLex (ys.map Prod.snd) (full_zs.map Prod.snd)) :
    ∀ (sfx pfx : List (Bool × ℕ)) (t_rem : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = len_min →
      uopCount pfx + t_rem ≤ t_tot →
      traceReachT bop uop pfx s0 s →
      liveTraceT bop uop goal sfx t_rem s →
      livePorT bop uop goal ((pfx.map Prod.snd).getLastD 0) sfx t_rem s := by
  intro sfx; induction sfx with
  | nil => intro pfx t_rem s _ _ _ _ htr; exact htr
  | cons p2 sfx ih =>
    rcases p2 with ⟨u2, z2⟩
    intro pfx t_rem s heq_full hlen htb hreach htr
    have hstep_data : (u2 = true → 1 ≤ t_rem) ∧
        ∃ s_next, liveStepT bop uop s u2 z2 s_next ∧ liveTraceT bop uop goal sfx (t_rem - u2.toNat) s_next := by
      cases u2 with
      | false =>
        rcases htr with ⟨s_next, hst2, htl⟩
        exact ⟨(fun h => by cases h), s_next, hst2, by simpa using htl⟩
      | true =>
        rcases htr with ⟨ht1, s_next, hst2, htl⟩
        exact ⟨fun _ => ht1, s_next, hst2, by simpa using htl⟩
    obtain ⟨hu2_t, s_next, hst2, htr_tl⟩ := hstep_data
    have hpor2 : liveStepPorT bop uop ((pfx.map Prod.snd).getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons p1 prev_rev =>
        rcases p1 with ⟨u1, z1⟩
        have hp : pfx = prev_rev.reverse ++ [(u1, z1)] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : (pfx.map Prod.snd).getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReachT bop uop prev_rev.reverse s0 s_prev ∧ liveStepT bop uop s_prev u1 z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReachT bop uop (L ++ [(u1, z1)]) s_cur s →
              ∃ s_prev, traceReachT bop uop L s_cur s_prev ∧ liveStepT bop uop s_prev u1 z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              change s = sm at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons a us ihp =>
              rcases a with ⟨ua, za⟩
              intro s_cur hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        have huc_pfx : uopCount pfx = uopCount prev_rev.reverse + u1.toNat := by
          rw [hp, uopCount_append]; simp [uopCount]
        rcases swap_or_shortenT hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAvT bop uop prev_rev.reverse.length (uopCount prev_rev.reverse) av0 s' :=
            reachAvT_subset_right (traceReachT_reachAvT hs0 hr_prev) hs'sub
          have htr_short : liveTraceT bop uop goal ((u1, z1) :: sfx) (u1.toNat + (t_rem - u2.toNat)) s' := by
            cases u1 with
            | false => exact ⟨s_next, hst_short, by simpa using htr_tl⟩
            | true => exact ⟨by simp, s_next, hst_short, by simpa using htr_tl⟩
          have hb_tl := liveTraceT_to_buildT htr_short
          have hb_all := reachAvT_buildT hr_av hb_tl
          have htb' : uopCount prev_rev.reverse + (u1.toNat + (t_rem - u2.toNat)) ≤ t_tot := by
            cases u2 with
            | false => simp at *; omega
            | true => have := hu2_t rfl; simp at *; omega
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceT (buildT_mono_t hb_all htb')
          have hlt_t : zs'.length < len_min := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen hzs'_le ⊢; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ ((u2, z2) :: (u1, z1) :: sfx)
          have htail_sw : liveTraceT bop uop goal ((u2, z2) :: (u1, z1) :: sfx) (u1.toNat + t_rem) s_prev := by
            cases u2 with
            | false =>
              cases u1 with
              | false => exact ⟨sm, hst_a, s_next, hst_b, by simpa using htr_tl⟩
              | true => exact ⟨sm, hst_a, by simp, s_next, hst_b, by simpa using htr_tl⟩
            | true =>
              have h1 := hu2_t rfl
              cases u1 with
              | false => exact ⟨by simp; omega, sm, hst_a, s_next, hst_b, by simpa using htr_tl⟩
              | true =>
                have hsub : true.toNat + t_rem - 1 - 1 = t_rem - 1 := by simp
                exact ⟨by simp, sm, hst_a, by simp; omega, s_next, hst_b, by simpa [hsub] using htr_tl⟩
          have htr_ys : liveTraceT bop uop goal ys t_tot s0 :=
            liveTraceT_mono_t (traceReachT_to_liveTraceT hr_prev htail_sw) (by omega)
          have hlen_ys : ys.length = len_min := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex (ys.map Prod.snd) (full_zs.map Prod.snd) := by
            have heq : full_zs = prev_rev.reverse ++ ((u1, z1) :: (u2, z2) :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; simp only [ys, List.map_append, List.map_cons]
            exact listLex_append_left (prev_rev.reverse.map Prod.snd) (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReachT bop uop (pfx ++ [(u2, z2)]) s0 s_next :=
      traceReachT_append hreach ⟨s_next, hst2, rfl⟩
    have heq' : (pfx ++ [(u2, z2)]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : ((pfx ++ [(u2, z2)]).map Prod.snd).getLastD 0 = z2 := by simp
    have htb' : uopCount (pfx ++ [(u2, z2)]) + (t_rem - u2.toNat) ≤ t_tot := by
      rw [uopCount_append]; simp only [uopCount, Nat.add_zero]
      cases u2 with
      | false => simp at *; omega
      | true => have := hu2_t rfl; simp at *; omega
    have htl_por := ih (pfx ++ [(u2, z2)]) (t_rem - u2.toNat) s_next heq' hlen htb' hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2 with
    | false => exact ⟨s_next, hpor2, by simpa using htl_por⟩
    | true => exact ⟨hu2_t rfl, s_next, hpor2, by simpa using htl_por⟩
theorem exists_min_porT {k t : ℕ} {av0 : Finset ℕ} (h : buildT bop uop goal k t av0) :
    ∃ zs : List (Bool × ℕ), zs.length ≤ k ∧ ∃ s ⊆ av0, livePorT bop uop goal 0 zs t s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceT h
  have hex : ∃ n : ℕ, ∃ zs : List (Bool × ℕ), zs.length = n ∧ ∃ s ⊆ av0, liveTraceT bop uop goal zs t s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let n := Nat.find hex
  have hn_le : n ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have hn_spec : ∃ xs : List ℕ, xs.length = n ∧
      ∃ zs : List (Bool × ℕ), zs.map Prod.snd = xs ∧ ∃ s ⊆ av0, liveTraceT bop uop goal zs t s := by
    obtain ⟨zs, hlen, s, hs, htr⟩ := Nat.find_spec hex
    exact ⟨zs.map Prod.snd, by simp [hlen, n], zs, rfl, s, hs, htr⟩
  have hmin_len : ∀ zs, zs.length < n → ∀ s ⊆ av0, ¬ liveTraceT bop uop goal zs t s :=
    fun zs hlt s hs htr => Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨xs, _, ⟨zs, hmap, s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min n (fun xs => ∃ zs : List (Bool × ℕ), zs.map Prod.snd = xs ∧ ∃ s ⊆ av0, liveTraceT bop uop goal zs t s) hn_spec
  have hzs_len : zs.length = n := by
    have := congrArg List.length hmap; simp only [List.length_map] at this; omega
  have hmin_lex : ∀ ys, ys.length = n → (∃ s' ⊆ av0, liveTraceT bop uop goal ys t s') →
      ¬ listLex (ys.map Prod.snd) (zs.map Prod.snd) := by
    intro ys hyl hpy
    rw [hmap]
    exact hlex_min (ys.map Prod.snd) (by simp [hyl]) ⟨ys, rfl, hpy⟩
  refine ⟨zs, hzs_len ▸ hn_le, s, hs, ?_⟩
  have hpor := suffix_porT_of_min hs hmin_len hmin_lex zs [] t s rfl hzs_len (by simp [uopCount]) rfl htr
  simpa using hpor
end PorT
section PackedAndPerm
def pack60 (hi lo : ℕ) : ℕ := Nat.lor (Nat.shiftLeft hi 60) lo
def m60Of (P : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 P) 1
lemma m60Of_eq (P : ℕ) : m60Of P = 2 ^ P - 1 := by
  unfold m60Of; change (1 <<< P) - 1 = 2 ^ P - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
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
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih => unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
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
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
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
lemma packedBInit_props_v3 (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 15) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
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
def swapIdx (i j k : ℕ) : ℕ :=
  if k = i then j else if k = j then i else k
lemma swapIdx_invol (i j k : ℕ) : swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases h1 : k = i
  · subst k; by_cases h2 : j = i <;> simp [h2]
  · by_cases h2 : k = j
    · subst k; simp [h1]
    · simp [h1, h2]
def swapGateWord (i j w : ℕ) : ℕ :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2 ^ i) ||| (2 ^ j))
theorem swapGateWord_bit (i j w k : ℕ) :
    (swapGateWord i j w).testBit k = w.testBit (swapIdx i j k) := by
  by_cases eqij : i = j
  · subst j; unfold swapGateWord swapIdx; split_ifs <;> simp_all
  by_cases ki : k = i
  · subst k; simp only [swapIdx, ↓reduceIte]
    by_cases h : w.testBit i = w.testBit j
    · simp only [swapGateWord, h, ↓reduceIte]
    · simp only [swapGateWord, h, ↓reduceIte, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k; simp only [swapIdx, ki, ↓reduceIte]
    by_cases h : w.testBit i = w.testBit j
    · simp only [swapGateWord, h, ↓reduceIte]
    · simp only [swapGateWord, h, ↓reduceIte, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · simp only [swapIdx, ki, kj, ↓reduceIte]
    unfold swapGateWord; split
    · rfl
    · simp [Nat.testBit_xor,
        Nat.testBit_two_pow_of_ne (Ne.symm ki), Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (i, j) :: xs, w => swapGateWord i j (permGateWord xs w)
def permIdx : List (ℕ × ℕ) → ℕ → ℕ
  | [], k => k
  | (i, j) :: xs, k => permIdx xs (swapIdx i j k)
def permIdxInv : List (ℕ × ℕ) → ℕ → ℕ
  | [], k => k
  | (i, j) :: xs, k => swapIdx i j (permIdxInv xs k)
lemma permIdx_right_inv (xs : List (ℕ × ℕ)) : ∀ k, permIdx xs (permIdxInv xs k) = k := by
  induction xs with
  | nil => intro k; rfl
  | cons p xs ih => rcases p with ⟨i, j⟩; intro k; simp [permIdx, permIdxInv, swapIdx_invol, ih]
theorem permGateWord_bit (xs : List (ℕ × ℕ)) (w k : ℕ) :
    (permGateWord xs w).testBit k = w.testBit (permIdx xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih => rcases p with ⟨i, j⟩; exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (ℕ × ℕ)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun z : ℕ => z.testBit (permIdxInv xs k)) eq
  rw [permGateWord_bit, permGateWord_bit, permIdx_right_inv] at hk
  exact hk
theorem permGateWord_and (xs : List (ℕ × ℕ)) (a b : ℕ) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (ℕ × ℕ)) (a b : ℕ) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (ℕ × ℕ)) (a b : ℕ) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (ℕ × ℕ)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro j; simp [permGateWord_bit]
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
theorem permGateWord_buildT (xs : List (ℕ × ℕ)) (m g k t : ℕ) (s : Finset ℕ) :
    buildT (bopM m) (uopM m) g k t s →
    buildT (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k t (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : ℕ} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)), fun eq => hn.2 (fi eq)⟩
  induction k generalizing t s with
  | zero => intro h; exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a, ha, b, hb, ne, z, hz, next⟩ | ⟨ht, a, ha, z, hz, next⟩)
    · exact Or.inl (ih t s skip)
    · obtain ⟨member, pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_, proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih t _ next
    · obtain ⟨member, pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨ht, f a, Finset.mem_image_of_mem f ha, f z,
        Finset.mem_filter.mpr ⟨?_, proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih (t - 1) _ next
theorem permSubRefuteTBy (xs : List (ℕ × ℕ)) (TARGET_FULL : ℕ) (avM : ℕ → Finset ℕ)
    {src dst k t : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : ¬ buildT (bopM src) (uopM src) (TARGET_FULL &&& src) k t (avM src)) :
    ¬ buildT (bopM dst) (uopM dst) (TARGET_FULL &&& dst) k t (avM dst) := by
  intro witness
  have transferred := permGateWord_buildT xs dst (TARGET_FULL &&& dst) k t (avM dst) witness
  rw [maskOK, goalOK, inputsOK] at transferred
  exact lower transferred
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
theorem liveTraceT_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List (Bool × ℕ)) (t : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceT (bopM M) (uopM M) target zs t s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildT (bopM M') (uopM M') (target &&& M') m t av := by
  intro zs; induction zs with
  | nil =>
    intro t s av htr hinv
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
  | cons p zs ih =>
    rcases p with ⟨isUop, z⟩
    intro t s av htr hinv
    cases isUop with
    | false =>
      rcases htr with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        · rw [restrict_and]; rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]; rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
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
        obtain ⟨m', hm', hb'⟩ := ih t (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih t (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih t (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    | true =>
      rcases htr with ⟨ht, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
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
        obtain ⟨m', hm', hb'⟩ := ih (t - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildT_mono_t hb' (by omega)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (t - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildT_mono_t hb' (by omega)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (t - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨ht, a', ha', z &&& M', hz', hb'⟩)⟩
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
end PackedAndPerm
section UnifiedFastEval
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
  nt : Bool
  pz : ℕ
  ws : List W
  deriving DecidableEq
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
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
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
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
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt)) ws
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
def reach1W (nt : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nt))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (nt : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nt))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target)))))) nt)))))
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
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → Bool → ℕ → List W → Bool)
    (ls : ℕ) (nt : Bool) (pz : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls nt pz c)
      (Bool.rec (motive := fun _ => Bool) false (next ls nt pz c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls nt pz c) (Nat.beq (ncuts false c) m60))
    chkT
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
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
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt nt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt nt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt nt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt nt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOne (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts true post)) a.s1) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60
                        (Bool.rec (motive := fun _ => Bool) true (Nat.beq sz maxNext) unres)
                        (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) unres)
                        next tt unres pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60
                          (Bool.rec (motive := fun _ => Bool) true (Nat.beq (Nat.succ sz) maxNext) unres)
                          (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) unres)
                          next tt unres pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)
def uAux (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut a.s1)) true
        (uOne unres cell m60 guard maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (unres : Bool) (cell target m60 guard : ℕ) (nk : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ls : ℕ) (nt : Bool) (pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls false pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Bool.rec (motive := fun _ => Bool)
            (orB (bOuter cell m60 guard true maxNext sz ls true pz next ws ws [] 0)
                 (uAux unres cell m60 guard maxNext sz ls pz next ws ws [] 0))
            (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls true pz next ws ws [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          nt)
def noptF (unres : Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → Bool → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → Bool → ℕ → List W → Bool)
        (fun _ nt _ ws => reach1W nt target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → Bool → ℕ → List W → Bool)
            (fun _ nt _ ws => reach2W nt cell target ngoal ws)
            (fun k2 _ => stepF unres cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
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
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls : ℕ) (nt : Bool) (pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, nt, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, nt, pz, c⟩] else [])
  else [⟨ls, nt, pz, c⟩]
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ) (ws : List W)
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
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60
   then keepChk m60 false (d && Nat.beq sz maxNext) tt nt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt nt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt nt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt nt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls nt pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls nt pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls nt pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W)
    (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts true post)) a.s1
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (!unres || Nat.beq sz maxNext) (unres && Nat.beq (Nat.succ sz) maxNext) tt unres pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (!unres || Nat.beq (Nat.succ sz) maxNext) (unres && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt unres pza (nw :: a :: r) else [])
def kidsU (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne unres cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU unres cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut a.s1)
def kidsL (unres : Bool) (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if !st0.nt then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls false st0.pz st0.ws st0.ws [] 0 else []
  else if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls true st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls true st0.pz st0.ws st0.ws [] 0 ++
    kidsU unres cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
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
def mkInpw (NM : ℕ) (INP_ALL : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def checkNode (NM CELL_FULL TARGET_FULL : ℕ) (INP_ALL : List ℕ)
    (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (m60Of pairs.length) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
def SubRefute (TARGET_FULL : ℕ) (avM : ℕ → Finset ℕ) (M k : ℕ) : Prop :=
  ¬ buildT (bopM M) (uopM M) (TARGET_FULL &&& M) k k (avM M)
def SubRefute1 (TARGET_FULL : ℕ) (avM : ℕ → Finset ℕ) (M k : ℕ) : Prop :=
  ¬ buildT (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avM M)
theorem SubRefute.to_1not {TARGET_FULL : ℕ} {avM : ℕ → Finset ℕ} {M k : ℕ}
    (hk : 1 ≤ k) (h : SubRefute TARGET_FULL avM M k) : SubRefute1 TARGET_FULL avM M k :=
  fun hb => h (buildT_mono_t hb hk)
theorem permSubRefuteBy (xs : List (ℕ × ℕ)) {TARGET_FULL : ℕ} {avM : ℕ → Finset ℕ}
    {src dst k : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : SubRefute TARGET_FULL avM src k) : SubRefute TARGET_FULL avM dst k :=
  permSubRefuteTBy xs TARGET_FULL avM maskOK goalOK inputsOK lower
theorem permSubRefute1By (xs : List (ℕ × ℕ)) {TARGET_FULL : ℕ} {avM : ℕ → Finset ℕ}
    {src dst k : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : SubRefute1 TARGET_FULL avM src k) : SubRefute1 TARGET_FULL avM dst k :=
  permSubRefuteTBy xs TARGET_FULL avM maskOK goalOK inputsOK lower
theorem empty_submat_aux {α : Type} {f : α → Bool} {L : List α}
    (he : L.isEmpty = true) : L.all f = true := by
  cases L with
  | nil => rfl
  | cons _ _ => simp at he
theorem brec {α : Type} (f t : α) (b : Bool) : Bool.rec (motive := fun _ => α) f t b = if b then t else f := by
  cases b <;> rfl
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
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
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = decide (z ∈ ws.map W.tt) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih]
    by_cases h : z = x.tt
    · simp [h]
    · have hb : Nat.beq z x.tt = false := by
        cases hq : Nat.beq z x.tt
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) h
      simp [h, hb]
lemma isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have hb0 : Nat.beq z 0 = false := by cases h : Nat.beq z 0; rfl; exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq z cell = false := by cases h : Nat.beq z cell; rfl; exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]
theorem revK_eq (xs acc : List W) (k : List W → Bool) : revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => change revK xs (x :: acc) k = _; rw [ih]; simp [List.append_assoc]
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = decide (ws.map W.tt = [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil =>
      change Nat.beq a.tt target = decide ([a.tt] = [target])
      by_cases h : a.tt = target
      · simp [h]
      · have hb : Nat.beq a.tt target = false := by
          cases hq : Nat.beq a.tt target
          · rfl
          · exact absurd (Nat.beq_eq.mp hq) h
        simp [h, hb]
    | cons b t2 =>
      change false = decide (a.tt :: b.tt :: t2.map W.tt = [target])
      simp
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → Bool → ℕ → List W → Bool)
    (ls : ℕ) (nt : Bool) (pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls nt pz c =
      (keepChk m60 chkT chkS ls nt pz c).any (fun s => next s.ls s.nt s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases chkS
    · simp
    · simp only [↓reduceIte]; cases disjPair m60 c <;> simp
  · simp only [↓reduceIte]; cases Nat.beq (ncuts false c) m60 <;> simp
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.nt s.pz s.ws) := by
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
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls nt pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.nt s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.nt s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.nt s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls nt pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls nt pz ws rem pre preCut).any (fun s => next s.ls s.nt s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls nt pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls nt pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.nt s.pz s.ws) <;> simp
theorem uOne_eq (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne unres cell m60 guard maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne unres cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.nt s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  have ho : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else true) = (!b1 || c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, ho, Bool.and_assoc]
theorem uAux_eq (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux unres cell m60 guard maxNext sz ls pz next ws rem pre preCut =
        (kidsU unres cell m60 guard maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.nt s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux unres cell m60 guard maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut a.s1)) true
      (uOne unres cell m60 guard maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne unres cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.nt s.pz s.ws) <;> simp
theorem stepF_eq (unres : Bool) (cell target m60 guard : ℕ) (nk : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (st0 : St) :
    stepF unres cell target m60 guard nk next st0.ls st0.nt st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL unres cell m60 guard nk st0).any (fun s => next s.ls s.nt s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases st0.nt
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    cases Nat.beq (ncuts false st0.ws) m60 <;> simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp [List.any_append]
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (unres : Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL unres cell m60 guard (k + 2))).all
      (fun s => !noptF unres cell target ngoal m60 guard (k + 2) s.ls s.nt s.pz s.ws) = true) :
    L.all (fun s => !noptF unres cell target ngoal m60 guard (k + 3) s.ls s.nt s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF unres cell target m60 guard (k + 2) (noptF unres cell target ngoal m60 guard (k + 2)) s.ls s.nt s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL unres cell m60 guard (k + 2) s).any (fun c => noptF unres cell target ngoal m60 guard (k + 2) c.ls c.nt c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL unres cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
end UnifiedFastEval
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
lemma ncuts1_of_liveT {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List (Bool × ℕ)} {t : ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨w0, hw0, hd⟩ := liveTraceT_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw0)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_liveT {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k t : ℕ} {zs : List (Bool × ℕ)} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hcond : t = 0 ∨ ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    have hex : ∃ w0 ∈ (ws.map W.tt).toFinset, w0.testBit pairs[r].1 = true ∧ w0.testBit pairs[r].2 = false := by
      rcases hcond with rfl | hc
      · exact liveTraceT_mono0 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          hgd (bopM_mon M pairs[r].1 pairs[r].2) h
      · have hcard_le := liveTraceT_card h
        rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
        have hzeq : zs.length = k := by omega
        exact liveTraceT_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w0, hw0, hd⟩ := hex
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw0)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTraceT_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List (Bool × ℕ)) (t : ℕ) (s : Finset ℕ),
      liveTraceT (bopM M) (uopM M) target zs t s → s.card = zs.length →
      ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
        ∀ r (hr : r < pairs.length),
          (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
          (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro t s h hc; change s = {target} at h; simp [h] at hc
  | cons p zs ih =>
    rcases p with ⟨isUop, z⟩
    intro t s htr hc
    cases isUop with
    | false =>
      rcases htr with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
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
        obtain ⟨w, hw, hd⟩ := liveTraceT_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih t (insert z rest) htl ht_eq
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
    | true =>
      rcases htr with ⟨_, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTraceT_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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
lemma disjPair_of_liveT {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k t : ℕ} {zs : List (Bool × ℕ)} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTraceT_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_liveT hp hnd hwf h (Nat.le_refl _) (Or.inr (by omega))
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTraceT_slack1_split hp zs t (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma singleton_list_map {ws : List W} {x : ℕ} (hnd : (ws.map W.tt).Nodup)
    (h : (ws.map W.tt).toFinset = {x}) : ∃ a, ws = [a] ∧ a.tt = x := by
  have hlen : ws.length = 1 := by rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, h, Finset.card_singleton]
  match ws, hlen, h with
  | [a], _, h =>
    have ha : a.tt ∈ ({x} : Finset ℕ) := h ▸ by simp
    exact ⟨a, rfl, Finset.mem_singleton.mp ha⟩
lemma split_two {α : Type} {ws : List α} {a b : α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
lemma reach1W_complete {M target : ℕ} {nt : Bool} {t : ℕ} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hnt : nt = false → t = 0)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W nt target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons p zs =>
    rcases p with ⟨isUop, z⟩
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    cases isUop with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
    | true =>
      rcases h with ⟨ht, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hnt_t : nt = true := by cases nt; exact absurd (hnt rfl) (by omega); rfl
      subst hnt_t
      change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {nt : Bool} {t : ℕ} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hnt : nt = false → t = 0)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W nt M target (M ^^^ target) ws = true := by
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
  · have hr1 := reach1W_complete hnd hnt h h1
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
    have hcard_ws := liveTraceT_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [(u1, z1), (u2, z2)], _ =>
      have hdecomp : (u1 = true → 1 ≤ t) ∧ (u2 = true → 1 ≤ t - u1.toNat) ∧
          ∃ s1 s2, liveStepT (bopM M) (uopM M) (ws.map W.tt).toFinset u1 z1 s1 ∧
            liveStepT (bopM M) (uopM M) s1 u2 z2 s2 ∧ s2 = {target} := by
        cases u1 <;> cases u2
        · rcases h with ⟨s1, hs1, s2, hs2, htl⟩; exact ⟨(fun h => by cases h), (fun h => by cases h), s1, s2, hs1, hs2, htl⟩
        · rcases h with ⟨s1, hs1, ht2, s2, hs2, htl⟩; exact ⟨(fun h => by cases h), (fun _ => ht2), s1, s2, hs1, hs2, htl⟩
        · rcases h with ⟨ht1, s1, hs1, s2, hs2, htl⟩; exact ⟨(fun _ => ht1), (fun h => by cases h), s1, s2, hs1, hs2, htl⟩
        · rcases h with ⟨ht1, s1, hs1, ht2, s2, hs2, htl⟩; exact ⟨(fun _ => ht1), (fun _ => ht2), s1, s2, hs1, hs2, htl⟩
      obtain ⟨hu1_t, hu2_t, s1, s2, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩ := hdecomp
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
        cases u1
        · rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · exfalso
          rcases hok1 with ⟨a, b, hab, rfl, _⟩
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := (Finset.mem_singleton.mp (hxfs ▸ Finset.mem_union_left _ (by simp))).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · exfalso
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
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
          · rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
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
          cases u2
          · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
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
          · rcases hok2 with ⟨u, rfl, hz2⟩
            have hnt_t : nt = true := by
              cases nt
              · have := hu2_t rfl; have := hnt rfl; simp at *; omega
              · rfl
            subst hnt_t
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · rcases hok1 with ⟨a, rfl, hz1⟩
          have hnt_t : nt = true := by
            cases nt
            · have := hu1_t rfl; have := hnt rfl; omega
            · rfl
          subst hnt_t
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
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
          · rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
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
        cases u1
        · rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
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
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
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
            rcases hok2 with ⟨u, rfl, _⟩
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          rcases hok1 with ⟨a, rfl, _⟩
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
end Soundness
section LaneSoundness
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
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
def tRem (unres nt : Bool) (k : ℕ) : ℕ :=
  if nt then (if unres then k else 1) else 0
def tuCap (unres nt : Bool) (u : ℕ) : ℕ :=
  if unres then u else (if nt then 0 else 1)
def laneT (unres : Bool) (lb : ℕ) : ℕ :=
  if unres then lb - 1 else 1
def LaneInvT (unres : Bool) (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ))
    (k : ℕ) (nt : Bool) (pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u tu : ℕ, ∃ av : Finset ℕ,
      tu ≤ tuCap unres nt u ∧
      reachAvT (bopM M_l) (uopM M_l) u tu (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInvT_guard {unres : Bool} {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avM_fn p.1))
    {k t pz : ℕ} {nt : Bool} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvT unres avM_fn lanes k nt pz ws)
    (htr : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (ht_le : t ≤ tRem unres nt k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, tu, av, htu, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ x ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (x &&& (lanes.getD l (0, 0)).1) := by
    intro x hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceT_proj_submat hsub_l ht0_l ht1_l zs t (ws.map W.tt).toFinset av htr hav_fs
  have hb_trim := buildT_trim_t hb_m
  have hb_all := reachAvT_buildT hr_av hb_trim
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    have hk_le : u + m ≤ (lanes.getD l (0, 0)).2 - 1 := by omega
    have ht_bnd : tu + min t m ≤ laneT unres (lanes.getD l (0, 0)).2 := by
      cases unres <;> cases nt <;> simp only [tuCap, tRem, laneT, ↓reduceIte, Bool.false_eq_true] at htu ht_le ⊢ <;> omega
    exact hno (buildT_mono_t (buildT_mono_k hb_all hk_le) ht_bnd)
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls : ℕ} {nt : Bool} {pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls nt pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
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
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls : ℕ} {nt : Bool} {pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls nt pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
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
lemma mem_kidsU_app {unres : Bool} {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne unres cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (ncuts true l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU unres cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut y.s1) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc
lemma laneInvT_binary_step {unres : Bool} {M : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k : ℕ} {nt : Bool} {pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvT unres avM_fn lanes (k + 1) nt pz ws)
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
    LaneInvT unres avM_fn lanes k nt pz' cws ∧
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
    exact (bit01_and (hac_bl.2 l hl).1 (hbc_bl.2 l hl).1).1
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
      ∃ u' tu' : ℕ, ∃ av' : Finset ℕ,
        tu' ≤ tuCap unres nt u' ∧
        reachAvT (bopM M_l) (uopM M_l) u' tu' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, tu, av, htu, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    have htu_up : tu ≤ tuCap unres nt (u + 1) := by
      cases unres <;> cases nt <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, tu, av, htu_up, reachAvT_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, tu, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, htu_up, reachAvT_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, tu, av, htu, hr_av, ?_, ?_⟩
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
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', tu', av', htu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInvT_unary_step {unres : Bool} {M : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvT unres avM_fn lanes (k + 1) true pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvT unres avM_fn lanes k unres pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' tu' : ℕ, ∃ av' : Finset ℕ,
        tu' ≤ tuCap unres unres u' ∧
        reachAvT (bopM M_l) (uopM M_l) u' tu' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, tu, av, htu, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    have htu_stay : tu ≤ tuCap unres unres u := by
      cases unres <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    have htu_noop : tu ≤ tuCap unres unres (u + 1) := by
      cases unres <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    have htu_inc : tu + 1 ≤ tuCap unres unres (u + 1) := by
      cases unres <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, tu, av, htu_noop, reachAvT_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, tu + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, htu_inc, reachAvT_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, tu, av, htu_stay, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', tu', av', htu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {unres : Bool} {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avM_fn p.1))
    {k ls t pz : ℕ} {nt : Bool} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvT unres avM_fn lanes (k + 3) nt pz ws)
    (hpor : livePorT (bopM M) (uopM M) target ls zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (ht_le : t ≤ tRem unres nt (k + 3)) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL unres M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, nt, pz, ws⟩,
      ∃ zs' t', zs'.length ≤ k + 2 ∧ t' ≤ tRem unres c.nt (k + 2) ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvT unres avM_fn lanes (k + 2) c.nt c.pz c.ws ∧
        livePorT (bopM M) (uopM M) target c.ls zs' t' (c.ws.map W.tt).toFinset := by
  have htr := livePorT_to_traceT hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons p zs' =>
    rcases p with ⟨isUop, z⟩
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvT_guard hL_ok hnd hwf hinv htr hle ht_le)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    cases isUop with
    | false =>
      rcases hpor with ⟨s', ⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩
      have htl_por_trim := livePorT_trim_t htl_por
      let t' := min t zs'.length
      have ht'_le : t' ≤ tRem unres nt (k + 2) := by
        cases unres <;> cases nt <;> simp only [tRem, ↓reduceIte, Bool.false_eq_true] at ht_le ⊢ <;> omega
      have htl_tr := livePorT_to_traceT htl_por_trim
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceT_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
          (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
          (cws.map W.tt).toFinset = insert z rest →
          (chkT = true → t' = 0 ∨ cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
          ⟨cls, nt, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls nt cpz cws := by
        intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
        unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
            simp [hd, m60]
        · have h0 := ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
          simp [h0, m60]
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls nt pz ws ws [] 0,
            ∃ zs1 t1, zs1.length ≤ k + 2 ∧ t1 ≤ tRem unres c.nt (k + 2) ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvT unres avM_fn lanes (k + 2) c.nt c.pz c.ws ∧
              livePorT (bopM M) (uopM M) target c.ls zs1 t1 (c.ws.map W.tt).toFinset := by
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
        have hli := laneInvT_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
        have hstep_inv' : LaneInvT unres avM_fn lanes (k + 2) nt cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvT_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle' ht'_le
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
              have := hge32 j hj; have := (WWF_c_bitLane hwf_nw).2 j hj |>.1; omega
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
        have hbin : ⟨z, nt, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls nt pz ws a b (wsep d a) (wsep d b)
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
              (fun h => Or.inr (by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega))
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
              (fun h => Or.inr (by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega))
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => Or.inr (by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega))
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, nt, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls nt pz ws ws [] 0 := by
          have htmp : ⟨z, nt, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls nt pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, nt, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, nt, cpz, cws⟩, hmem_out, zs', t', hle', ht'_le, hnc, hwfc, hstep_inv', hfc ▸ htl_por_trim⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      unfold kidsL; simp only [lenW_eq]
      cases hnt : nt
      · simp only [Bool.not_false, ↓reduceIte]
        have ht0 : t = 0 := by simp [tRem, hnt] at ht_le; omega
        have ht'0 : t' = 0 := by simp [t', ht0]
        have hcut0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_liveT hp hnd hwf htr hle (Or.inl ht0))
        simp only [hcut0, ↓reduceIte]
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 :=
          fun cws hnc hwfc hfc => ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (Or.inl ht'0)
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · simpa only [m60, gd, hnt] using go hws hs hz hpor_pair hcut_child
        · simpa only [m60, gd, hnt] using go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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
            exact ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (Or.inr hclen)
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · simpa only [m60, gd, hnt] using go hws hs hz hpor_pair hcut_child
          · simpa only [m60, gd, hnt] using go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
        · exfalso
          have h0 := ncuts0_of_liveT hp hnd hwf htr hle (Or.inr (Nat.beq_eq.mp htight))
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_liveT hp hwfc (hfc ▸ htl_tr))
            exact ⟨c, List.mem_append_left _ (by simpa only [m60, gd, hnt] using hc), rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_liveT hp hwfc (hfc ▸ htl_tr))
            exact ⟨c, List.mem_append_left _ (by simpa only [m60, gd, hnt] using hc), rest_ex⟩
    | true =>
      rcases hpor with ⟨ht1, s', ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩
      have hnt_t : nt = true := by
        cases nt
        · simp [tRem] at ht_le; omega
        · rfl
      subst hnt_t
      have htl_por_trim := livePorT_trim_t htl_por
      let t' := min (t - 1) zs'.length
      have ht'_le : t' ≤ tRem unres unres (k + 2) := by
        cases unres <;> simp only [tRem, ↓reduceIte, Bool.false_eq_true] at ht_le ⊢ <;> omega
      have htl_tr := livePorT_to_traceT htl_por_trim
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceT_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
          (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
          (cws.map W.tt).toFinset = insert z rest →
          (chkT = true → t' = 0 ∨ cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
          ⟨cls, unres, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls unres cpz cws := by
        intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
        unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
            simp [hd, m60]
        · have h0 := ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
          simp [h0, m60]
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
      have hli := laneInvT_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInvT_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle' ht'_le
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
      have hcut : ncuts true cws = m60 := ncuts1_of_liveT hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, unres, cpz, cws⟩ ∈ kidsUOne unres M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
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
          exact hmem_chk (!unres || Nat.beq ws.length (k + 3)) (unres && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by cases unres <;> simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, tRem, ↓reduceIte, Bool.false_eq_true] at h ht_le ht'_le ⊢
                         · left; omega
                         · right; have heq := Nat.beq_eq.mp h; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (!unres || Nat.beq (Nat.succ ws.length) (k + 3)) (unres && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by cases unres <;> simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, tRem, ↓reduceIte, Bool.false_eq_true] at h ht_le ht'_le ⊢
                         · left; omega
                         · right; have heq := Nat.beq_eq.mp h; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, unres, cpz, cws⟩ ∈ kidsU unres M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, unres, cpz, cws⟩ ∈ kidsU unres M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, unres, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, unres, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', t', hle', ht'_le, hnd_c, hwfc, hstep_inv, hfc ▸ htl_por_trim⟩
theorem noptF_complete {unres : Bool} {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avM_fn p.1)) :
    ∀ (k ls : ℕ) (nt : Bool) (pz t : ℕ) (zs : List (Bool × ℕ)) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvT unres avM_fn lanes k nt pz ws →
      livePorT (bopM M) (uopM M) target ls zs t (ws.map W.tt).toFinset →
      zs.length ≤ k → t ≤ tRem unres nt k →
      noptF unres M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls nt pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls nt pz t zs ws hnd _ _ hpor hle _
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls nt pz t zs ws hnd _ _ hpor hle ht_le
      have hnt0 : nt = false → t = 0 := fun h => by simp [tRem, h] at ht_le; omega
      exact reach1W_complete hnd hnt0 (livePorT_to_traceT hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls nt pz t zs ws hnd hwf _ hpor hle ht_le
        have hnt0 : nt = false → t = 0 := fun h => by simp [tRem, h] at ht_le; omega
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 hnt0 (livePorT_to_traceT hpor) hle
      | succ k =>
        intro ls nt pz t zs ws hnd hwf hinv hpor hle ht_le
        change stepF unres M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF unres M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls nt pz ws = true
        have hst := stepF_eq unres M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF unres M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, nt, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', t', hle', ht'_le, hnc, hwfc, hinvc, hporc⟩ :=
            step_kidsL hp hL_ok hnd hwf hinv hpor hle ht_le hg
          exact ⟨c, hc, ih c.ls c.nt c.pz t' zs' c.ws hnc hwfc hinvc hporc hle' ht'_le⟩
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
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def avMOf (INP_ALL : List ℕ) (M : ℕ) : Finset ℕ :=
  (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
theorem prove_submat_core (unres : Bool) {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode NM CELL_FULL TARGET_FULL INP_ALL M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, ¬ buildT (bopM p.1) (uopM p.1) (TARGET_FULL &&& p.1) (p.2 - 1) (laneT unres p.2) (avMOf INP_ALL p.1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, true, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF unres M target ngoal m60 guard K s.ls s.nt s.pz s.ws) = true) :
    ¬ buildT (bopM M) (uopM M) (TARGET_FULL &&& M) K (tRem unres true K) (avMOf INP_ALL M) := by
  have testBit_CELL : ∀ r : ℕ, CELL_FULL.testBit r = decide (r < NM) := fun r => by
    rw [hCELL, Nat.testBit_two_pow_sub_one]
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, m60Of_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avMOf INP_ALL p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp; have hc := hL_chk p hp; exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_porT hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup :=
    hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorT (bopM M) (uopM M) target 0 zs (tRem unres true K) (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorT_to_traceT hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceT_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props_v3 K lanes hK15 hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvT unres (avMOf INP_ALL) lanes K true (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMOf INP_ALL (lanes.getD idx (0, 0)).1, by cases unres <;> simp [tuCap], Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInvT_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le (le_refl _)
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveT hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_liveT hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveT hpairs hl_nd hwf_l htr' hzs_le (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveT hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 true (binit - sumC l) (tRem unres true K) zs l hl_nd hwf_l hinv_l hpor' hzs_le (le_refl _)
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, true, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF unres M target ngoal m60 guard K 0 true (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submat {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode NM CELL_FULL TARGET_FULL INP_ALL M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute TARGET_FULL (avMOf INP_ALL) p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, true, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF true M target ngoal m60 guard K s.ls s.nt s.pz s.ws) = true) :
    SubRefute TARGET_FULL (avMOf INP_ALL) M K :=
  prove_submat_core true hCELL hchk hL hRoots
theorem prove_submat1 {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode NM CELL_FULL TARGET_FULL INP_ALL M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute1 TARGET_FULL (avMOf INP_ALL) p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, true, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF false M target ngoal m60 guard K s.ls s.nt s.pz s.ws) = true) :
    SubRefute1 TARGET_FULL (avMOf INP_ALL) M K :=
  prove_submat_core false hCELL hchk hL hRoots
theorem empty_submat {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    (M t n q g b k : ℕ) (L : List (ℕ × ℕ)) (ws : List W)
    (hc : checkNode NM CELL_FULL TARGET_FULL INP_ALL M t n q g b k L ws = true)
    (hl : ∀ v ∈ L, SubRefute TARGET_FULL (avMOf INP_ALL) v.1 (v.2 - 1))
    (he : (ws.sublists.filter (okRoot q g b k)).isEmpty = true) :
    SubRefute TARGET_FULL (avMOf INP_ALL) M k := by
  apply prove_submat hCELL hc hl
  cases eq : ws.sublists.filter (okRoot q g b k) with
  | nil => rfl
  | cons _ _ => simp [eq] at he
theorem empty_submat1 {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    (M t n q g b k : ℕ) (L : List (ℕ × ℕ)) (ws : List W)
    (hc : checkNode NM CELL_FULL TARGET_FULL INP_ALL M t n q g b k L ws = true)
    (hl : ∀ v ∈ L, SubRefute1 TARGET_FULL (avMOf INP_ALL) v.1 (v.2 - 1))
    (he : (ws.sublists.filter (okRoot q g b k)).isEmpty = true) :
    SubRefute1 TARGET_FULL (avMOf INP_ALL) M k := by
  apply prove_submat1 hCELL hc hl
  cases eq : ws.sublists.filter (okRoot q g b k) with
  | nil => rfl
  | cons _ _ => simp [eq] at he
end LaneSoundness
section CircBridge
def isNotOp : GateOp → Bool
  | .not => true
  | _ => false
def notCountG (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length
lemma notCountG_nil : notCountG [] = 0 := rfl
lemma notCountG_cons (g : Gate) (gs : List Gate) :
    notCountG (g :: gs) = (isNotOp g.op).toNat + notCountG gs := by
  rcases g with ⟨op, ins⟩
  unfold notCountG
  cases op <;> simp [isNotOp]
  omega
lemma notCountG_eq_notCount (C : Circuit) :
    notCountG C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountG PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> rfl
lemma notCountG_le_length (gs : List Gate) : notCountG gs ≤ gs.length :=
  List.length_filter_le _ gs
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
theorem beh_ltNM {NM : ℕ} {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {NM CELL_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, hCELL, Nat.testBit_two_pow_sub_one]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {NM CELL_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, hCELL, Nat.testBit_two_pow_sub_one]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {NM : ℕ} {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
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
theorem gate_stepM {NM CELL_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by
    rw [hCELL, Nat.testBit_two_pow_sub_one]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by
    rw [hCELL, Nat.testBit_two_pow_sub_one]; simp; omega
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · left; rw [hi1, Nat.and_comm, land_CELL hCELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL hCELL (hi i)]; exact hinv i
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
            · rw [hi1, Nat.or_comm, lor_CELL hCELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL hCELL (hi i)] at hz1; exact absurd rfl hz1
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
theorem to_buildM1 {NM CELL_FULL TARGET_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildT (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (notCountG gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hCELL hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons, notCountG_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (buildT_mono_t (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho) (Nat.le_add_left _ _))
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        buildT_mono_t (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho) (Nat.le_add_left _ _)⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      simp only [hnot, isNotOp, Bool.toNat_true]
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz,
        by simpa only [Nat.add_sub_cancel_left] using ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
theorem to_buildM {NM CELL_FULL TARGET_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildT (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length gs.length av :=
  fun L W av hl hN hinv o ho =>
    buildT_mono_t (to_buildM1 hCELL gs hg ht0 ht1 L W av hl hN hinv o ho) (notCountG_le_length gs)
end CircBridge
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 5087861853
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def X_FULL : List (List Bool) := allCells.map (fun p => PEqualNP.Represents.oneEach p.1 p.2)
lemma hCELL : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i => let x := beh X_FULL i; Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (5087861853 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
abbrev SubR := SubRefute TARGET_FULL (avMOf INP_ALL)
abbrev mkIw := mkInpw NM INP_ALL
abbrev chkN := checkNode NM CELL_FULL TARGET_FULL INP_ALL
abbrev pSub := @prove_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev eSub := @empty_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev fnN (u : Bool) (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF u M t ng m60 g k s.ls s.nt s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, true, Nat.sub bi (sumC l), l⟩)
section Checks
def m0 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w0 : List W := mkIw 183084 165900 []
abbrev f0 := fnN true 183084 165900 17184 m0 0
abbrev r0 := rsN m0 0 0 5 w0
lemma c0 : chkN 183084 165900 17184 m0 0 0 5 [] w0 = true := by decide +kernel
lemma o0 : (r0).all (f0 5) = true := by decide +kernel
lemma s0 : SubR 183084 5 := pSub c0 ball_nil o0
lemma s1 : SubR 216372 5 :=
  permSubRefuteBy [(9,16),(11,17),(9,15),(9,10),(8,14),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
def m2 : ℕ := Nat.sub (Nat.shiftLeft 1 18) 1
def w2 : List W := mkIw 233016 166936 []
abbrev f2 := fnN true 233016 166936 66080 m2 0
abbrev r2 := rsN m2 0 0 5 w2
lemma c2 : chkN 233016 166936 66080 m2 0 0 5 [] w2 = true := by decide +kernel
lemma o2 : (r2).all (f2 5) = true := by decide +kernel
lemma s2 : SubR 233016 5 := pSub c2 ball_nil o2
lemma s3 : SubR 13045809 5 :=
  permSubRefuteBy [(9,11),(2,8),(5,9),(2,23),(5,22),(3,8),(11,18),(9,16),(8,12),(5,14),(3,17),(3,4),(0,2),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
def m4 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w4 : List W := mkIw 13844532 4325396 []
abbrev f4 := fnN true 13844532 4325396 9519136 m4 0
abbrev r4 := rsN m4 0 0 5 w4
lemma c4 : chkN 13844532 4325396 9519136 m4 0 0 5 [] w4 = true := by decide +kernel
lemma o4 : (r4).all (f4 5) = true := by decide +kernel
lemma s4 : SubR 13844532 5 := pSub c4 ball_nil o4
lemma s5 : SubR 14909496 5 :=
  permSubRefuteBy [(5,8),(5,23),(11,22),(9,21),(8,16),(5,14),(2,17),(3,15),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s6 : SubR 6657600 5 :=
  permSubRefuteBy [(8,11),(9,11),(8,22),(5,8),(9,21),(3,5),(11,18),(3,17),(9,14),(8,16),(2,15),(5,12),(3,10),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s7 : SubR 14913024 5 :=
  permSubRefuteBy [(8,11),(3,11),(3,5),(2,11),(9,23),(11,15),(2,17),(9,14),(8,22),(5,21),(3,16),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s8 : SubR 369100182 5 :=
  permSubRefuteBy [(2,3),(5,28),(2,26),(3,25),(10,11),(7,9),(7,8),(4,5),(4,17),(1,3),(2,15),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s9 : SubR 436209306 5 :=
  permSubRefuteBy [(5,28),(3,27),(2,25),(10,11),(7,8),(4,5),(4,17),(3,15),(1,2),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s10 : SubR 838864050 5 :=
  permSubRefuteBy [(3,5),(5,29),(3,28),(2,25),(3,15),(5,17),(5,10),(2,7),(7,14),(5,9),(3,11),(3,4),(1,2),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s11 : SubR 872418612 5 :=
  permSubRefuteBy [(17,29),(16,28),(15,26),(8,9),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s12 : SubR 939527736 5 :=
  permSubRefuteBy [(17,29),(16,28),(15,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s13 : SubR 839065650 5 :=
  permSubRefuteBy [(4,5),(5,29),(4,28),(2,25),(4,22),(5,23),(2,13),(13,20),(5,16),(4,17),(1,2),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s14 : SubR 872628276 5 :=
  permSubRefuteBy [(14,17),(14,15),(11,17),(15,29),(9,14),(11,28),(9,26),(8,16),(2,4),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s15 : SubR 436315776 5 :=
  permSubRefuteBy [(4,5),(4,28),(5,27),(2,25),(5,15),(4,23),(15,22),(2,13),(13,20),(5,17),(4,16),(2,14),(5,10),(4,9),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s16 : SubR 469878528 5 :=
  permSubRefuteBy [(4,5),(4,28),(5,27),(2,26),(5,15),(4,23),(15,22),(2,20),(5,17),(4,16),(2,14),(5,10),(4,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s17 : SubR 323747859 5 :=
  permSubRefuteBy [(8,9),(5,28),(2,25),(3,24),(11,22),(9,19),(8,18),(4,5),(4,17),(1,3),(0,2),(1,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s18 : SubR 374865942 5 :=
  permSubRefuteBy [(2,3),(5,28),(2,26),(3,25),(11,22),(9,20),(8,19),(4,5),(4,17),(1,3),(2,15),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s19 : SubR 443023386 5 :=
  permSubRefuteBy [(5,28),(3,27),(2,25),(11,22),(9,21),(8,19),(4,5),(4,17),(3,15),(1,2),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s20 : SubR 834928689 5 :=
  permSubRefuteBy [(2,5),(3,5),(8,11),(8,9),(3,29),(2,28),(5,24),(11,23),(9,22),(8,18),(5,14),(3,17),(3,4),(0,2),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s21 : SubR 886046772 5 :=
  permSubRefuteBy [(2,5),(3,5),(8,11),(8,9),(3,29),(2,28),(5,26),(11,23),(9,22),(8,20),(5,14),(3,17),(3,4),(2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s22 : SubR 323749056 5 :=
  permSubRefuteBy [(8,9),(5,28),(2,25),(3,24),(11,22),(5,17),(9,19),(8,18),(3,14),(2,15),(5,10),(3,7),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s23 : SubR 323825664 5 :=
  permSubRefuteBy [(2,4),(5,28),(2,17),(4,25),(5,16),(17,24),(16,23),(14,19),(4,20),(2,22),(5,18),(4,13),(2,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s24 : SubR 357912576 5 :=
  permSubRefuteBy [(4,5),(4,28),(2,17),(4,16),(17,26),(16,23),(14,20),(2,22),(5,24),(4,18),(2,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s25 : SubR 852172800 5 :=
  permSubRefuteBy [(4,5),(2,5),(2,29),(4,14),(17,22),(16,23),(14,28),(2,20),(5,25),(4,19),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s26 : SubR 886259712 5 :=
  permSubRefuteBy [(4,5),(17,22),(16,23),(14,20),(5,29),(4,28),(2,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s27 : SubR 47244643116 5 :=
  permSubRefuteBy [(20,22),(23,35),(22,33),(20,32),(8,9),(11,17),(9,14),(8,16),(2,3),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s28 : SubR 39728599077 5 :=
  permSubRefuteBy [(8,35),(3,8),(11,32),(9,30),(8,12),(5,14),(0,3),(2,17),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s29 : SubR 55834787892 5 :=
  permSubRefuteBy [(20,22),(23,35),(22,34),(20,32),(14,16),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s30 : SubR 13958697792 5 :=
  permSubRefuteBy [(14,16),(16,33),(17,32),(14,30),(15,17),(12,16),(2,15),(5,14),(4,12),(5,20),(4,23),(2,22),(5,9),(4,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s31 : SubR 22548665664 5 :=
  permSubRefuteBy [(14,34),(17,32),(16,30),(12,17),(16,20),(14,23),(12,22),(2,5),(2,4),(5,10),(4,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s32 : SubR 47244823296 5 :=
  permSubRefuteBy [(16,35),(14,33),(17,32),(4,17),(15,16),(2,15),(5,14),(5,22),(4,20),(2,23),(5,11),(4,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s33 : SubR 22554084672 5 :=
  permSubRefuteBy [(14,16),(14,34),(14,23),(14,20),(17,32),(16,30),(14,18),(4,5),(5,10),(4,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s34 : SubR 23991420288 5 :=
  permSubRefuteBy [(23,34),(22,32),(20,31),(5,28),(4,26),(2,25),(5,17),(4,16),(2,14),(5,10),(4,8),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
lemma s35 : SubR 22906404864 5 :=
  permSubRefuteBy [(4,5),(2,4),(23,34),(17,22),(16,20),(2,14),(17,32),(16,30),(14,28),(5,26),(4,24),(2,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s4
def l36 : List (ℕ × ℕ) := [(183084,6)]
def g36 : ℕ := 0x20
def b36 : ℕ := 0x20
def m36 : ℕ := Nat.sub (Nat.shiftLeft 1 32) 1
def w36 : List W := mkIw 187245 170061 l36
abbrev f36 := fnN true 187245 170061 17184 m36 g36
abbrev r36 := rsN m36 g36 b36 6 w36
lemma c36 : chkN 187245 170061 17184 m36 g36 b36 6 l36 w36 = true := by decide +kernel
lemma o36 : (r36).all (f36 6) = true := by decide +kernel
lemma s36 : SubR 187245 6 := pSub c36 (ball_cons s0 ball_nil) o36
def l37 : List (ℕ × ℕ) := [(183084,6)]
def g37 : ℕ := 0x20
def b37 : ℕ := 0x20
def m37 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w37 : List W := mkIw 191406 165900 l37
abbrev f37 := fnN true 191406 165900 25506 m37 g37
abbrev r37 := rsN m37 g37 b37 6 w37
lemma c37 : chkN 191406 165900 25506 m37 g37 b37 6 l37 w37 = true := by decide +kernel
lemma o37 : (r37).all (f37 6) = true := by decide +kernel
lemma s37 : SubR 191406 6 := pSub c37 (ball_cons s0 ball_nil) o37
def l38 : List (ℕ × ℕ) := [(233016,6)]
def g38 : ℕ := 0x20
def b38 : ℕ := 0x20
def m38 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w38 : List W := mkIw 241338 166936 l38
abbrev f38 := fnN true 241338 166936 74402 m38 g38
abbrev r38 := rsN m38 g38 b38 6 w38
lemma c38 : chkN 241338 166936 74402 m38 g38 b38 6 l38 w38 = true := by decide +kernel
lemma o38 : (r38).all (f38 6) = true := by decide +kernel
lemma s38 : SubR 241338 6 := pSub c38 (ball_cons s2 ball_nil) o38
lemma s39 : SubR 13578291 6 :=
  permSubRefuteBy [(8,11),(7,11),(2,7),(5,8),(2,23),(5,22),(3,7),(11,19),(9,18),(8,16),(7,12),(5,14),(3,17),(3,4),(0,2),(1,13),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
def l40 : List (ℕ × ℕ) := [(13045809,6),(13844532,6)]
def g40 : ℕ := 0x820
def b40 : ℕ := 0x820
def m40 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w40 : List W := mkIw 14110773 4329493 l40
lemma s40 : SubR 14110773 6 :=
  eSub 14110773 4329493 9781280 m40 g40 b40 6 l40 w40 (by decide +kernel) (ball_cons s3 (ball_cons s4 ball_nil)) (by decide +kernel)
lemma s41 : SubR 15441978 6 :=
  permSubRefuteBy [(7,8),(5,7),(5,23),(11,22),(9,21),(8,19),(7,16),(5,14),(2,17),(3,15),(2,4),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s42 : SubR 7190208 6 :=
  permSubRefuteBy [(7,11),(8,9),(7,22),(2,7),(9,21),(1,7),(11,19),(2,17),(9,14),(8,18),(7,13),(1,15),(5,16),(3,12),(2,10),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s43 : SubR 7722816 6 :=
  permSubRefuteBy [(7,11),(7,9),(9,22),(2,9),(1,9),(8,21),(11,20),(2,17),(9,14),(8,13),(7,18),(1,15),(5,16),(3,12),(2,10),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s44 : SubR 15445632 6 :=
  permSubRefuteBy [(8,11),(3,7),(5,11),(2,11),(9,23),(1,7),(11,15),(1,17),(9,14),(8,22),(7,13),(5,21),(3,19),(2,16),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s45 : SubR 6657625 6 :=
  permSubRefuteBy [(8,14),(2,22),(5,8),(5,11),(14,21),(2,17),(11,18),(3,5),(8,16),(3,15),(5,10),(0,2),(3,6),(2,4),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s46 : SubR 11717420 6 :=
  permSubRefuteBy [(1,13),(1,7),(13,23),(9,14),(7,21),(3,17),(2,11),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s47 : SubR 13048945 6 :=
  permSubRefuteBy [(2,8),(8,14),(5,8),(2,23),(14,22),(11,17),(6,11),(0,2),(5,18),(8,16),(6,12),(5,9),(2,3),(3,10),(2,4),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s48 : SubR 385877463 6 :=
  permSubRefuteBy [(2,3),(5,28),(2,26),(3,25),(0,24),(10,11),(7,9),(7,8),(4,5),(4,17),(1,3),(2,15),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s49 : SubR 452986587 6 :=
  permSubRefuteBy [(5,28),(3,27),(2,25),(0,24),(10,11),(7,8),(4,5),(4,17),(3,15),(1,2),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s50 : SubR 855641331 6 :=
  permSubRefuteBy [(3,5),(5,29),(3,28),(2,25),(0,24),(3,15),(5,17),(5,10),(2,7),(7,14),(0,12),(5,9),(3,11),(3,4),(1,2),(1,8),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
def l51 : List (ℕ × ℕ) := [(839065650,6)]
def g51 : ℕ := 0x20
def b51 : ℕ := 0x20
def m51 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w51 : List W := mkIw 855846963 587337745 l51
abbrev f51 := fnN true 855846963 587337745 268509218 m51 g51
abbrev r51 := rsN m51 g51 b51 6 w51
lemma c51 : chkN 855846963 587337745 268509218 m51 g51 b51 6 l51 w51 = true := by decide +kernel
lemma o51 : (r51).all (f51 6) = true := by decide +kernel
lemma s51 : SubR 855846963 6 := pSub c51 (ball_cons s13 ball_nil) o51
lemma s52 : SubR 889409589 6 :=
  permSubRefuteBy [(14,17),(14,15),(11,17),(8,12),(15,29),(9,14),(6,12),(11,28),(9,26),(8,24),(6,16),(2,4),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s53 : SubR 973316154 6 :=
  permSubRefuteBy [(24,27),(12,15),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s54 : SubR 1006878780 6 :=
  permSubRefuteBy [(14,17),(12,14),(11,17),(8,15),(6,15),(9,14),(12,29),(11,28),(9,27),(8,26),(6,16),(0,2),(2,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s55 : SubR 453097152 6 :=
  permSubRefuteBy [(27,29),(15,17),(4,5),(5,10),(4,9),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s56 : SubR 973319808 6 :=
  permSubRefuteBy [(24,29),(24,27),(12,17),(12,15),(0,5),(0,1),(5,11),(4,10),(1,9),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s57 : SubR 1006882560 6 :=
  permSubRefuteBy [(24,29),(24,25),(25,27),(24,26),(12,17),(12,13),(13,15),(12,14),(0,5),(0,1),(5,11),(4,10),(1,9),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s58 : SubR 436315802 6 :=
  permSubRefuteBy [(4,16),(16,22),(4,28),(22,27),(16,25),(13,16),(14,16),(2,15),(10,14),(13,20),(4,9),(10,17),(5,9),(5,23),(5,7),(4,12),(0,2),(2,3),(0,18),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma s59 : SubR 469878556 6 :=
  permSubRefuteBy [(27,29),(5,17),(5,26),(5,15),(14,17),(1,5),(15,25),(13,14),(10,13),(9,10),(4,10),(9,28),(5,16),(5,8),(0,4),(1,24),(0,12),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s60 : SubR 738380588 6 :=
  permSubRefuteBy [(0,12),(0,6),(12,29),(9,14),(6,27),(3,17),(2,11),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s61 : SubR 425985625 6 :=
  permSubRefuteBy [(5,11),(11,17),(8,11),(8,14),(17,28),(5,27),(14,24),(2,22),(11,21),(3,5),(8,18),(3,15),(5,10),(0,2),(3,6),(2,4),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s62 : SubR 323825683 6 :=
  permSubRefuteBy [(4,22),(16,28),(17,22),(4,25),(16,23),(4,5),(17,24),(14,16),(14,19),(5,20),(2,4),(5,13),(4,12),(1,2),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma s63 : SubR 357912597 6 :=
  permSubRefuteBy [(17,26),(17,22),(22,29),(4,22),(16,17),(5,28),(17,20),(1,16),(5,13),(13,18),(1,25),(5,14),(0,4),(1,12),(1,2),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s64 : SubR 374956054 6 :=
  permSubRefuteBy [(5,17),(2,5),(8,14),(17,28),(1,5),(2,26),(13,14),(7,13),(11,25),(1,22),(8,20),(7,19),(5,16),(3,4),(2,15),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
def l65 : List (ℕ × ℕ) := [(13045809,6),(834928689,6)]
def g65 : ℕ := 0x820
def b65 : ℕ := 0x820
def m65 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w65 : List W := mkIw 835129393 557977617 l65
abbrev f65 := fnN true 835129393 557977617 277151776 m65 g65
abbrev r65 := rsN m65 g65 b65 6 w65
lemma c65 : chkN 835129393 557977617 277151776 m65 g65 b65 6 l65 w65 = true := by decide +kernel
lemma o65 : (r65).all (f65 6) = true := by decide +kernel
lemma s65 : SubR 835129393 6 := pSub c65 (ball_cons s3 (ball_cons s20 ball_nil)) o65
def l66 : List (ℕ × ℕ) := [(839065650,6),(852172800,6)]
def g66 : ℕ := 0x820
def b66 : ℕ := 0x820
def m66 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w66 : List W := mkIw 852172850 574750736 l66
abbrev f66 := fnN true 852172850 574750736 277422114 m66 g66
abbrev r66 := rsN m66 g66 b66 6 w66
lemma c66 : chkN 852172850 574750736 277422114 m66 g66 b66 6 l66 w66 = true := by decide +kernel
lemma o66 : (r66).all (f66 6) = true := by decide +kernel
lemma s66 : SubR 852172850 6 := pSub c66 (ball_cons s13 (ball_cons s25 ball_nil)) o66
def l67 : List (ℕ × ℕ) := [(872628276,6),(886046772,6),(13844532,6),(886259712,6)]
def g67 : ℕ := 0x820820
def b67 : ℕ := 0x861861
def m67 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w67 : List W := mkIw 886259764 608305172 l67
abbrev f67 := fnN true 886259764 608305172 277954592 m67 g67
abbrev r67 := rsN m67 g67 b67 7 w67
lemma c67 : chkN 886259764 608305172 277954592 m67 g67 b67 7 l67 w67 = true := by decide +kernel
lemma o67_0 : ((r67).take 19).all (f67 7) = true := by decide +kernel
lemma o67_1 : ((r67).drop 19).all (f67 7) = true := by decide +kernel
lemma o67 : (r67).all (f67 7) = true :=
  all_first r67 (f67 7) 19 o67_0 o67_1
lemma s67 : SubR 886259764 7 := pSub c67 (ball_cons s14 (ball_cons s21 (ball_cons s4 (ball_cons s26 ball_nil)))) o67
lemma s68 : SubR 426088000 6 :=
  permSubRefuteBy [(27,29),(21,23),(15,17),(4,5),(5,10),(4,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s65
lemma s69 : SubR 41875933671 6 :=
  permSubRefuteBy [(8,11),(7,8),(7,9),(11,35),(9,32),(8,31),(7,30),(2,11),(6,9),(5,8),(1,7),(3,6),(5,14),(0,3),(2,17),(1,13),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s70 : SubR 57982062006 6 :=
  permSubRefuteBy [(8,11),(11,35),(9,34),(8,32),(7,31),(2,11),(3,9),(9,10),(5,8),(1,7),(5,14),(3,15),(3,4),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s71 : SubR 41876090919 6 :=
  permSubRefuteBy [(7,8),(8,9),(7,35),(3,7),(11,32),(9,31),(8,30),(7,12),(5,14),(0,3),(2,17),(1,13),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s72 : SubR 49392312366 6 :=
  permSubRefuteBy [(8,11),(11,35),(9,33),(8,32),(7,31),(5,14),(3,15),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
def l73 : List (ℕ × ℕ) := [(13958697792,6),(22548665664,6)]
def g73 : ℕ := 0x820
def b73 : ℕ := 0x820
def m73 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w73 : List W := mkIw 31138633536 4295005248 l73
lemma s73 : SubR 31138633536 6 :=
  eSub 31138633536 4295005248 26843628288 m73 g73 b73 6 l73 w73 (by decide +kernel) (ball_cons s30 (ball_cons s31 ball_nil)) (by decide +kernel)
lemma s74 : SubR 13958697805 6 :=
  permSubRefuteBy [(4,16),(16,28),(4,33),(28,32),(16,30),(15,16),(14,15),(9,16),(15,17),(5,14),(8,9),(4,29),(9,13),(1,8),(5,25),(5,6),(3,4),(3,12),(0,1),(1,2),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s75 : SubR 22548665685 6 :=
  permSubRefuteBy [(4,28),(16,34),(28,32),(4,30),(13,16),(1,14),(8,13),(4,25),(10,17),(5,8),(5,29),(5,6),(4,12),(0,1),(1,2),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s76 : SubR 39728601445 6 :=
  permSubRefuteBy [(22,23),(22,35),(23,32),(18,30),(14,23),(11,22),(8,18),(11,29),(6,8),(14,28),(6,24),(11,17),(8,16),(6,12),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s65
lemma s77 : SubR 47244823340 7 :=
  permSubRefuteBy [(22,23),(22,35),(20,33),(23,32),(15,23),(11,22),(9,20),(11,29),(15,26),(9,28),(11,17),(9,14),(8,16),(2,3),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
lemma s78 : SubR 55834791220 7 :=
  permSubRefuteBy [(23,35),(20,34),(22,32),(11,23),(10,22),(8,20),(14,16),(11,29),(10,26),(8,28),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
lemma s79 : SubR 60129775160 6 :=
  permSubRefuteBy [(1,7),(1,13),(11,17),(13,35),(10,11),(4,10),(5,16),(7,34),(5,9),(3,4),(3,15),(1,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s80 : SubR 39738149221 6 :=
  permSubRefuteBy [(2,8),(1,8),(7,13),(2,35),(1,32),(14,30),(13,23),(8,20),(5,8),(7,18),(2,17),(5,9),(2,6),(2,3),(0,1),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s81 : SubR 39738298405 6 :=
  permSubRefuteBy [(2,14),(7,14),(1,8),(7,13),(2,11),(1,35),(5,14),(13,32),(2,17),(11,30),(5,23),(8,20),(7,18),(5,9),(2,12),(2,3),(0,1),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s82 : SubR 47256354860 6 :=
  permSubRefuteBy [(2,14),(7,8),(7,13),(2,11),(2,17),(5,14),(13,35),(11,33),(5,32),(8,23),(7,21),(5,9),(2,15),(2,3),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s83 : SubR 52626395185 6 :=
  permSubRefuteBy [(1,7),(7,8),(2,7),(8,14),(2,11),(5,7),(1,35),(14,34),(13,30),(2,17),(11,23),(5,22),(8,18),(7,16),(5,9),(2,3),(3,12),(2,4),(0,1),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s84 : SubR 55848419380 6 :=
  permSubRefuteBy [(16,34),(16,35),(16,23),(23,33),(9,16),(10,32),(14,16),(15,22),(8,14),(8,20),(10,17),(5,9),(4,8),(5,30),(4,12),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s73
lemma s85 : SubR 60144451640 6 :=
  permSubRefuteBy [(1,13),(2,8),(7,14),(1,11),(2,5),(1,17),(14,35),(13,34),(11,33),(5,23),(8,22),(7,21),(5,9),(1,3),(3,15),(2,16),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s86 : SubR 22554170688 6 :=
  permSubRefuteBy [(8,22),(8,14),(10,22),(10,34),(9,16),(10,20),(14,33),(10,15),(6,10),(9,18),(8,30),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s73
lemma s87 : SubR 26850203200 6 :=
  permSubRefuteBy [(1,2),(7,14),(2,34),(1,11),(14,33),(13,30),(2,17),(11,22),(2,3),(8,21),(7,18),(1,15),(5,16),(3,12),(2,10),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s88 : SubR 60144455168 6 :=
  permSubRefuteBy [(1,13),(1,7),(7,14),(1,8),(2,5),(14,35),(13,34),(11,15),(1,3),(8,33),(7,23),(5,22),(3,21),(2,16),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s89 : SubR 28353496730 6 :=
  permSubRefuteBy [(1,7),(5,13),(7,17),(7,11),(17,34),(5,33),(1,31),(13,28),(11,27),(2,5),(1,14),(7,25),(7,8),(5,10),(2,3),(3,15),(2,4),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s90 : SubR 40349206885 6 :=
  permSubRefuteBy [(2,8),(2,6),(0,8),(2,12),(6,35),(0,32),(14,30),(12,29),(8,26),(5,8),(6,17),(5,9),(2,24),(2,3),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s91 : SubR 47982840620 6 :=
  permSubRefuteBy [(1,13),(1,25),(13,35),(1,12),(12,24),(25,33),(24,32),(1,27),(12,26),(11,13),(9,12),(4,11),(9,16),(4,28),(4,8),(1,17),(0,29),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s92 : SubR 54525955250 6 :=
  permSubRefuteBy [(13,17),(5,7),(1,11),(17,35),(11,34),(5,31),(13,29),(11,15),(7,28),(1,25),(7,9),(5,14),(3,10),(2,4),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
lemma s93 : SubR 61069069880 6 :=
  permSubRefuteBy [(1,7),(11,13),(5,7),(1,17),(17,35),(5,34),(11,33),(13,29),(10,11),(4,10),(5,16),(7,28),(5,9),(3,4),(3,15),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s94 : SubR 40349356069 6 :=
  permSubRefuteBy [(6,8),(0,6),(2,12),(11,12),(0,35),(5,14),(12,17),(11,32),(5,30),(8,29),(6,26),(5,9),(2,24),(2,3),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s95 : SubR 47983018028 6 :=
  permSubRefuteBy [(2,14),(6,8),(6,12),(2,11),(2,17),(5,14),(12,35),(11,33),(5,32),(8,29),(6,27),(5,9),(2,15),(2,3),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma s96 : SubR 14176801600 6 :=
  permSubRefuteBy [(4,16),(16,28),(4,33),(28,32),(4,12),(0,16),(0,30),(4,27),(16,26),(4,17),(4,15),(12,29),(4,13),(0,25),(5,14),(4,9),(1,8),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s97 : SubR 30534649600 6 :=
  permSubRefuteBy [(28,30),(16,33),(12,27),(10,32),(9,14),(6,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s73
lemma s98 : SubR 47983020800 6 :=
  permSubRefuteBy [(4,16),(16,24),(28,35),(12,16),(4,33),(24,32),(12,29),(16,27),(12,17),(0,26),(12,15),(4,25),(0,13),(0,1),(5,14),(4,11),(1,9),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma s99 : SubR 22906406208 7 :=
  permSubRefuteBy [(14,17),(16,34),(16,29),(16,26),(14,32),(14,23),(14,20),(17,30),(16,24),(14,18),(4,5),(5,10),(4,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
lemma s100 : SubR 56720624896 7 :=
  permSubRefuteBy [(14,17),(26,29),(20,23),(17,35),(16,34),(14,32),(2,5),(5,11),(4,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
lemma s101 : SubR 22906490880 6 :=
  permSubRefuteBy [(16,28),(28,30),(6,10),(10,12),(6,32),(6,14),(16,33),(12,26),(9,14),(12,15),(10,24),(9,22),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s73
def l102 : List (ℕ × ℕ) := [(187245,7),(191406,7)]
def g102 : ℕ := 0x820
def b102 : ℕ := 0x820
def m102 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w102 : List W := mkIw 195567 170061 l102
lemma s102 : SubR 195567 7 :=
  eSub 195567 170061 25506 m102 g102 b102 7 l102 w102 (by decide +kernel) (ball_cons s36 (ball_cons s37 ball_nil)) (by decide +kernel)
def l103 : List (ℕ × ℕ) := [(14110773,7),(13578291,7)]
def g103 : ℕ := 0x820
def b103 : ℕ := 0x820
def m103 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w103 : List W := mkIw 14643255 4329493 l103
lemma s103 : SubR 14643255 7 :=
  eSub 14643255 4329493 10313762 m103 g103 b103 7 l103 w103 (by decide +kernel) (ball_cons s40 (ball_cons s39 ball_nil)) (by decide +kernel)
def l104 : List (ℕ × ℕ) := [(6657625,7),(7190208,7)]
def g104 : ℕ := 0x820
def b104 : ℕ := 0x820
def m104 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w104 : List W := mkIw 7190235 4232281 l104
abbrev f104 := fnN true 7190235 4232281 2957954 m104 g104
abbrev r104 := rsN m104 g104 b104 7 w104
lemma c104 : chkN 7190235 4232281 2957954 m104 g104 b104 7 l104 w104 = true := by decide +kernel
lemma o104 : (r104).all (f104 7) = true := by decide +kernel
lemma s104 : SubR 7190235 7 := pSub c104 (ball_cons s45 (ball_cons s42 ball_nil)) o104
def l105 : List (ℕ × ℕ) := [(6657625,7),(7722816,7)]
def g105 : ℕ := 0x820
def b105 : ℕ := 0x820
def m105 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w105 : List W := mkIw 7722845 4232285 l105
abbrev f105 := fnN true 7722845 4232285 3490560 m105 g105
abbrev r105 := rsN m105 g105 b105 7 w105
lemma c105 : chkN 7722845 4232285 3490560 m105 g105 b105 7 l105 w105 = true := by decide +kernel
lemma o105 : (r105).all (f105 7) = true := by decide +kernel
lemma s105 : SubR 7722845 7 := pSub c105 (ball_cons s45 (ball_cons s43 ball_nil)) o105
lemma s106 : SubR 11983725 7 :=
  permSubRefuteBy [(13,23),(19,20),(1,13),(12,17),(13,18),(13,14),(0,12),(6,15),(6,11),(7,21),(7,8),(3,6),(0,16),(0,5),(3,10),(1,22),(1,2),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma s107 : SubR 13581555 7 :=
  permSubRefuteBy [(21,23),(15,17),(3,11),(3,9),(4,10),(3,5),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
def l108 : List (ℕ × ℕ) := [(6657625,7),(13048945,7),(13045809,6),(14909496,6),(6657600,6),(14913024,6),(233016,6)]
def g108 : ℕ := 0x20820820820
def b108 : ℕ := 0x228a28a2861
def m108 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w108 : List W := mkIw 15179385 4365401 l108
abbrev f108 := fnN true 15179385 4365401 10813984 m108 g108
abbrev r108 := rsN m108 g108 b108 8 w108
lemma c108 : chkN 15179385 4365401 10813984 m108 g108 b108 8 l108 w108 = true := by decide +kernel
lemma o108_0 : ((r108).take 10).all (f108 8) = true := by decide +kernel
lemma o108_1 : (((r108).drop 10).take 6).all (f108 8) = true := by decide +kernel
lemma o108_2 : (((r108).drop 16).take 2).all (f108 8) = true := by decide +kernel
lemma o108_3 : (((r108).drop 18).take 6).all (f108 8) = true := by decide +kernel
lemma o108_4 : ((r108).drop 24).all (f108 8) = true := by decide +kernel
lemma o108 : (r108).all (f108 8) = true :=
  all_first r108 (f108 8) 10 o108_0 (all_next r108 (f108 8) 10 6 o108_1 (all_next r108 (f108 8) 16 2 o108_2 (all_next r108 (f108 8) 18 6 o108_3 o108_4)))
lemma s108 : SubR 15179385 8 := pSub c108 (ball_cons s45 (ball_cons s47 (ball_cons s3 (ball_cons s5 (ball_cons s6 (ball_cons s7 (ball_cons s2 ball_nil))))))) o108
def l109 : List (ℕ × ℕ) := [(453097152,7),(436315802,7),(452986587,7)]
def g109 : ℕ := 0x20820
def b109 : ℕ := 0x20820
def m109 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w109 : List W := mkIw 453097179 184587353 l109
lemma s109 : SubR 453097179 7 :=
  eSub 453097179 184587353 268509826 m109 g109 b109 7 l109 w109 (by decide +kernel) (ball_cons s55 (ball_cons s58 (ball_cons s49 ball_nil))) (by decide +kernel)
lemma s110 : SubR 771943342 7 :=
  permSubRefuteBy [(0,3),(0,2),(4,29),(3,27),(2,26),(0,25),(4,10),(4,17),(2,6),(0,9),(3,8),(3,13),(10,22),(10,11),(9,18),(8,21),(6,20),(6,7),(4,16),(4,5),(3,12),(2,15),(0,14),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s105
lemma s111 : SubR 855850227 7 :=
  permSubRefuteBy [(27,29),(15,17),(3,11),(3,9),(4,10),(3,5),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
def l112 : List (ℕ × ℕ) := [(973316154,7),(973319808,7),(241338,7),(436209306,6),(838864050,6),(233016,6),(939527736,6),(839065650,6),(436315776,6)]
def g112 : ℕ := 0x20820820820820
def b112 : ℕ := 0x228a28a28a1861
def m112 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w112 : List W := mkIw 973319866 704810008 l112
abbrev f112 := fnN true 973319866 704810008 268509858 m112 g112
abbrev r112 := rsN m112 g112 b112 8 w112
lemma c112 : chkN 973319866 704810008 268509858 m112 g112 b112 8 l112 w112 = true := by decide +kernel
lemma o112_0 : ((r112).take 14).all (f112 8) = true := by decide +kernel
lemma o112_1 : ((r112).drop 14).all (f112 8) = true := by decide +kernel
lemma o112 : (r112).all (f112 8) = true :=
  all_first r112 (f112 8) 14 o112_0 o112_1
lemma s112 : SubR 973319866 8 := pSub c112 (ball_cons s53 (ball_cons s56 (ball_cons s38 (ball_cons s9 (ball_cons s10 (ball_cons s2 (ball_cons s12 (ball_cons s13 (ball_cons s15 ball_nil))))))))) o112
def l113 : List (ℕ × ℕ) := [(1006882560,7),(469878556,7),(1006878780,7),(738380588,7),(183084,6),(216372,6),(872628276,6),(233016,6),(872418612,6),(939527736,6),(469878528,6)]
def g113 : ℕ := 0x20820820820820820
def b113 : ℕ := 0x228a28a28a2861861
def m113 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w113 : List W := mkIw 1006882620 738364444 l113
abbrev f113 := fnN true 1006882620 738364444 268518176 m113 g113
abbrev r113 := rsN m113 g113 b113 8 w113
lemma c113 : chkN 1006882620 738364444 268518176 m113 g113 b113 8 l113 w113 = true := by decide +kernel
lemma o113_0 : ((r113).take 23).all (f113 8) = true := by decide +kernel
lemma o113_1 : ((r113).drop 23).all (f113 8) = true := by decide +kernel
lemma o113 : (r113).all (f113 8) = true :=
  all_first r113 (f113 8) 23 o113_0 o113_1
lemma s113 : SubR 1006882620 8 := pSub c113 (ball_cons s57 (ball_cons s59 (ball_cons s54 (ball_cons s60 (ball_cons s0 (ball_cons s1 (ball_cons s14 (ball_cons s2 (ball_cons s11 (ball_cons s12 (ball_cons s16 ball_nil))))))))))) o113
lemma s114 : SubR 903089525 8 :=
  permSubRefuteBy [(16,17),(15,16),(12,15),(12,29),(12,21),(17,28),(16,26),(15,24),(12,20),(8,9),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
def l115 : List (ℕ × ℕ) := [(855846963,7),(323825683,7),(835129393,7),(852172850,7),(13578291,7),(13045809,6),(323747859,6),(834928689,6),(839065650,6),(323825664,6),(852172800,6)]
def g115 : ℕ := 0x20820820820820820
def b115 : ℕ := 0x228a28a28a1861861
def m115 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w115 : List W := mkIw 869216307 591532049 l115
abbrev f115 := fnN true 869216307 591532049 277684258 m115 g115
abbrev r115 := rsN m115 g115 b115 8 w115
lemma c115 : chkN 869216307 591532049 277684258 m115 g115 b115 8 l115 w115 = true := by decide +kernel
lemma o115_0 : ((r115).take 13).all (f115 8) = true := by decide +kernel
lemma o115_1 : (((r115).drop 13).take 11).all (f115 8) = true := by decide +kernel
lemma o115_2 : ((r115).drop 24).all (f115 8) = true := by decide +kernel
lemma o115 : (r115).all (f115 8) = true :=
  all_first r115 (f115 8) 13 o115_0 (all_next r115 (f115 8) 13 11 o115_1 o115_2)
lemma s115 : SubR 869216307 8 := pSub c115 (ball_cons s51 (ball_cons s62 (ball_cons s65 (ball_cons s66 (ball_cons s39 (ball_cons s3 (ball_cons s17 (ball_cons s20 (ball_cons s13 (ball_cons s23 (ball_cons s25 ball_nil))))))))))) o115
def l116 : List (ℕ × ℕ) := [(886259764,8),(357912597,7),(889409589,7),(835129393,7),(13045809,6),(834928689,6),(357912576,6)]
def g116 : ℕ := 0x20820820820
def b116 : ℕ := 0x228a2861860
def m116 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w116 : List W := mkIw 903303221 625086485 l116
abbrev f116 := fnN true 903303221 625086485 278216736 m116 g116
abbrev r116 := rsN m116 g116 b116 8 w116
lemma c116 : chkN 903303221 625086485 278216736 m116 g116 b116 8 l116 w116 = true := by decide +kernel
lemma o116 : (r116).all (f116 8) = true := by decide +kernel
lemma s116 : SubR 903303221 8 := pSub c116 (ball_cons s67 (ball_cons s63 (ball_cons s52 (ball_cons s65 (ball_cons s3 (ball_cons s20 (ball_cons s24 ball_nil))))))) o116
def l117 : List (ℕ × ℕ) := [(886259764,8),(852172850,7),(374956054,7),(374865942,6),(13844532,6),(839065650,6),(852172800,6)]
def g117 : ℕ := 0x20820820820
def b117 : ℕ := 0x228a28a1860
def m117 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w117 : List W := mkIw 920346678 641859604 l117
abbrev f117 := fnN true 920346678 641859604 278487074 m117 g117
abbrev r117 := rsN m117 g117 b117 8 w117
lemma c117 : chkN 920346678 641859604 278487074 m117 g117 b117 8 l117 w117 = true := by decide +kernel
lemma o117_0 : ((r117).take 4).all (f117 8) = true := by decide +kernel
lemma o117_1 : ((r117).drop 4).all (f117 8) = true := by decide +kernel
lemma o117 : (r117).all (f117 8) = true :=
  all_first r117 (f117 8) 4 o117_0 o117_1
lemma s117 : SubR 920346678 8 := pSub c117 (ball_cons s67 (ball_cons s66 (ball_cons s64 (ball_cons s18 (ball_cons s4 (ball_cons s13 (ball_cons s25 ball_nil))))))) o117
lemma s118 : SubR 988520506 8 :=
  permSubRefuteBy [(24,27),(18,21),(12,15),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s115
lemma s119 : SubR 460175040 8 :=
  permSubRefuteBy [(27,29),(21,23),(15,17),(4,5),(5,10),(4,9),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s115
lemma s120 : SubR 988524160 8 :=
  permSubRefuteBy [(24,29),(24,27),(18,23),(18,21),(12,17),(12,15),(0,5),(0,1),(5,11),(4,10),(1,9),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s115
lemma s121 : SubR 1022611200 8 :=
  permSubRefuteBy [(24,29),(24,25),(25,27),(24,26),(18,23),(18,19),(19,21),(18,20),(12,17),(12,13),(13,15),(12,14),(0,5),(0,1),(5,11),(4,10),(1,9),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s115
def l122 : List (ℕ × ℕ) := [(6657625,7),(425985625,7),(426088000,7)]
def g122 : ℕ := 0x20820
def b122 : ℕ := 0x20820
def m122 : ℕ := Nat.sub (Nat.shiftLeft 1 50) 1
def w122 : List W := mkIw 426088025 155227225 l122
lemma s122 : SubR 426088025 7 :=
  eSub 426088025 155227225 270860800 m122 g122 b122 7 l122 w122 (by decide +kernel) (ball_cons s45 (ball_cons s61 (ball_cons s68 ball_nil))) (by decide +kernel)
lemma s123 : SubR 50465868783 7 :=
  permSubRefuteBy [(20,22),(23,35),(22,33),(20,32),(19,31),(18,30),(8,9),(11,17),(9,14),(8,16),(7,13),(6,12),(2,3),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
def l124 : List (ℕ × ℕ) := [(13958697805,7),(13958697792,6)]
def g124 : ℕ := 0x820
def b124 : ℕ := 0x860
def m124 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w124 : List W := mkIw 16106189775 4295004237 l124
abbrev f124 := fnN true 16106189775 4295004237 11811185538 m124 g124
abbrev r124 := rsN m124 g124 b124 7 w124
lemma c124 : chkN 16106189775 4295004237 11811185538 m124 g124 b124 7 l124 w124 = true := by decide +kernel
lemma o124 : (r124).all (f124 7) = true := by decide +kernel
lemma s124 : SubR 16106189775 7 := pSub c124 (ball_cons s74 (ball_cons s30 ball_nil)) o124
lemma s125 : SubR 24696157655 7 :=
  permSubRefuteBy [(33,34),(9,16),(9,15),(9,10),(8,14),(7,13),(6,12),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s124
def l126 : List (ℕ × ℕ) := [(31138633536,7),(13958697805,7),(22548665685,7)]
def g126 : ℕ := 0x20820
def b126 : ℕ := 0x20820
def m126 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w126 : List W := mkIw 31138633565 4295005277 l126
lemma s126 : SubR 31138633565 7 :=
  eSub 31138633565 4295005277 26843628288 m126 g126 b126 7 l126 w126 (by decide +kernel) (ball_cons s73 (ball_cons s74 (ball_cons s75 ball_nil))) (by decide +kernel)
def m127 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w127 : List W := mkIw 32212379550 4295001116 []
abbrev f127 := fnN true 32212379550 4295001116 27917378434 m127 0
abbrev r127 := rsN m127 0 0 7 w127
lemma c127 : chkN 32212379550 4295001116 27917378434 m127 0 0 7 [] w127 = true := by decide +kernel
lemma o127_0 : ((r127).take 16).all (f127 7) = true := by decide +kernel
lemma o127_1 : ((r127).drop 16).all (f127 7) = true := by decide +kernel
lemma o127 : (r127).all (f127 7) = true :=
  all_first r127 (f127 7) 16 o127_0 o127_1
lemma s127 : SubR 32212379550 7 := pSub c127 ball_nil o127
lemma s128 : SubR 48318569325 8 :=
  permSubRefuteBy [(22,23),(22,35),(20,33),(23,32),(18,30),(15,23),(11,22),(9,20),(8,18),(11,29),(6,8),(15,26),(9,28),(6,24),(11,17),(9,14),(8,16),(6,12),(2,3),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma s129 : SubR 32220241950 7 :=
  permSubRefuteBy [(33,34),(9,16),(10,15),(8,14),(7,13),(10,22),(9,21),(8,20),(7,19),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127
def l130 : List (ℕ × ℕ) := [(55848419380,7),(39738298405,7),(52626395185,7),(13045809,6),(39728599077,6),(13844532,6),(55834787892,6)]
def g130 : ℕ := 0x20820820820
def b130 : ℕ := 0x228a28a1861
def m130 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w130 : List W := mkIw 56922427445 4299296789 l130
abbrev f130 := fnN true 56922427445 4299296789 52623130656 m130 g130
abbrev r130 := rsN m130 g130 b130 8 w130
lemma c130 : chkN 56922427445 4299296789 52623130656 m130 g130 b130 8 l130 w130 = true := by decide +kernel
lemma o130_0 : ((r130).take 6).all (f130 8) = true := by decide +kernel
lemma o130_1 : (((r130).drop 6).take 4).all (f130 8) = true := by decide +kernel
lemma o130_2 : (((r130).drop 10).take 5).all (f130 8) = true := by decide +kernel
lemma o130_3 : (((r130).drop 15).take 3).all (f130 8) = true := by decide +kernel
lemma o130_4 : (((r130).drop 18).take 6).all (f130 8) = true := by decide +kernel
lemma o130_5 : ((r130).drop 24).all (f130 8) = true := by decide +kernel
lemma o130 : (r130).all (f130 8) = true :=
  all_first r130 (f130 8) 6 o130_0 (all_next r130 (f130 8) 6 4 o130_1 (all_next r130 (f130 8) 10 5 o130_2 (all_next r130 (f130 8) 15 3 o130_3 (all_next r130 (f130 8) 18 6 o130_4 o130_5))))
lemma s130 : SubR 56922427445 8 := pSub c130 (ball_cons s84 (ball_cons s81 (ball_cons s83 (ball_cons s3 (ball_cons s28 (ball_cons s4 (ball_cons s29 ball_nil))))))) o130
lemma s131 : SubR 64440483900 8 :=
  permSubRefuteBy [(30,33),(18,21),(12,15),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s130
def l132 : List (ℕ × ℕ) := [(31138633536,7),(22554170688,7),(7722816,7),(26850203200,7),(6657600,6),(13958697792,6),(22548665664,6),(22554084672,6)]
def g132 : ℕ := 0x820820820820
def b132 : ℕ := 0x8a28a2861861
def m132 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w132 : List W := mkIw 31146235712 4299199552 l132
abbrev f132 := fnN true 31146235712 4299199552 26847036160 m132 g132
abbrev r132 := rsN m132 g132 b132 8 w132
lemma c132 : chkN 31146235712 4299199552 26847036160 m132 g132 b132 8 l132 w132 = true := by decide +kernel
lemma o132_0 : ((r132).take 3).all (f132 8) = true := by decide +kernel
lemma o132_1 : (((r132).drop 3).take 4).all (f132 8) = true := by decide +kernel
lemma o132_2 : (((r132).drop 7).take 3).all (f132 8) = true := by decide +kernel
lemma o132_3 : (((r132).drop 10).take 8).all (f132 8) = true := by decide +kernel
lemma o132_4 : (((r132).drop 18).take 6).all (f132 8) = true := by decide +kernel
lemma o132_5 : ((r132).drop 24).all (f132 8) = true := by decide +kernel
lemma o132 : (r132).all (f132 8) = true :=
  all_first r132 (f132 8) 3 o132_0 (all_next r132 (f132 8) 3 4 o132_1 (all_next r132 (f132 8) 7 3 o132_2 (all_next r132 (f132 8) 10 8 o132_3 (all_next r132 (f132 8) 18 6 o132_4 o132_5))))
lemma s132 : SubR 31146235712 8 := pSub c132 (ball_cons s73 (ball_cons s86 (ball_cons s43 (ball_cons s87 (ball_cons s6 (ball_cons s30 (ball_cons s31 (ball_cons s33 ball_nil)))))))) o132
lemma s133 : SubR 64440487680 8 :=
  permSubRefuteBy [(30,35),(18,23),(12,17),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s132
lemma s134 : SubR 26850203225 7 :=
  permSubRefuteBy [(7,14),(1,34),(2,11),(14,33),(13,30),(1,17),(11,22),(2,3),(8,21),(7,18),(3,15),(5,16),(0,1),(3,6),(2,10),(1,4),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
def l135 : List (ℕ × ℕ) := [(39728601445,7),(39738149221,7),(39738298405,7)]
def g135 : ℕ := 0x20820
def b135 : ℕ := 0x20820
def m135 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w135 : List W := mkIw 39738300773 4295104581 l135
lemma s135 : SubR 39738300773 7 :=
  eSub 39738300773 4295104581 35443196192 m135 g135 b135 7 l135 w135 (by decide +kernel) (ball_cons s76 (ball_cons s80 (ball_cons s81 ball_nil))) (by decide +kernel)
lemma s136 : SubR 52626398321 7 :=
  permSubRefuteBy [(1,7),(1,8),(2,8),(7,14),(1,5),(2,35),(14,34),(13,30),(11,17),(6,11),(0,2),(5,23),(8,22),(7,18),(6,12),(5,9),(1,3),(3,16),(2,10),(1,4),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s137 : SubR 42530245095 7 :=
  permSubRefuteBy [(21,22),(2,4),(22,35),(21,32),(20,31),(18,30),(3,29),(2,26),(4,25),(0,24),(2,15),(2,11),(4,7),(3,16),(7,14),(0,12),(4,9),(4,5),(1,3),(2,10),(1,8),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s105
lemma s138 : SubR 49073359725 7 :=
  permSubRefuteBy [(13,25),(6,13),(7,35),(1,12),(12,24),(25,33),(0,24),(6,32),(0,30),(13,29),(12,26),(10,11),(6,16),(7,28),(7,8),(4,6),(4,9),(4,5),(0,15),(1,27),(1,2),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s139 : SubR 65431146300 8 :=
  permSubRefuteBy [(7,13),(13,25),(11,13),(5,7),(1,17),(13,29),(25,35),(17,34),(5,33),(11,32),(13,26),(10,11),(4,10),(5,16),(7,28),(7,8),(5,9),(3,4),(3,15),(1,27),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
def m140 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w140 : List W := mkIw 25082032151 4412411925 []
abbrev f140 := fnN true 25082032151 4412411925 20669620226 m140 0
abbrev r140 := rsN m140 0 0 8 w140
lemma c140 : chkN 25082032151 4412411925 20669620226 m140 0 0 8 [] w140 = true := by decide +kernel
def o140k0 : List St := ((r140).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s0_0 : ((o140k0).take 11).all (f140 7) = true := by decide +kernel
lemma o140s0_1 : (((o140k0).drop 11).take 2).all (f140 7) = true := by decide +kernel
lemma o140s0_2 : ((o140k0).drop 13).all (f140 7) = true := by decide +kernel
lemma o140s0 : (o140k0).all (f140 7) = true :=
  all_first o140k0 (f140 7) 11 o140s0_0 (all_next o140k0 (f140 7) 11 2 o140s0_1 o140s0_2)
lemma o140_0 : ((r140).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 ((r140).take 1) (by decide +kernel) o140s0
lemma o140_1 : (((r140).drop 1).take 1).all (f140 8) = true := by decide +kernel
def o140k2 : List St := (((r140).drop 2).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s2_0 : ((o140k2).take 7).all (f140 7) = true := by decide +kernel
lemma o140s2_1 : (((o140k2).drop 7).take 6).all (f140 7) = true := by decide +kernel
lemma o140s2_2 : (((o140k2).drop 13).take 3).all (f140 7) = true := by decide +kernel
lemma o140s2_3 : ((o140k2).drop 16).all (f140 7) = true := by decide +kernel
lemma o140s2 : (o140k2).all (f140 7) = true :=
  all_first o140k2 (f140 7) 7 o140s2_0 (all_next o140k2 (f140 7) 7 6 o140s2_1 (all_next o140k2 (f140 7) 13 3 o140s2_2 o140s2_3))
lemma o140_2 : (((r140).drop 2).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 2).take 1) (by decide +kernel) o140s2
lemma o140_3 : (((r140).drop 3).take 1).all (f140 8) = true := by decide +kernel
lemma o140_4 : (((r140).drop 4).take 1).all (f140 8) = true := by decide +kernel
lemma o140_5 : (((r140).drop 5).take 1).all (f140 8) = true := by decide +kernel
def o140k6 : List St := (((r140).drop 6).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s6_0 : ((o140k6).take 19).all (f140 7) = true := by decide +kernel
lemma o140s6_1 : ((o140k6).drop 19).all (f140 7) = true := by decide +kernel
lemma o140s6 : (o140k6).all (f140 7) = true :=
  all_first o140k6 (f140 7) 19 o140s6_0 o140s6_1
lemma o140_6 : (((r140).drop 6).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 6).take 1) (by decide +kernel) o140s6
lemma o140_7 : (((r140).drop 7).take 1).all (f140 8) = true := by decide +kernel
def o140k8 : List St := (((r140).drop 8).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s8_0 : ((o140k8).take 19).all (f140 7) = true := by decide +kernel
lemma o140s8_1 : ((o140k8).drop 19).all (f140 7) = true := by decide +kernel
lemma o140s8 : (o140k8).all (f140 7) = true :=
  all_first o140k8 (f140 7) 19 o140s8_0 o140s8_1
lemma o140_8 : (((r140).drop 8).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 8).take 1) (by decide +kernel) o140s8
lemma o140_9 : (((r140).drop 9).take 1).all (f140 8) = true := by decide +kernel
def o140k10 : List St := (((r140).drop 10).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s10_0 : ((o140k10).take 9).all (f140 7) = true := by decide +kernel
lemma o140s10_1 : ((o140k10).drop 9).all (f140 7) = true := by decide +kernel
lemma o140s10 : (o140k10).all (f140 7) = true :=
  all_first o140k10 (f140 7) 9 o140s10_0 o140s10_1
lemma o140_10 : (((r140).drop 10).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 10).take 1) (by decide +kernel) o140s10
lemma o140_11 : (((r140).drop 11).take 1).all (f140 8) = true := by decide +kernel
def o140k12 : List St := (((r140).drop 12).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s12_0 : ((o140k12).take 12).all (f140 7) = true := by decide +kernel
lemma o140s12_1 : (((o140k12).drop 12).take 3).all (f140 7) = true := by decide +kernel
lemma o140s12_2 : ((o140k12).drop 15).all (f140 7) = true := by decide +kernel
lemma o140s12 : (o140k12).all (f140 7) = true :=
  all_first o140k12 (f140 7) 12 o140s12_0 (all_next o140k12 (f140 7) 12 3 o140s12_1 o140s12_2)
lemma o140_12 : (((r140).drop 12).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 12).take 1) (by decide +kernel) o140s12
lemma o140_13 : (((r140).drop 13).take 1).all (f140 8) = true := by decide +kernel
lemma o140_14 : (((r140).drop 14).take 1).all (f140 8) = true := by decide +kernel
lemma o140_15 : (((r140).drop 15).take 1).all (f140 8) = true := by decide +kernel
def o140k16 : List St := (((r140).drop 16).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s16_0 : ((o140k16).take 18).all (f140 7) = true := by decide +kernel
lemma o140s16_1 : ((o140k16).drop 18).all (f140 7) = true := by decide +kernel
lemma o140s16 : (o140k16).all (f140 7) = true :=
  all_first o140k16 (f140 7) 18 o140s16_0 o140s16_1
lemma o140_16 : (((r140).drop 16).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 16).take 1) (by decide +kernel) o140s16
lemma o140_17 : (((r140).drop 17).take 1).all (f140 8) = true := by decide +kernel
def o140k18 : List St := (((r140).drop 18).take 1).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s18_0 : ((o140k18).take 18).all (f140 7) = true := by decide +kernel
lemma o140s18_1 : ((o140k18).drop 18).all (f140 7) = true := by decide +kernel
lemma o140s18 : (o140k18).all (f140 7) = true :=
  all_first o140k18 (f140 7) 18 o140s18_0 o140s18_1
lemma o140_18 : (((r140).drop 18).take 1).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 (((r140).drop 18).take 1) (by decide +kernel) o140s18
lemma o140_19 : (((r140).drop 19).take 1).all (f140 8) = true := by decide +kernel
lemma o140_20 : (((r140).drop 20).take 1).all (f140 8) = true := by decide +kernel
lemma o140_21 : (((r140).drop 21).take 1).all (f140 8) = true := by decide +kernel
lemma o140_22 : (((r140).drop 22).take 1).all (f140 8) = true := by decide +kernel
lemma o140_23 : (((r140).drop 23).take 1).all (f140 8) = true := by decide +kernel
def o140k24 : List St := ((r140).drop 24).flatMap (kidsL true 25082032151 m140 0 7)
lemma o140s24_0 : ((o140k24).take 13).all (f140 7) = true := by decide +kernel
lemma o140s24_1 : (((o140k24).drop 13).take 16).all (f140 7) = true := by decide +kernel
lemma o140s24_2 : ((o140k24).drop 29).all (f140 7) = true := by decide +kernel
lemma o140s24 : (o140k24).all (f140 7) = true :=
  all_first o140k24 (f140 7) 13 o140s24_0 (all_next o140k24 (f140 7) 13 16 o140s24_1 o140s24_2)
lemma o140_24 : ((r140).drop 24).all (f140 8) = true :=
  expand_refute true 25082032151 4412411925 20669620226 m140 0 5 ((r140).drop 24) (by decide +kernel) o140s24
lemma o140 : (r140).all (f140 8) = true :=
  all_first r140 (f140 8) 1 o140_0 (all_next r140 (f140 8) 1 1 o140_1 (all_next r140 (f140 8) 2 1 o140_2 (all_next r140 (f140 8) 3 1 o140_3 (all_next r140 (f140 8) 4 1 o140_4 (all_next r140 (f140 8) 5 1 o140_5 (all_next r140 (f140 8) 6 1 o140_6 (all_next r140 (f140 8) 7 1 o140_7 (all_next r140 (f140 8) 8 1 o140_8 (all_next r140 (f140 8) 9 1 o140_9 (all_next r140 (f140 8) 10 1 o140_10 (all_next r140 (f140 8) 11 1 o140_11 (all_next r140 (f140 8) 12 1 o140_12 (all_next r140 (f140 8) 13 1 o140_13 (all_next r140 (f140 8) 14 1 o140_14 (all_next r140 (f140 8) 15 1 o140_15 (all_next r140 (f140 8) 16 1 o140_16 (all_next r140 (f140 8) 17 1 o140_17 (all_next r140 (f140 8) 18 1 o140_18 (all_next r140 (f140 8) 19 1 o140_19 (all_next r140 (f140 8) 20 1 o140_20 (all_next r140 (f140 8) 21 1 o140_21 (all_next r140 (f140 8) 22 1 o140_22 (all_next r140 (f140 8) 23 1 o140_23 o140_24)))))))))))))))))))))))
lemma s140 : SubR 25082032151 8 := pSub c140 ball_nil o140
lemma s141 : SubR 32715694110 8 :=
  permSubRefuteBy [(30,33),(24,27),(12,15),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s140
lemma s142 : SubR 42530402343 7 :=
  permSubRefuteBy [(21,22),(3,4),(0,4),(22,35),(21,32),(20,31),(18,30),(3,15),(0,29),(15,26),(0,16),(0,14),(2,25),(4,24),(3,17),(0,13),(4,9),(4,5),(1,3),(2,10),(1,8),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s105
lemma s143 : SubR 63250341946 7 :=
  permSubRefuteBy [(13,35),(7,31),(7,34),(7,12),(12,30),(0,13),(1,6),(7,15),(6,33),(3,15),(3,29),(9,13),(12,28),(9,27),(1,25),(7,17),(6,16),(3,14),(0,32),(2,3),(2,5),(1,8),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s124
def l144 : List (ℕ × ℕ) := [(30534649600,7),(436315776,6),(23991420288,6)]
def g144 : ℕ := 0x20820
def b144 : ℕ := 0x21860
def m144 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w144 : List W := mkIw 32715696000 4529882112 l144
lemma s144 : SubR 32715696000 7 :=
  eSub 32715696000 4529882112 28185813888 m144 g144 b144 7 l144 w144 (by decide +kernel) (ball_cons s97 (ball_cons s15 (ball_cons s34 ball_nil))) (by decide +kernel)
lemma s145 : SubR 63250345600 7 :=
  permSubRefuteBy [(1,13),(13,35),(7,31),(7,34),(0,13),(7,30),(7,12),(1,33),(13,29),(9,13),(12,28),(1,2),(0,32),(9,14),(7,27),(7,8),(6,25),(3,17),(2,16),(1,11),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s124
def l146 : List (ℕ × ℕ) := [(47244823340,8),(47982840620,7),(47983020800,7),(738380588,7),(47983018028,7)]
def g146 : ℕ := 0x20820820
def b146 : ℕ := 0x21861860
def m146 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w146 : List W := mkIw 47983020844 5033330700 l146
abbrev f146 := fnN true 47983020844 5033330700 42949690144 m146 g146
abbrev r146 := rsN m146 g146 b146 8 w146
lemma c146 : chkN 47983020844 5033330700 42949690144 m146 g146 b146 8 l146 w146 = true := by decide +kernel
lemma o146_0 : ((r146).take 3).all (f146 8) = true := by decide +kernel
lemma o146_1 : ((r146).drop 3).all (f146 8) = true := by decide +kernel
lemma o146 : (r146).all (f146 8) = true :=
  all_first r146 (f146 8) 3 o146_0 o146_1
lemma s146 : SubR 47983020844 8 := pSub c146 (ball_cons s77 (ball_cons s91 (ball_cons s98 (ball_cons s60 (ball_cons s95 ball_nil))))) o146
lemma s147 : SubR 25087968704 8 :=
  permSubRefuteBy [(13,17),(14,16),(14,34),(14,29),(14,26),(13,32),(13,23),(13,20),(17,31),(16,30),(14,24),(13,18),(4,5),(1,2),(5,10),(4,8),(2,7),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma s148 : SubR 31632656192 8 :=
  permSubRefuteBy [(13,17),(16,34),(17,25),(16,29),(25,33),(16,26),(13,32),(14,19),(13,23),(19,30),(13,20),(17,27),(16,24),(14,21),(13,18),(1,4),(1,5),(1,2),(5,10),(4,9),(2,8),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma s149 : SubR 65446874880 8 :=
  permSubRefuteBy [(13,16),(16,17),(14,25),(26,29),(25,35),(13,19),(20,23),(19,34),(17,33),(16,32),(14,27),(13,21),(1,2),(1,5),(5,11),(4,10),(2,9),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma s150 : SubR 27269531225 7 :=
  permSubRefuteBy [(5,13),(1,11),(11,17),(2,7),(7,8),(5,14),(17,34),(2,33),(14,30),(13,28),(1,27),(11,24),(2,3),(8,22),(7,21),(3,15),(5,18),(0,1),(3,6),(2,10),(1,4),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s151 : SubR 25088061440 7 :=
  permSubRefuteBy [(30,33),(24,27),(8,10),(7,8),(8,9),(7,22),(7,15),(10,20),(9,19),(8,18),(7,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s144
lemma s152 : SubR 32723558400 7 :=
  permSubRefuteBy [(10,22),(9,21),(8,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s144
lemma s153 : SubR 27269633600 7 :=
  permSubRefuteBy [(20,34),(23,33),(14,23),(17,20),(12,17),(23,28),(14,32),(12,35),(20,27),(18,30),(17,24),(11,12),(14,22),(6,12),(11,21),(5,6),(8,16),(0,6),(5,15),(2,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135
def l154 : List (ℕ × ℕ) := [(15179385,9),(7190235,8),(13581555,8),(241338,7),(13578291,7),(15441978,7),(7190208,7),(15445632,7)]
def g154 : ℕ := 0x820820820820
def b154 : ℕ := 0x8a28a28a1860
def m154 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w154 : List W := mkIw 15711995 4365401 l154
abbrev f154 := fnN true 15711995 4365401 11346594 m154 g154
abbrev r154 := rsN m154 g154 b154 9 w154
lemma c154 : chkN 15711995 4365401 11346594 m154 g154 b154 9 l154 w154 = true := by decide +kernel
def o154k0 : List St := ((r154).take 1).flatMap (kidsL true 15711995 m154 g154 8)
lemma o154s0_0 : ((o154k0).take 4).all (f154 8) = true := by decide +kernel
lemma o154s0_1 : (((o154k0).drop 4).take 1).all (f154 8) = true := by decide +kernel
lemma o154s0_2 : (((o154k0).drop 5).take 8).all (f154 8) = true := by decide +kernel
lemma o154s0_3 : ((o154k0).drop 13).all (f154 8) = true := by decide +kernel
lemma o154s0 : (o154k0).all (f154 8) = true :=
  all_first o154k0 (f154 8) 4 o154s0_0 (all_next o154k0 (f154 8) 4 1 o154s0_1 (all_next o154k0 (f154 8) 5 8 o154s0_2 o154s0_3))
lemma o154_0 : ((r154).take 1).all (f154 9) = true :=
  expand_refute true 15711995 4365401 11346594 m154 g154 6 ((r154).take 1) (by decide +kernel) o154s0
lemma o154_1 : (((r154).drop 1).take 3).all (f154 9) = true := by decide +kernel
def o154k2 : List St := ((r154).drop 4).flatMap (kidsL true 15711995 m154 g154 8)
lemma o154s2_0 : ((o154k2).take 13).all (f154 8) = true := by decide +kernel
lemma o154s2_1 : ((o154k2).drop 13).all (f154 8) = true := by decide +kernel
lemma o154s2 : (o154k2).all (f154 8) = true :=
  all_first o154k2 (f154 8) 13 o154s2_0 o154s2_1
lemma o154_2 : ((r154).drop 4).all (f154 9) = true :=
  expand_refute true 15711995 4365401 11346594 m154 g154 6 ((r154).drop 4) (by decide +kernel) o154s2
lemma o154 : (r154).all (f154 9) = true :=
  all_first r154 (f154 9) 1 o154_0 (all_next r154 (f154 9) 1 3 o154_1 o154_2)
lemma s154 : SubR 15711995 9 := pSub c154 (ball_cons s108 (ball_cons s104 (ball_cons s107 (ball_cons s38 (ball_cons s39 (ball_cons s41 (ball_cons s42 (ball_cons s44 ball_nil)))))))) o154
def l155 : List (ℕ × ℕ) := [(195567,8),(771943342,8),(738380588,7)]
def g155 : ℕ := 0x20820
def b155 : ℕ := 0x21820
def m155 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w155 : List W := mkIw 788724719 788699213 l155
abbrev f155 := fnN true 788724719 788699213 25506 m155 g155
abbrev r155 := rsN m155 g155 b155 8 w155
lemma c155 : chkN 788724719 788699213 25506 m155 g155 b155 8 l155 w155 = true := by decide +kernel
def o155k : List St := (r155).flatMap (kidsL true 788724719 m155 g155 7)
lemma o155e_0 : ((o155k).take 15).all (f155 7) = true := by decide +kernel
lemma o155e_1 : ((o155k).drop 15).all (f155 7) = true := by decide +kernel
lemma o155e : (o155k).all (f155 7) = true :=
  all_first o155k (f155 7) 15 o155e_0 o155e_1
lemma o155 : (r155).all (f155 8) = true :=
  expand_refute true 788724719 788699213 25506 m155 g155 5 (r155) (by decide +kernel) o155e
lemma s155 : SubR 788724719 8 := pSub c155 (ball_cons s102 (ball_cons s110 (ball_cons s60 ball_nil))) o155
def l156 : List (ℕ × ℕ) := [(973319866,9),(453097179,8),(855850227,8),(855846963,7),(453097152,7),(241338,7),(452986587,7),(855641331,7),(233016,6),(939527736,6)]
def g156 : ℕ := 0x820820820820820
def b156 : ℕ := 0x8e38a28a28a1860
def m156 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w156 : List W := mkIw 990101243 721591385 l156
abbrev f156 := fnN true 990101243 721591385 268509858 m156 g156
abbrev r156 := rsN m156 g156 b156 9 w156
lemma c156 : chkN 990101243 721591385 268509858 m156 g156 b156 9 l156 w156 = true := by decide +kernel
lemma o156_0 : ((r156).take 1).all (f156 9) = true := by decide +kernel
lemma o156_1 : (((r156).drop 1).take 1).all (f156 9) = true := by decide +kernel
lemma o156_2 : (((r156).drop 2).take 1).all (f156 9) = true := by decide +kernel
lemma o156_3 : (((r156).drop 3).take 1).all (f156 9) = true := by decide +kernel
def o156k4 : List St := ((r156).drop 4).flatMap (kidsL true 990101243 m156 g156 8)
lemma o156s4_0 : ((o156k4).take 13).all (f156 8) = true := by decide +kernel
lemma o156s4_1 : ((o156k4).drop 13).all (f156 8) = true := by decide +kernel
lemma o156s4 : (o156k4).all (f156 8) = true :=
  all_first o156k4 (f156 8) 13 o156s4_0 o156s4_1
lemma o156_4 : ((r156).drop 4).all (f156 9) = true :=
  expand_refute true 990101243 721591385 268509858 m156 g156 6 ((r156).drop 4) (by decide +kernel) o156s4
lemma o156 : (r156).all (f156 9) = true :=
  all_first r156 (f156 9) 1 o156_0 (all_next r156 (f156 9) 1 1 o156_1 (all_next r156 (f156 9) 2 1 o156_2 (all_next r156 (f156 9) 3 1 o156_3 o156_4)))
lemma s156 : SubR 990101243 9 := pSub c156 (ball_cons s112 (ball_cons s109 (ball_cons s111 (ball_cons s51 (ball_cons s55 (ball_cons s38 (ball_cons s49 (ball_cons s50 (ball_cons s2 (ball_cons s12 ball_nil)))))))))) o156
def l157 : List (ℕ × ℕ) := [(903089525,9),(385877463,7),(855641331,7),(369100182,6),(323747859,6),(374865942,6),(323749056,6)]
def g157 : ℕ := 0x20820820820
def b157 : ℕ := 0x238e38e28a0
def m157 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w157 : List W := mkIw 937168375 658508885 l157
abbrev f157 := fnN true 937168375 658508885 278659490 m157 g157
abbrev r157 := rsN m157 g157 b157 9 w157
lemma c157 : chkN 937168375 658508885 278659490 m157 g157 b157 9 l157 w157 = true := by decide +kernel
lemma o157_0 : ((r157).take 2).all (f157 9) = true := by decide +kernel
lemma o157_1 : ((r157).drop 2).all (f157 9) = true := by decide +kernel
lemma o157 : (r157).all (f157 9) = true :=
  all_first r157 (f157 9) 2 o157_0 o157_1
lemma s157 : SubR 937168375 9 := pSub c157 (ball_cons s114 (ball_cons s48 (ball_cons s50 (ball_cons s8 (ball_cons s17 (ball_cons s18 (ball_cons s22 ball_nil))))))) o157
lemma s158 : SubR 1005326075 9 :=
  permSubRefuteBy [(26,27),(20,21),(8,9),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
def l159 : List (ℕ × ℕ) := [(460175040,9),(426088025,8),(7190235,8),(323825683,7),(6657625,7),(452986587,7),(425985625,7),(436209306,6),(323747859,6),(443023386,6)]
def g159 : ℕ := 0x820820820820820
def b159 : ℕ := 0x8e38e28a28a1860
def m159 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w159 : List W := mkIw 460175067 188781657 l159
abbrev f159 := fnN true 460175067 188781657 271393410 m159 g159
abbrev r159 := rsN m159 g159 b159 9 w159
lemma c159 : chkN 460175067 188781657 271393410 m159 g159 b159 9 l159 w159 = true := by decide +kernel
lemma o159_0 : ((r159).take 3).all (f159 9) = true := by decide +kernel
lemma o159_1 : ((r159).drop 3).all (f159 9) = true := by decide +kernel
lemma o159 : (r159).all (f159 9) = true :=
  all_first r159 (f159 9) 3 o159_0 o159_1
lemma s159 : SubR 460175067 9 := pSub c159 (ball_cons s119 (ball_cons s122 (ball_cons s104 (ball_cons s62 (ball_cons s45 (ball_cons s49 (ball_cons s61 (ball_cons s9 (ball_cons s17 (ball_cons s19 ball_nil)))))))))) o159
lemma s160 : SubR 869219571 9 :=
  permSubRefuteBy [(27,29),(21,23),(15,17),(3,11),(3,9),(4,10),(3,5),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
def l161 : List (ℕ × ℕ) := [(31138633565,8),(16106189775,8),(24696157655,8),(32212379550,8),(31138633536,7),(13958697805,7),(13958697792,6),(22548665664,6)]
def g161 : ℕ := 0x820820820820
def b161 : ℕ := 0x8e38a2861861
def m161 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w161 : List W := mkIw 33286125535 4295005277 l161
abbrev f161 := fnN true 33286125535 4295005277 28991120258 m161 g161
abbrev r161 := rsN m161 g161 b161 9 w161
lemma c161 : chkN 33286125535 4295005277 28991120258 m161 g161 b161 9 l161 w161 = true := by decide +kernel
lemma o161_0 : ((r161).take 1).all (f161 9) = true := by decide +kernel
lemma o161_1 : (((r161).drop 1).take 1).all (f161 9) = true := by decide +kernel
lemma o161_2 : (((r161).drop 2).take 1).all (f161 9) = true := by decide +kernel
lemma o161_3 : (((r161).drop 3).take 2).all (f161 9) = true := by decide +kernel
lemma o161_4 : (((r161).drop 5).take 1).all (f161 9) = true := by decide +kernel
lemma o161_5 : (((r161).drop 6).take 1).all (f161 9) = true := by decide +kernel
lemma o161_6 : (((r161).drop 7).take 1).all (f161 9) = true := by decide +kernel
lemma o161_7 : (((r161).drop 8).take 2).all (f161 9) = true := by decide +kernel
lemma o161_8 : (((r161).drop 10).take 3).all (f161 9) = true := by decide +kernel
lemma o161_9 : (((r161).drop 13).take 3).all (f161 9) = true := by decide +kernel
lemma o161_10 : (((r161).drop 16).take 1).all (f161 9) = true := by decide +kernel
lemma o161_11 : (((r161).drop 17).take 1).all (f161 9) = true := by decide +kernel
lemma o161_12 : (((r161).drop 18).take 1).all (f161 9) = true := by decide +kernel
def o161k13 : List St := (((r161).drop 19).take 1).flatMap (kidsL true 33286125535 m161 g161 8)
lemma o161s13_0 : ((o161k13).take 3).all (f161 8) = true := by decide +kernel
lemma o161s13_1 : (((o161k13).drop 3).take 3).all (f161 8) = true := by decide +kernel
lemma o161s13_2 : (((o161k13).drop 6).take 5).all (f161 8) = true := by decide +kernel
lemma o161s13_3 : (((o161k13).drop 11).take 4).all (f161 8) = true := by decide +kernel
lemma o161s13_4 : (((o161k13).drop 15).take 1).all (f161 8) = true := by decide +kernel
lemma o161s13_5 : (((o161k13).drop 16).take 2).all (f161 8) = true := by decide +kernel
lemma o161s13_6 : (((o161k13).drop 18).take 2).all (f161 8) = true := by decide +kernel
lemma o161s13_7 : (((o161k13).drop 20).take 3).all (f161 8) = true := by decide +kernel
lemma o161s13_8 : (((o161k13).drop 23).take 1).all (f161 8) = true := by decide +kernel
lemma o161s13_9 : (((o161k13).drop 24).take 3).all (f161 8) = true := by decide +kernel
lemma o161s13_10 : (((o161k13).drop 27).take 2).all (f161 8) = true := by decide +kernel
lemma o161s13_11 : (((o161k13).drop 29).take 2).all (f161 8) = true := by decide +kernel
def o161s13k12 : List St := (((o161k13).drop 31).take 1).flatMap (kidsL true 33286125535 m161 g161 7)
lemma o161s13s12_0 : ((o161s13k12).take 13).all (f161 7) = true := by decide +kernel
lemma o161s13s12_1 : ((o161s13k12).drop 13).all (f161 7) = true := by decide +kernel
lemma o161s13s12 : (o161s13k12).all (f161 7) = true :=
  all_first o161s13k12 (f161 7) 13 o161s13s12_0 o161s13s12_1
lemma o161s13_12 : (((o161k13).drop 31).take 1).all (f161 8) = true :=
  expand_refute true 33286125535 4295005277 28991120258 m161 g161 5 (((o161k13).drop 31).take 1) (by decide +kernel) o161s13s12
lemma o161s13_13 : (((o161k13).drop 32).take 5).all (f161 8) = true := by decide +kernel
lemma o161s13_14 : ((o161k13).drop 37).all (f161 8) = true := by decide +kernel
lemma o161s13 : (o161k13).all (f161 8) = true :=
  all_first o161k13 (f161 8) 3 o161s13_0 (all_next o161k13 (f161 8) 3 3 o161s13_1 (all_next o161k13 (f161 8) 6 5 o161s13_2 (all_next o161k13 (f161 8) 11 4 o161s13_3 (all_next o161k13 (f161 8) 15 1 o161s13_4 (all_next o161k13 (f161 8) 16 2 o161s13_5 (all_next o161k13 (f161 8) 18 2 o161s13_6 (all_next o161k13 (f161 8) 20 3 o161s13_7 (all_next o161k13 (f161 8) 23 1 o161s13_8 (all_next o161k13 (f161 8) 24 3 o161s13_9 (all_next o161k13 (f161 8) 27 2 o161s13_10 (all_next o161k13 (f161 8) 29 2 o161s13_11 (all_next o161k13 (f161 8) 31 1 o161s13_12 (all_next o161k13 (f161 8) 32 5 o161s13_13 o161s13_14)))))))))))))
lemma o161_13 : (((r161).drop 19).take 1).all (f161 9) = true :=
  expand_refute true 33286125535 4295005277 28991120258 m161 g161 6 (((r161).drop 19).take 1) (by decide +kernel) o161s13
lemma o161_14 : (((r161).drop 20).take 2).all (f161 9) = true := by decide +kernel
lemma o161_15 : (((r161).drop 22).take 1).all (f161 9) = true := by decide +kernel
def o161k16 : List St := (((r161).drop 23).take 1).flatMap (kidsL true 33286125535 m161 g161 8)
lemma o161s16_0 : ((o161k16).take 10).all (f161 8) = true := by decide +kernel
lemma o161s16_1 : (((o161k16).drop 10).take 5).all (f161 8) = true := by decide +kernel
lemma o161s16_2 : (((o161k16).drop 15).take 8).all (f161 8) = true := by decide +kernel
lemma o161s16_3 : ((o161k16).drop 23).all (f161 8) = true := by decide +kernel
lemma o161s16 : (o161k16).all (f161 8) = true :=
  all_first o161k16 (f161 8) 10 o161s16_0 (all_next o161k16 (f161 8) 10 5 o161s16_1 (all_next o161k16 (f161 8) 15 8 o161s16_2 o161s16_3))
lemma o161_16 : (((r161).drop 23).take 1).all (f161 9) = true :=
  expand_refute true 33286125535 4295005277 28991120258 m161 g161 6 (((r161).drop 23).take 1) (by decide +kernel) o161s16
lemma o161_17 : (((r161).drop 24).take 4).all (f161 9) = true := by decide +kernel
lemma o161_18 : (((r161).drop 28).take 1).all (f161 9) = true := by decide +kernel
def o161k19 : List St := ((r161).drop 29).flatMap (kidsL true 33286125535 m161 g161 8)
lemma o161s19_0 : ((o161k19).take 17).all (f161 8) = true := by decide +kernel
lemma o161s19_1 : ((o161k19).drop 17).all (f161 8) = true := by decide +kernel
lemma o161s19 : (o161k19).all (f161 8) = true :=
  all_first o161k19 (f161 8) 17 o161s19_0 o161s19_1
lemma o161_19 : ((r161).drop 29).all (f161 9) = true :=
  expand_refute true 33286125535 4295005277 28991120258 m161 g161 6 ((r161).drop 29) (by decide +kernel) o161s19
lemma o161 : (r161).all (f161 9) = true :=
  all_first r161 (f161 9) 1 o161_0 (all_next r161 (f161 9) 1 1 o161_1 (all_next r161 (f161 9) 2 1 o161_2 (all_next r161 (f161 9) 3 2 o161_3 (all_next r161 (f161 9) 5 1 o161_4 (all_next r161 (f161 9) 6 1 o161_5 (all_next r161 (f161 9) 7 1 o161_6 (all_next r161 (f161 9) 8 2 o161_7 (all_next r161 (f161 9) 10 3 o161_8 (all_next r161 (f161 9) 13 3 o161_9 (all_next r161 (f161 9) 16 1 o161_10 (all_next r161 (f161 9) 17 1 o161_11 (all_next r161 (f161 9) 18 1 o161_12 (all_next r161 (f161 9) 19 1 o161_13 (all_next r161 (f161 9) 20 2 o161_14 (all_next r161 (f161 9) 22 1 o161_15 (all_next r161 (f161 9) 23 1 o161_16 (all_next r161 (f161 9) 24 4 o161_17 (all_next r161 (f161 9) 28 1 o161_18 o161_19))))))))))))))))))
lemma s161 : SubR 33286125535 9 := pSub c161 (ball_cons s126 (ball_cons s124 (ball_cons s125 (ball_cons s127 (ball_cons s73 (ball_cons s74 (ball_cons s30 (ball_cons s31 ball_nil)))))))) o161
def l162 : List (ℕ × ℕ) := [(48318569325,9),(47244823340,8),(50465868783,8),(16106189775,8),(191406,7),(41875933671,7),(41876090919,7),(49392312366,7),(13958697792,6),(47244823296,6)]
def g162 : ℕ := 0x820820820820820
def b162 : ℕ := 0x8e38a28a2861860
def m162 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w162 : List W := mkIw 50466061295 4295137357 l162
abbrev f162 := fnN true 50466061295 4295137357 46170923938 m162 g162
abbrev r162 := rsN m162 g162 b162 9 w162
lemma c162 : chkN 50466061295 4295137357 46170923938 m162 g162 b162 9 l162 w162 = true := by decide +kernel
lemma o162_0 : ((r162).take 4).all (f162 9) = true := by decide +kernel
def o162k1 : List St := ((r162).drop 4).flatMap (kidsL true 50466061295 m162 g162 8)
lemma o162s1_0 : ((o162k1).take 3).all (f162 8) = true := by decide +kernel
lemma o162s1_1 : (((o162k1).drop 3).take 3).all (f162 8) = true := by decide +kernel
lemma o162s1_2 : (((o162k1).drop 6).take 2).all (f162 8) = true := by decide +kernel
lemma o162s1_3 : (((o162k1).drop 8).take 4).all (f162 8) = true := by decide +kernel
lemma o162s1_4 : ((o162k1).drop 12).all (f162 8) = true := by decide +kernel
lemma o162s1 : (o162k1).all (f162 8) = true :=
  all_first o162k1 (f162 8) 3 o162s1_0 (all_next o162k1 (f162 8) 3 3 o162s1_1 (all_next o162k1 (f162 8) 6 2 o162s1_2 (all_next o162k1 (f162 8) 8 4 o162s1_3 o162s1_4)))
lemma o162_1 : ((r162).drop 4).all (f162 9) = true :=
  expand_refute true 50466061295 4295137357 46170923938 m162 g162 6 ((r162).drop 4) (by decide +kernel) o162s1
lemma o162 : (r162).all (f162 9) = true :=
  all_first r162 (f162 9) 4 o162_0 o162_1
lemma s162 : SubR 50466061295 9 := pSub c162 (ball_cons s128 (ball_cons s77 (ball_cons s123 (ball_cons s124 (ball_cons s37 (ball_cons s69 (ball_cons s71 (ball_cons s72 (ball_cons s30 (ball_cons s32 ball_nil)))))))))) o162
lemma s163 : SubR 59056029175 9 :=
  permSubRefuteBy [(33,34),(9,16),(11,17),(9,15),(9,10),(8,14),(7,13),(6,12),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
def l164 : List (ℕ × ℕ) := [(32212379550,8),(32220241950,8)]
def g164 : ℕ := 0x820
def b164 : ℕ := 0x820
def m164 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w164 : List W := mkIw 32220243870 4299195420 l164
abbrev f164 := fnN true 32220243870 4299195420 27921048450 m164 g164
abbrev r164 := rsN m164 g164 b164 8 w164
lemma c164 : chkN 32220243870 4299195420 27921048450 m164 g164 b164 8 l164 w164 = true := by decide +kernel
lemma o164_0 : ((r164).take 1).all (f164 8) = true := by decide +kernel
lemma o164_1 : (((r164).drop 1).take 1).all (f164 8) = true := by decide +kernel
lemma o164_2 : (((r164).drop 2).take 1).all (f164 8) = true := by decide +kernel
lemma o164_3 : ((r164).drop 3).all (f164 8) = true := by decide +kernel
lemma o164 : (r164).all (f164 8) = true :=
  all_first r164 (f164 8) 1 o164_0 (all_next r164 (f164 8) 1 1 o164_1 (all_next r164 (f164 8) 2 1 o164_2 o164_3))
lemma s164 : SubR 32220243870 8 := pSub c164 (ball_cons s127 (ball_cons s129 ball_nil)) o164
def l165 : List (ℕ × ℕ) := [(48318569325,9),(47244823340,8),(11983725,8),(13958697805,7),(11717420,7),(39738149221,7),(39738298405,7),(47256354860,7),(47244643116,6),(13958697792,6),(47244823296,6)]
def g165 : ℕ := 0x20820820820820820
def b165 : ℕ := 0x238e38a28a28a1860
def m165 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w165 : List W := mkIw 48330365805 4295137357 l165
abbrev f165 := fnN true 48330365805 4295137357 44035228448 m165 g165
abbrev r165 := rsN m165 g165 b165 9 w165
lemma c165 : chkN 48330365805 4295137357 44035228448 m165 g165 b165 9 l165 w165 = true := by decide +kernel
lemma o165_0 : ((r165).take 1).all (f165 9) = true := by decide +kernel
def o165k1 : List St := (((r165).drop 1).take 1).flatMap (kidsL true 48330365805 m165 g165 8)
lemma o165s1_0 : ((o165k1).take 8).all (f165 8) = true := by decide +kernel
lemma o165s1_1 : (((o165k1).drop 8).take 4).all (f165 8) = true := by decide +kernel
lemma o165s1_2 : ((o165k1).drop 12).all (f165 8) = true := by decide +kernel
lemma o165s1 : (o165k1).all (f165 8) = true :=
  all_first o165k1 (f165 8) 8 o165s1_0 (all_next o165k1 (f165 8) 8 4 o165s1_1 o165s1_2)
lemma o165_1 : (((r165).drop 1).take 1).all (f165 9) = true :=
  expand_refute true 48330365805 4295137357 44035228448 m165 g165 6 (((r165).drop 1).take 1) (by decide +kernel) o165s1
lemma o165_2 : (((r165).drop 2).take 2).all (f165 9) = true := by decide +kernel
def o165k3 : List St := ((r165).drop 4).flatMap (kidsL true 48330365805 m165 g165 8)
lemma o165s3_0 : ((o165k3).take 5).all (f165 8) = true := by decide +kernel
lemma o165s3_1 : (((o165k3).drop 5).take 3).all (f165 8) = true := by decide +kernel
lemma o165s3_2 : (((o165k3).drop 8).take 2).all (f165 8) = true := by decide +kernel
lemma o165s3_3 : (((o165k3).drop 10).take 1).all (f165 8) = true := by decide +kernel
lemma o165s3_4 : (((o165k3).drop 11).take 1).all (f165 8) = true := by decide +kernel
lemma o165s3_5 : (((o165k3).drop 12).take 8).all (f165 8) = true := by decide +kernel
lemma o165s3_6 : ((o165k3).drop 20).all (f165 8) = true := by decide +kernel
lemma o165s3 : (o165k3).all (f165 8) = true :=
  all_first o165k3 (f165 8) 5 o165s3_0 (all_next o165k3 (f165 8) 5 3 o165s3_1 (all_next o165k3 (f165 8) 8 2 o165s3_2 (all_next o165k3 (f165 8) 10 1 o165s3_3 (all_next o165k3 (f165 8) 11 1 o165s3_4 (all_next o165k3 (f165 8) 12 8 o165s3_5 o165s3_6)))))
lemma o165_3 : ((r165).drop 4).all (f165 9) = true :=
  expand_refute true 48330365805 4295137357 44035228448 m165 g165 6 ((r165).drop 4) (by decide +kernel) o165s3
lemma o165 : (r165).all (f165 9) = true :=
  all_first r165 (f165 9) 1 o165_0 (all_next r165 (f165 9) 1 1 o165_1 (all_next r165 (f165 9) 2 2 o165_2 o165_3))
lemma s165 : SubR 48330365805 9 := pSub c165 (ball_cons s128 (ball_cons s77 (ball_cons s106 (ball_cons s74 (ball_cons s46 (ball_cons s80 (ball_cons s81 (ball_cons s82 (ball_cons s27 (ball_cons s30 (ball_cons s32 ball_nil))))))))))) o165
def l166 : List (ℕ × ℕ) := [(15179385,9),(26850203225,8),(52626398321,8),(60129775160,7),(52626395185,7),(60144451640,7),(26850203200,7),(60144455168,7)]
def g166 : ℕ := 0x820820820820
def b166 : ℕ := 0x8a28a28a1860
def m166 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w166 : List W := mkIw 61218463353 4365401 l166
abbrev f166 := fnN true 61218463353 4365401 61214097952 m166 g166
abbrev r166 := rsN m166 g166 b166 9 w166
lemma c166 : chkN 61218463353 4365401 61214097952 m166 g166 b166 9 l166 w166 = true := by decide +kernel
lemma o166_0 : ((r166).take 3).all (f166 9) = true := by decide +kernel
lemma o166_1 : (((r166).drop 3).take 1).all (f166 9) = true := by decide +kernel
def o166k2 : List St := ((r166).drop 4).flatMap (kidsL true 61218463353 m166 g166 8)
lemma o166s2_0 : ((o166k2).take 12).all (f166 8) = true := by decide +kernel
lemma o166s2_1 : ((o166k2).drop 12).all (f166 8) = true := by decide +kernel
lemma o166s2 : (o166k2).all (f166 8) = true :=
  all_first o166k2 (f166 8) 12 o166s2_0 o166s2_1
lemma o166_2 : ((r166).drop 4).all (f166 9) = true :=
  expand_refute true 61218463353 4365401 61214097952 m166 g166 6 ((r166).drop 4) (by decide +kernel) o166s2
lemma o166 : (r166).all (f166 9) = true :=
  all_first r166 (f166 9) 3 o166_0 (all_next r166 (f166 9) 3 1 o166_1 o166_2)
lemma s166 : SubR 61218463353 9 := pSub c166 (ball_cons s108 (ball_cons s134 (ball_cons s136 (ball_cons s79 (ball_cons s83 (ball_cons s85 (ball_cons s87 (ball_cons s88 ball_nil)))))))) o166
def l167 : List (ℕ × ℕ) := [(49073359725,8),(50465868783,8),(42530245095,8)]
def g167 : ℕ := 0x20820
def b167 : ℕ := 0x20820
def m167 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w167 : List W := mkIw 51254397935 5083498573 l167
lemma s167 : SubR 51254397935 8 :=
  eSub 51254397935 5083498573 46170899362 m167 g167 b167 8 l167 w167 (by decide +kernel) (ball_cons s138 (ball_cons s123 (ball_cons s137 ball_nil))) (by decide +kernel)
def l168 : List (ℕ × ℕ) := [(65431146300,9),(47982840620,7),(57982062006,7),(28353496730,7),(369100182,6),(47244643116,6),(23991420288,6)]
def g168 : ℕ := 0x20820820820
def b168 : ℕ := 0x238e38a28a0
def m168 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w168 : List W := mkIw 67612184510 5066722332 l168
abbrev f168 := fnN true 67612184510 5066722332 62545462178 m168 g168
abbrev r168 := rsN m168 g168 b168 9 w168
lemma c168 : chkN 67612184510 5066722332 62545462178 m168 g168 b168 9 l168 w168 = true := by decide +kernel
lemma o168_0 : ((r168).take 3).all (f168 9) = true := by decide +kernel
lemma o168_1 : ((r168).drop 3).all (f168 9) = true := by decide +kernel
lemma o168 : (r168).all (f168 9) = true :=
  all_first r168 (f168 9) 3 o168_0 o168_1
lemma s168 : SubR 67612184510 9 := pSub c168 (ball_cons s139 (ball_cons s91 (ball_cons s70 (ball_cons s89 (ball_cons s8 (ball_cons s27 (ball_cons s34 ball_nil))))))) o168
def l169 : List (ℕ × ℕ) := [(16106189775,8),(14176801600,7)]
def g169 : ℕ := 0x820
def b169 : ℕ := 0x860
def m169 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w169 : List W := mkIw 16357848015 4546662477 l169
abbrev f169 := fnN true 16357848015 4546662477 11811185538 m169 g169
abbrev r169 := rsN m169 g169 b169 8 w169
lemma c169 : chkN 16357848015 4546662477 11811185538 m169 g169 b169 8 l169 w169 = true := by decide +kernel
lemma o169 : (r169).all (f169 8) = true := by decide +kernel
lemma s169 : SubR 16357848015 8 := pSub c169 (ball_cons s124 (ball_cons s96 ball_nil)) o169
def l170 : List (ℕ × ℕ) := [(48318569325,9),(47983020844,9),(14176801600,7),(187245,7),(40349206885,7),(40349356069,7)]
def g170 : ℕ := 0x820820820
def b170 : ℕ := 0x8a28a2820
def m170 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w170 : List W := mkIw 49073544045 5050112077 l170
abbrev f170 := fnN true 49073544045 5050112077 44023431968 m170 g170
abbrev r170 := rsN m170 g170 b170 9 w170
lemma c170 : chkN 49073544045 5050112077 44023431968 m170 g170 b170 9 l170 w170 = true := by decide +kernel
def o170k : List St := (r170).flatMap (kidsL true 49073544045 m170 g170 8)
lemma o170e_0 : ((o170k).take 3).all (f170 8) = true := by decide +kernel
lemma o170e_1 : (((o170k).drop 3).take 1).all (f170 8) = true := by decide +kernel
lemma o170e_2 : (((o170k).drop 4).take 4).all (f170 8) = true := by decide +kernel
lemma o170e_3 : ((o170k).drop 8).all (f170 8) = true := by decide +kernel
lemma o170e : (o170k).all (f170 8) = true :=
  all_first o170k (f170 8) 3 o170e_0 (all_next o170k (f170 8) 3 1 o170e_1 (all_next o170k (f170 8) 4 4 o170e_2 o170e_3))
lemma o170 : (r170).all (f170 9) = true :=
  expand_refute true 49073544045 5050112077 44023431968 m170 g170 6 (r170) (by decide +kernel) o170e
lemma s170 : SubR 49073544045 9 := pSub c170 (ball_cons s128 (ball_cons s146 (ball_cons s96 (ball_cons s36 (ball_cons s90 (ball_cons s94 ball_nil)))))) o170
def l171 : List (ℕ × ℕ) := [(973319866,9),(63250341946,8),(63250345600,8),(60129775160,7),(61069069880,7),(28353496730,7),(54525955250,7),(839065650,6),(436315776,6)]
def g171 : ℕ := 0x20820820820820
def b171 : ℕ := 0x238e28a28a1860
def m171 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w171 : List W := mkIw 63250345658 704810008 l171
abbrev f171 := fnN true 63250345658 704810008 62545535650 m171 g171
abbrev r171 := rsN m171 g171 b171 9 w171
lemma c171 : chkN 63250345658 704810008 62545535650 m171 g171 b171 9 l171 w171 = true := by decide +kernel
lemma o171_0 : ((r171).take 3).all (f171 9) = true := by decide +kernel
def o171k1 : List St := (((r171).drop 3).take 1).flatMap (kidsL true 63250345658 m171 g171 8)
lemma o171s1_0 : ((o171k1).take 3).all (f171 8) = true := by decide +kernel
def o171s1k1 : List St := (((o171k1).drop 3).take 1).flatMap (kidsL true 63250345658 m171 g171 7)
lemma o171s1s1_0 : ((o171s1k1).take 5).all (f171 7) = true := by decide +kernel
lemma o171s1s1_1 : ((o171s1k1).drop 5).all (f171 7) = true := by decide +kernel
lemma o171s1s1 : (o171s1k1).all (f171 7) = true :=
  all_first o171s1k1 (f171 7) 5 o171s1s1_0 o171s1s1_1
lemma o171s1_1 : (((o171k1).drop 3).take 1).all (f171 8) = true :=
  expand_refute true 63250345658 704810008 62545535650 m171 g171 5 (((o171k1).drop 3).take 1) (by decide +kernel) o171s1s1
lemma o171s1_2 : (((o171k1).drop 4).take 2).all (f171 8) = true := by decide +kernel
lemma o171s1_3 : (((o171k1).drop 6).take 2).all (f171 8) = true := by decide +kernel
lemma o171s1_4 : ((o171k1).drop 8).all (f171 8) = true := by decide +kernel
lemma o171s1 : (o171k1).all (f171 8) = true :=
  all_first o171k1 (f171 8) 3 o171s1_0 (all_next o171k1 (f171 8) 3 1 o171s1_1 (all_next o171k1 (f171 8) 4 2 o171s1_2 (all_next o171k1 (f171 8) 6 2 o171s1_3 o171s1_4)))
lemma o171_1 : (((r171).drop 3).take 1).all (f171 9) = true :=
  expand_refute true 63250345658 704810008 62545535650 m171 g171 6 (((r171).drop 3).take 1) (by decide +kernel) o171s1
def o171k2 : List St := ((r171).drop 4).flatMap (kidsL true 63250345658 m171 g171 8)
lemma o171s2_0 : ((o171k2).take 3).all (f171 8) = true := by decide +kernel
lemma o171s2_1 : (((o171k2).drop 3).take 4).all (f171 8) = true := by decide +kernel
lemma o171s2_2 : ((o171k2).drop 7).all (f171 8) = true := by decide +kernel
lemma o171s2 : (o171k2).all (f171 8) = true :=
  all_first o171k2 (f171 8) 3 o171s2_0 (all_next o171k2 (f171 8) 3 4 o171s2_1 o171s2_2)
lemma o171_2 : ((r171).drop 4).all (f171 9) = true :=
  expand_refute true 63250345658 704810008 62545535650 m171 g171 6 ((r171).drop 4) (by decide +kernel) o171s2
lemma o171 : (r171).all (f171 9) = true :=
  all_first r171 (f171 9) 3 o171_0 (all_next r171 (f171 9) 3 1 o171_1 o171_2)
lemma s171 : SubR 63250345658 9 := pSub c171 (ball_cons s112 (ball_cons s143 (ball_cons s145 (ball_cons s79 (ball_cons s93 (ball_cons s89 (ball_cons s92 (ball_cons s13 (ball_cons s15 ball_nil))))))))) o171
lemma s172 : SubR 62174531193 9 :=
  permSubRefuteBy [(17,29),(16,28),(15,27),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
def l173 : List (ℕ × ℕ) := [(25088061440,8),(32723558400,8),(22906490880,7),(323825664,6),(357912576,6),(22906404864,6)]
def g173 : ℕ := 0x820820820
def b173 : ℕ := 0x8a28a1820
def m173 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w173 : List W := mkIw 33814343680 4550856704 l173
abbrev f173 := fnN true 33814343680 4550856704 29263486976 m173 g173
abbrev r173 := rsN m173 g173 b173 8 w173
lemma c173 : chkN 33814343680 4550856704 29263486976 m173 g173 b173 8 l173 w173 = true := by decide +kernel
lemma o173_0 : ((r173).take 3).all (f173 8) = true := by decide +kernel
lemma o173_1 : ((r173).drop 3).all (f173 8) = true := by decide +kernel
lemma o173 : (r173).all (f173 8) = true :=
  all_first r173 (f173 8) 3 o173_0 o173_1
lemma s173 : SubR 33814343680 8 := pSub c173 (ball_cons s151 (ball_cons s152 (ball_cons s101 (ball_cons s23 (ball_cons s24 (ball_cons s35 ball_nil)))))) o173
lemma s174 : SubR 59993190400 8 :=
  permSubRefuteBy [(33,35),(27,29),(21,23),(15,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s173
def l175 : List (ℕ × ℕ) := [(426088025,8),(26850203225,8),(27269531225,8),(27269633600,8)]
def g175 : ℕ := 0x820820
def b175 : ℕ := 0x820820
def m175 : ℕ := Nat.sub (Nat.shiftLeft 1 80) 1
def w175 : List W := mkIw 27269633625 155227225 l175
lemma s175 : SubR 27269633625 8 :=
  eSub 27269633625 155227225 27114406400 m175 g175 b175 8 l175 w175 (by decide +kernel) (ball_cons s122 (ball_cons s134 (ball_cons s150 (ball_cons s153 ball_nil)))) (by decide +kernel)
lemma s176 : SubR 40359057765 8 :=
  permSubRefuteBy [(21,35),(22,32),(3,29),(4,26),(22,33),(22,23),(20,21),(20,34),(18,30),(4,27),(4,17),(3,14),(14,28),(0,24),(3,15),(3,11),(4,8),(8,16),(0,12),(4,9),(4,5),(2,3),(2,10),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s175
def l177 : List (ℕ × ℕ) := [(49073544045,10),(50466061295,10),(47983020844,9),(51254397935,9),(16357848015,9),(788724719,9),(42530245095,8),(42530402343,8),(14176801600,7),(47983020800,7)]
def g177 : ℕ := 0x820820820820820
def b177 : ℕ := 0x8e38a2861861820
def m177 : ℕ := Nat.sub (Nat.shiftLeft 1 154) 1
def w177 : List W := mkIw 51254590447 5083666509 l177
abbrev f177 := fnN true 51254590447 5083666509 46170923938 m177 g177
abbrev r177 := rsN m177 g177 b177 10 w177
lemma c177 : chkN 51254590447 5083666509 46170923938 m177 g177 b177 10 l177 w177 = true := by decide +kernel
lemma o177 : (r177).all (f177 10) = true := by decide +kernel
lemma s177 : SubR 51254590447 10 := pSub c177 (ball_cons s170 (ball_cons s162 (ball_cons s146 (ball_cons s167 (ball_cons s169 (ball_cons s155 (ball_cons s137 (ball_cons s142 (ball_cons s96 (ball_cons s98 ball_nil)))))))))) o177
def l178 : List (ℕ × ℕ) := [(51254590447,11),(67612184510,10),(460175067,10),(869219571,10),(1005326075,10),(990101243,10),(61218463353,10),(62174531193,10),(50466061295,10),(59056029175,10),(15711995,10),(63250345658,10),(48330365805,10),(33286125535,10),(1006882620,9),(903303221,9),(48318569325,9),(973319866,9),(65431146300,9),(47983020844,9),(920346678,9),(25087968704,9),(31632656192,9),(65446874880,9),(988520506,9),(460175040,9),(988524160,9),(1022611200,9),(903089525,9),(56922427445,9),(64440483900,9),(31146235712,9),(64440487680,9),(25082032151,9),(32715694110,9),(886259764,8),(47244823340,8),(55834791220,8),(22906406208,8),(56720624896,8),(40359057765,9),(51254397935,9),(59993190400,9),(16357848015,9),(788724719,9),(32220243870,9)]
def g178 : ℕ := 0x820820820820820820820820820820820820820820820820820820820820820820820
def b178 : ℕ := 0x9249249249659659649249249249249249249249249249248e38e38e38e38e38e38e2
def m178 : ℕ := Nat.sub (Nat.shiftLeft 1 323) 1
def w178 : List W := mkIw 68719476735 5087861853 l178
abbrev f178 := fnN true 68719476735 5087861853 63631614882 m178 g178
abbrev r178 := rsN m178 g178 b178 13 w178
lemma c178 : chkN 68719476735 5087861853 63631614882 m178 g178 b178 13 l178 w178 = true := by decide +kernel
lemma o178_0 : ((r178).take 3).all (f178 13) = true := by decide +kernel
lemma o178_1 : (((r178).drop 3).take 2).all (f178 13) = true := by decide +kernel
lemma o178_2 : (((r178).drop 5).take 1).all (f178 13) = true := by decide +kernel
def o178k3 : List St := (((r178).drop 6).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s3_0 : ((o178k3).take 12).all (f178 12) = true := by decide +kernel
lemma o178s3_1 : ((o178k3).drop 12).all (f178 12) = true := by decide +kernel
lemma o178s3 : (o178k3).all (f178 12) = true :=
  all_first o178k3 (f178 12) 12 o178s3_0 o178s3_1
lemma o178_3 : (((r178).drop 6).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 6).take 1) (by decide +kernel) o178s3
lemma o178_4 : (((r178).drop 7).take 8).all (f178 13) = true := by decide +kernel
def o178k5 : List St := (((r178).drop 15).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s5_0 : ((o178k5).take 4).all (f178 12) = true := by decide +kernel
lemma o178s5_1 : ((o178k5).drop 4).all (f178 12) = true := by decide +kernel
lemma o178s5 : (o178k5).all (f178 12) = true :=
  all_first o178k5 (f178 12) 4 o178s5_0 o178s5_1
lemma o178_5 : (((r178).drop 15).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 15).take 1) (by decide +kernel) o178s5
lemma o178_6 : (((r178).drop 16).take 1).all (f178 13) = true := by decide +kernel
def o178k7 : List St := (((r178).drop 17).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s7_0 : ((o178k7).take 5).all (f178 12) = true := by decide +kernel
lemma o178s7_1 : ((o178k7).drop 5).all (f178 12) = true := by decide +kernel
lemma o178s7 : (o178k7).all (f178 12) = true :=
  all_first o178k7 (f178 12) 5 o178s7_0 o178s7_1
lemma o178_7 : (((r178).drop 17).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 17).take 1) (by decide +kernel) o178s7
lemma o178_8 : (((r178).drop 18).take 2).all (f178 13) = true := by decide +kernel
def o178k9 : List St := (((r178).drop 20).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s9_0 : ((o178k9).take 7).all (f178 12) = true := by decide +kernel
lemma o178s9_1 : ((o178k9).drop 7).all (f178 12) = true := by decide +kernel
lemma o178s9 : (o178k9).all (f178 12) = true :=
  all_first o178k9 (f178 12) 7 o178s9_0 o178s9_1
lemma o178_9 : (((r178).drop 20).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 20).take 1) (by decide +kernel) o178s9
lemma o178_10 : (((r178).drop 21).take 3).all (f178 13) = true := by decide +kernel
lemma o178_11 : (((r178).drop 24).take 3).all (f178 13) = true := by decide +kernel
lemma o178_12 : (((r178).drop 27).take 1).all (f178 13) = true := by decide +kernel
def o178k13 : List St := (((r178).drop 28).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s13_0 : ((o178k13).take 6).all (f178 12) = true := by decide +kernel
lemma o178s13_1 : ((o178k13).drop 6).all (f178 12) = true := by decide +kernel
lemma o178s13 : (o178k13).all (f178 12) = true :=
  all_first o178k13 (f178 12) 6 o178s13_0 o178s13_1
lemma o178_13 : (((r178).drop 28).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 28).take 1) (by decide +kernel) o178s13
lemma o178_14 : (((r178).drop 29).take 1).all (f178 13) = true := by decide +kernel
def o178k15 : List St := (((r178).drop 30).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
def o178s15k0 : List St := ((o178k15).take 1).flatMap (kidsL true 68719476735 m178 g178 11)
lemma o178s15s0_0 : ((o178s15k0).take 8).all (f178 11) = true := by decide +kernel
lemma o178s15s0_1 : ((o178s15k0).drop 8).all (f178 11) = true := by decide +kernel
lemma o178s15s0 : (o178s15k0).all (f178 11) = true :=
  all_first o178s15k0 (f178 11) 8 o178s15s0_0 o178s15s0_1
lemma o178s15_0 : ((o178k15).take 1).all (f178 12) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 9 ((o178k15).take 1) (by decide +kernel) o178s15s0
lemma o178s15_1 : (((o178k15).drop 1).take 1).all (f178 12) = true := by decide +kernel
lemma o178s15_2 : (((o178k15).drop 2).take 1).all (f178 12) = true := by decide +kernel
lemma o178s15_3 : (((o178k15).drop 3).take 1).all (f178 12) = true := by decide +kernel
lemma o178s15_4 : (((o178k15).drop 4).take 1).all (f178 12) = true := by decide +kernel
def o178s15k5 : List St := (((o178k15).drop 5).take 1).flatMap (kidsL true 68719476735 m178 g178 11)
lemma o178s15s5_0 : ((o178s15k5).take 7).all (f178 11) = true := by decide +kernel
lemma o178s15s5_1 : ((o178s15k5).drop 7).all (f178 11) = true := by decide +kernel
lemma o178s15s5 : (o178s15k5).all (f178 11) = true :=
  all_first o178s15k5 (f178 11) 7 o178s15s5_0 o178s15s5_1
lemma o178s15_5 : (((o178k15).drop 5).take 1).all (f178 12) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 9 (((o178k15).drop 5).take 1) (by decide +kernel) o178s15s5
lemma o178s15_6 : (((o178k15).drop 6).take 4).all (f178 12) = true := by decide +kernel
lemma o178s15_7 : (((o178k15).drop 10).take 1).all (f178 12) = true := by decide +kernel
lemma o178s15_8 : ((o178k15).drop 11).all (f178 12) = true := by decide +kernel
lemma o178s15 : (o178k15).all (f178 12) = true :=
  all_first o178k15 (f178 12) 1 o178s15_0 (all_next o178k15 (f178 12) 1 1 o178s15_1 (all_next o178k15 (f178 12) 2 1 o178s15_2 (all_next o178k15 (f178 12) 3 1 o178s15_3 (all_next o178k15 (f178 12) 4 1 o178s15_4 (all_next o178k15 (f178 12) 5 1 o178s15_5 (all_next o178k15 (f178 12) 6 4 o178s15_6 (all_next o178k15 (f178 12) 10 1 o178s15_7 o178s15_8)))))))
lemma o178_15 : (((r178).drop 30).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 30).take 1) (by decide +kernel) o178s15
def o178k16 : List St := (((r178).drop 31).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s16_0 : ((o178k16).take 2).all (f178 12) = true := by decide +kernel
def o178s16k1 : List St := (((o178k16).drop 2).take 1).flatMap (kidsL true 68719476735 m178 g178 11)
lemma o178s16s1_0 : ((o178s16k1).take 5).all (f178 11) = true := by decide +kernel
lemma o178s16s1_1 : ((o178s16k1).drop 5).all (f178 11) = true := by decide +kernel
lemma o178s16s1 : (o178s16k1).all (f178 11) = true :=
  all_first o178s16k1 (f178 11) 5 o178s16s1_0 o178s16s1_1
lemma o178s16_1 : (((o178k16).drop 2).take 1).all (f178 12) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 9 (((o178k16).drop 2).take 1) (by decide +kernel) o178s16s1
lemma o178s16_2 : (((o178k16).drop 3).take 2).all (f178 12) = true := by decide +kernel
lemma o178s16_3 : ((o178k16).drop 5).all (f178 12) = true := by decide +kernel
lemma o178s16 : (o178k16).all (f178 12) = true :=
  all_first o178k16 (f178 12) 2 o178s16_0 (all_next o178k16 (f178 12) 2 1 o178s16_1 (all_next o178k16 (f178 12) 3 2 o178s16_2 o178s16_3))
lemma o178_16 : (((r178).drop 31).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 31).take 1) (by decide +kernel) o178s16
lemma o178_17 : (((r178).drop 32).take 2).all (f178 13) = true := by decide +kernel
def o178k18 : List St := (((r178).drop 34).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s18_0 : ((o178k18).take 9).all (f178 12) = true := by decide +kernel
lemma o178s18_1 : (((o178k18).drop 9).take 1).all (f178 12) = true := by decide +kernel
lemma o178s18_2 : ((o178k18).drop 10).all (f178 12) = true := by decide +kernel
lemma o178s18 : (o178k18).all (f178 12) = true :=
  all_first o178k18 (f178 12) 9 o178s18_0 (all_next o178k18 (f178 12) 9 1 o178s18_1 o178s18_2)
lemma o178_18 : (((r178).drop 34).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 34).take 1) (by decide +kernel) o178s18
lemma o178_19 : (((r178).drop 35).take 1).all (f178 13) = true := by decide +kernel
def o178k20 : List St := (((r178).drop 36).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s20_0 : ((o178k20).take 5).all (f178 12) = true := by decide +kernel
lemma o178s20_1 : ((o178k20).drop 5).all (f178 12) = true := by decide +kernel
lemma o178s20 : (o178k20).all (f178 12) = true :=
  all_first o178k20 (f178 12) 5 o178s20_0 o178s20_1
lemma o178_20 : (((r178).drop 36).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 36).take 1) (by decide +kernel) o178s20
lemma o178_21 : (((r178).drop 37).take 1).all (f178 13) = true := by decide +kernel
def o178k22 : List St := (((r178).drop 38).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s22_0 : ((o178k22).take 4).all (f178 12) = true := by decide +kernel
lemma o178s22_1 : ((o178k22).drop 4).all (f178 12) = true := by decide +kernel
lemma o178s22 : (o178k22).all (f178 12) = true :=
  all_first o178k22 (f178 12) 4 o178s22_0 o178s22_1
lemma o178_22 : (((r178).drop 38).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 38).take 1) (by decide +kernel) o178s22
def o178k23 : List St := (((r178).drop 39).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
def o178s23k0 : List St := ((o178k23).take 1).flatMap (kidsL true 68719476735 m178 g178 11)
lemma o178s23s0_0 : ((o178s23k0).take 4).all (f178 11) = true := by decide +kernel
lemma o178s23s0_1 : ((o178s23k0).drop 4).all (f178 11) = true := by decide +kernel
lemma o178s23s0 : (o178s23k0).all (f178 11) = true :=
  all_first o178s23k0 (f178 11) 4 o178s23s0_0 o178s23s0_1
lemma o178s23_0 : ((o178k23).take 1).all (f178 12) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 9 ((o178k23).take 1) (by decide +kernel) o178s23s0
lemma o178s23_1 : ((o178k23).drop 1).all (f178 12) = true := by decide +kernel
lemma o178s23 : (o178k23).all (f178 12) = true :=
  all_first o178k23 (f178 12) 1 o178s23_0 o178s23_1
lemma o178_23 : (((r178).drop 39).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 39).take 1) (by decide +kernel) o178s23
lemma o178_24 : (((r178).drop 40).take 1).all (f178 13) = true := by decide +kernel
def o178k25 : List St := (((r178).drop 41).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s25_0 : ((o178k25).take 6).all (f178 12) = true := by decide +kernel
lemma o178s25_1 : (((o178k25).drop 6).take 11).all (f178 12) = true := by decide +kernel
lemma o178s25_2 : ((o178k25).drop 17).all (f178 12) = true := by decide +kernel
lemma o178s25 : (o178k25).all (f178 12) = true :=
  all_first o178k25 (f178 12) 6 o178s25_0 (all_next o178k25 (f178 12) 6 11 o178s25_1 o178s25_2)
lemma o178_25 : (((r178).drop 41).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 41).take 1) (by decide +kernel) o178s25
lemma o178_26 : (((r178).drop 42).take 1).all (f178 13) = true := by decide +kernel
lemma o178_27 : (((r178).drop 43).take 1).all (f178 13) = true := by decide +kernel
lemma o178_28 : (((r178).drop 44).take 1).all (f178 13) = true := by decide +kernel
def o178k29 : List St := (((r178).drop 45).take 1).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s29_0 : ((o178k29).take 8).all (f178 12) = true := by decide +kernel
lemma o178s29_1 : ((o178k29).drop 8).all (f178 12) = true := by decide +kernel
lemma o178s29 : (o178k29).all (f178 12) = true :=
  all_first o178k29 (f178 12) 8 o178s29_0 o178s29_1
lemma o178_29 : (((r178).drop 45).take 1).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 (((r178).drop 45).take 1) (by decide +kernel) o178s29
lemma o178_30 : (((r178).drop 46).take 1).all (f178 13) = true := by decide +kernel
lemma o178_31 : (((r178).drop 47).take 1).all (f178 13) = true := by decide +kernel
def o178k32 : List St := ((r178).drop 48).flatMap (kidsL true 68719476735 m178 g178 12)
lemma o178s32_0 : ((o178k32).take 9).all (f178 12) = true := by decide +kernel
lemma o178s32_1 : (((o178k32).drop 9).take 10).all (f178 12) = true := by decide +kernel
lemma o178s32_2 : ((o178k32).drop 19).all (f178 12) = true := by decide +kernel
lemma o178s32 : (o178k32).all (f178 12) = true :=
  all_first o178k32 (f178 12) 9 o178s32_0 (all_next o178k32 (f178 12) 9 10 o178s32_1 o178s32_2)
lemma o178_32 : ((r178).drop 48).all (f178 13) = true :=
  expand_refute true 68719476735 5087861853 63631614882 m178 g178 10 ((r178).drop 48) (by decide +kernel) o178s32
lemma o178 : (r178).all (f178 13) = true :=
  all_first r178 (f178 13) 3 o178_0 (all_next r178 (f178 13) 3 2 o178_1 (all_next r178 (f178 13) 5 1 o178_2 (all_next r178 (f178 13) 6 1 o178_3 (all_next r178 (f178 13) 7 8 o178_4 (all_next r178 (f178 13) 15 1 o178_5 (all_next r178 (f178 13) 16 1 o178_6 (all_next r178 (f178 13) 17 1 o178_7 (all_next r178 (f178 13) 18 2 o178_8 (all_next r178 (f178 13) 20 1 o178_9 (all_next r178 (f178 13) 21 3 o178_10 (all_next r178 (f178 13) 24 3 o178_11 (all_next r178 (f178 13) 27 1 o178_12 (all_next r178 (f178 13) 28 1 o178_13 (all_next r178 (f178 13) 29 1 o178_14 (all_next r178 (f178 13) 30 1 o178_15 (all_next r178 (f178 13) 31 1 o178_16 (all_next r178 (f178 13) 32 2 o178_17 (all_next r178 (f178 13) 34 1 o178_18 (all_next r178 (f178 13) 35 1 o178_19 (all_next r178 (f178 13) 36 1 o178_20 (all_next r178 (f178 13) 37 1 o178_21 (all_next r178 (f178 13) 38 1 o178_22 (all_next r178 (f178 13) 39 1 o178_23 (all_next r178 (f178 13) 40 1 o178_24 (all_next r178 (f178 13) 41 1 o178_25 (all_next r178 (f178 13) 42 1 o178_26 (all_next r178 (f178 13) 43 1 o178_27 (all_next r178 (f178 13) 44 1 o178_28 (all_next r178 (f178 13) 45 1 o178_29 (all_next r178 (f178 13) 46 1 o178_30 (all_next r178 (f178 13) 47 1 o178_31 o178_32)))))))))))))))))))))))))))))))
lemma main_refute : SubR CELL_FULL 13 := pSub c178 (ball_cons s177 (ball_cons s168 (ball_cons s159 (ball_cons s160 (ball_cons s158 (ball_cons s156 (ball_cons s166 (ball_cons s172 (ball_cons s162 (ball_cons s163 (ball_cons s154 (ball_cons s171 (ball_cons s165 (ball_cons s161 (ball_cons s113 (ball_cons s116 (ball_cons s128 (ball_cons s112 (ball_cons s139 (ball_cons s146 (ball_cons s117 (ball_cons s147 (ball_cons s148 (ball_cons s149 (ball_cons s118 (ball_cons s119 (ball_cons s120 (ball_cons s121 (ball_cons s114 (ball_cons s130 (ball_cons s131 (ball_cons s132 (ball_cons s133 (ball_cons s140 (ball_cons s141 (ball_cons s67 (ball_cons s77 (ball_cons s78 (ball_cons s99 (ball_cons s100 (ball_cons s176 (ball_cons s167 (ball_cons s174 (ball_cons s169 (ball_cons s155 (ball_cons s164 ball_nil)))))))))))))))))))))))))))))))))))))))))))))) o178
end Checks
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (5087861853 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avMOf INP_ALL CELL_FULL) (beh X_FULL i) := by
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
  have hb := buildT_mono_k (buildT_mono_t (to_buildM hCELL C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avMOf INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) (show C.gates.length ≤ 13 from hs)) (show C.gates.length ≤ 13 from hs)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end PEqualNP.Outside.L_meta_136026_aux

theorem PEqualNP.Outside.L_meta_136026 : (
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5087861853 (6 * i.val + j.val)) C →
  14 ≤ C.size)
) := by
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.L_meta_136026_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
