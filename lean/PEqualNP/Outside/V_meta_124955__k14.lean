import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124955__k14.Search


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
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
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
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

def sliceOK {α : Type} (l : List α) (f : α → Bool) (j n : Nat) : Prop :=
  ((l.drop j).take n).all f = true
instance {α : Type} (l : List α) (f : α → Bool) (j n : Nat) : Decidable (sliceOK l f j n) :=
  inferInstanceAs (Decidable (((l.drop j).take n).all f = true))
theorem joinSlice {α : Type} {l : List α} {f : α → Bool} {j n : Nat}
    (h : sliceOK l f j n) (tail : (l.drop (j+n)).all f = true) : (l.drop j).all f = true :=
  all_next l f j n h tail

theorem endSlices {α : Type} {l : List α} {f : α → Bool} {j : Nat} (h : l.length ≤ j) :
    (l.drop j).all f = true := by rw [List.drop_eq_nil_of_le h]; rfl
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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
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
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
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
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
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
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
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
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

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

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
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
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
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

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

namespace ReadOnce605
structure Witness where
  a : Nat
  b : Nat
  p : Nat
  n : Nat
  m1 : Nat
  q1 : Nat
  m2 : Nat
  q2 : Nat

def onlyWire (ws : List W) (a p n : Nat) : Bool :=
  ws.all fun w => Nat.beq w.tt a || !(w.tt.testBit p && !w.tt.testBit n)

def validate (t : Nat) (ws : List W) (w : Witness) : Bool :=
  !(Nat.beq w.a w.b) && t.testBit w.p && !t.testBit w.n &&
  !t.testBit w.m1 && t.testBit w.q1 && !t.testBit w.m2 && t.testBit w.q2 &&
  onlyWire ws w.a w.p w.m1 && onlyWire ws w.a w.q1 w.n &&
  onlyWire ws w.b w.p w.m2 && onlyWire ws w.b w.q2 w.n

structure Layout where
  width : Nat
  low : Nat
  high : Nat
  col : Nat
  rowLut : Nat
  colLut : Nat
  height : Nat

def atlas (m : Nat) : Layout := if m == 68719472703 then ⟨0x13,0x7ffff,0x10000200004000080001000020000400008000100002000040000,0x400008000100002000040000800010000200004000080001,0x2279b59540e3050c0,0x238607dd71a6585d44d244f344081,0xb⟩ else if m == 64356089915 then ⟨0xc,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x89e6d65450c0,0x8e17dd7196174d2101,0x8⟩ else if m == 66521915261 then ⟨0xd,0x1fff,0x800400200100080040020010008004002001000,0x800400200100080040020010008004002001,0x89e6d038c2c92050c0,0x2386075c69844f286102,0xc⟩ else if m == 528347167 then ⟨0xc,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x6d655038c0c0,0x71a65851348f344081,0x8⟩ else if m == 31632775005 then ⟨0xc,0xfff,0x800800800800800800800800800800800800,0x1001001001001001001001001001001001,0x89e6d655038c2480c0,0x86071a61448f286102,0xc⟩ else if m == 0x3fffffff then ⟨0x12,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x6d655038c2c92050c0,0x75c6996175134913cd287184081,0xc⟩ else if m == 8255455 then ⟨0xb,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1655038c2480c0,0x144d23cd287184081,0x9⟩ else if m == 0x3cf3cf3c then ⟨0xa,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x6d655038b248143,0x75c6975113ca102,0xa⟩ else if m == 7722845 then ⟨0x7,0x7f,0x4081020408102040,0x102040810204081,0x1655038c2480c0,0x1448f286102,0x9⟩ else if m == 14114165 then ⟨0x8,0xff,0x8080808080808080,0x101010101010101,0x59038c2c8140,0x5d4491286102,0x8⟩ else if m == 0x7c07df7df then ⟨0xe,0x3fff,0x200080020008002000800200080020008002000,0x100040010004001000400100040010004001,0x2279655038c2480c0,0x8607d44d23cd287184081,0xb⟩ else if m == 0xd40d75d75 then ⟨0xa,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x89e59038c2c8140,0x8e05d4491286102,0xa⟩ else if m == 0x7c07df01f then ⟨0xb,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x2279655038c0c0,0x2181f51348f344081,0x9⟩ else if m == 12516335 then ⟨0xb,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1538c2c92050c0,0x175134913cd1c6081,0x9⟩ else ⟨0,0,0,0,0,0,0⟩

structure Mark where
  tt : Nat
  mask : Nat
  rows : Nat
  cols : Nat

def rowCol (c : Layout) (q : Nat) : Nat :=
  stT (Nat.lor q (q >>> c.width)) fun a =>
  stT (Nat.lor a (a >>> (2*c.width))) fun b =>
  stT (Nat.lor b (b >>> (4*c.width))) fun d =>
  Nat.land (if Nat.ble c.height 8 then d else Nat.lor d (d >>> (8*c.width))) c.low

def cellAt (lut i : Nat) : Nat := (lut >>> (6*i)) &&& 63

def witnessBetween (c : Layout) (a b : Mark) : Option Witness :=
  stT (Nat.land a.rows b.rows) fun r =>
  if r == 0 then none else
    stT (Nat.land a.cols b.cols) fun col =>
    if col == 0 then none else
      stT (r.log2 / c.width) fun i =>
      stT col.log2 fun j =>
      stT (c.col <<< j) fun lone =>
      let cm := c.low
      let fromP := fun m => cellAt c.colLut (((m >>> (i*c.width)) &&& cm).log2)
      let fromN := fun m => cellAt c.rowLut (((m &&& lone).log2) / c.width)
      some ⟨a.tt,b.tt,cellAt c.rowLut i,cellAt c.colLut j,fromP a.mask,fromN a.mask,fromP b.mask,fromN b.mask⟩

def clashes (c : Layout) (a : Mark) : List Mark → Option Witness
  | [] => none
  | b::rest => match witnessBetween c a b with
    | some v => some v
    | none => clashes c a rest

def scan (c : Layout) (once : Nat) : List W → List Mark → Option Witness
  | [], _ => none
  | w::ws, seen =>
    stT (Nat.land w.s0 once) fun v =>
    if v == 0 then scan c once ws seen else
      let low := c.high-c.col
      stT (Nat.land c.high (Nat.lor v (Nat.add (Nat.land v low) low))) fun rows =>
      stT (rowCol c v) fun cs =>
      let a : Mark := ⟨w.tt,v,rows,cs⟩
      match clashes c a seen with
      | some hit => some hit
      | none => scan c once ws (a::seen)

def singles (ws : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun a both => Nat.xor a both)
    (fun w _ k a both => stT (Nat.lor a w.s0) fun u => stT (Nat.lor both (Nat.land a w.s0)) fun d => k u d) ws

def hint (m : Nat) (ws : List W) : Option Witness :=
  let c := atlas m
  if c.width == 0 then none else stT (singles ws 0 0) fun one => scan c one ws []

def block (m t k : Nat) (ws : List W) : Bool :=
  Nat.ble 5 k && Nat.beq (lenW ws) (Nat.succ k) &&
    (match hint m ws with | none => false | some v => validate t ws v)



structure Fall where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def falls (m t : Nat) (ws : List W) (v : Fall) : Bool :=
  (m.testBit v.a && m.testBit v.b && m.testBit v.c && m.testBit v.d) &&
  (t.testBit v.a && !t.testBit v.b && t.testBit v.c && !t.testBit v.d) &&
  ws.all (fun w => !(w.tt.testBit v.a && !w.tt.testBit v.b) &&
    !(w.tt.testBit v.b && !w.tt.testBit v.c) && !(w.tt.testBit v.c && !w.tt.testBit v.d))
def backwards (ws : List W) : Nat :=
  ws.foldr (fun w n => (w.hi &&& w.s1) ||| n) 0
def inspect (m t pairs : Nat) (ws : List W) : Bool :=
  st (pairs ^^^ ncuts false ws) fun f =>
  if f == 0 then false else
  let c := atlas m
  let rows := (c.high &&& (f ||| ((f &&& (c.high-c.col)) + (c.high-c.col)))) >>> (c.width-1)
  let cols := rowCol c f
  st ((pairs ^^^ backwards ws) &&& (rows*c.low) &&& (cols*c.col)) fun middle =>
  if middle == 0 then false else
  let i := middle.log2 / c.width
  let j := middle.log2 % c.width
  falls m t ws ⟨cellAt c.rowLut ((f &&& (c.col <<< j)).log2 / c.width),
    cellAt c.colLut j,cellAt c.rowLut i,cellAt c.colLut (((f >>> (i*c.width)) &&& c.low).log2)⟩
def boundary (m t nu k pairs : Nat) (ws : List W) : Bool :=
  nu == 1 && 6 ≤ k && (m == 66521915261 || m == 68719472703 || m == 0x3cf3cf3c || m == 7722845 || m == 14114165) && inspect m t pairs ws
end ReadOnce605
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              if (ReadOnce605.block cell target (k2 + 3) ws || ReadOnce605.boundary cell target nu (k2 + 3) m60 ws) then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if (ReadOnce605.block cell target (k + 3) ws || ReadOnce605.boundary cell target nu (k + 3) m60 ws) then false else
      Bool.rec (motive := fun _ => Bool)
        (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) ls pz ws)
        (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) ls pz ws)
        (Nat.beq nu 0)) := rfl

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

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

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

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [quad_step]
  by_cases hcut : (ReadOnce605.block cell target (k + 3) s.ws || ReadOnce605.boundary cell target nu (k + 3) m60 s.ws) = true
  · simp [hcut]
  rw [if_neg hcut]
  cases hnu : Nat.beq nu 0
  · simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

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
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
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
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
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

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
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
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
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
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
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

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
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
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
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
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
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
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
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
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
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
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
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
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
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
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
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
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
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
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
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
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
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
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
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
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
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
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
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
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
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
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

namespace Chain
def ordered (i j w : Nat) : Prop := ¬ (w.testBit i = true ∧ w.testBit j = false)
private theorem ordered_gate {M i j a b z : Nat} (ha : ordered i j a) (hb : ordered i j b)
    (hz : z ∈ bopM M a b) : ordered i j z := by
  intro h
  exact (bopM_mon M i j a b z hz h).elim ha hb
private theorem extend {P : Nat → Prop} {av : Finset Nat} {z : Nat}
    (ha : ∀ w ∈ av, P w) (hz : P z) : ∀ w ∈ insert z av, P w := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hz
  · exact ha w hw
private theorem no_not {M target i j : Nat} (fall : ¬ ordered i j target)
    (k : Nat) (av : Finset Nat) (bank : ∀ w ∈ av, ordered i j w) :
    ¬ build (bopM M) (uopM M) target k 0 av := by
  induction k generalizing av with
  | zero => intro h; exact fall (bank _ h)
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,_⟩
    · exact ih _ bank skip
    · exact ih _ (extend bank (ordered_gate (bank _ ha) (bank _ hb) hz)) tail
    · omega
private theorem flipped {M i j r s a z : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (h₁ : ordered i j a) (h₂ : ordered j r a) (h₃ : ordered r s a)
    (hz : z ∈ uopM M a) : ordered i j z ∨ ordered r s z := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  unfold ordered at *
  simp only [Nat.testBit_xor, mi, mj, mr, ms]
  cases e₁ : a.testBit i <;> cases e₂ : a.testBit j <;> cases e₃ : a.testBit r <;> cases e₄ : a.testBit s <;> simp_all
theorem two_falls_exclude_one_not {M target i j r s : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (fa : ¬ ordered i j target) (fb : ¬ ordered r s target)
    (k : Nat) (av : Finset Nat)
    (bank : ∀ w ∈ av, ordered i j w ∧ ordered j r w ∧ ordered r s w) :
    ¬ build (bopM M) (uopM M) target k 1 av := by
  induction k generalizing av with
  | zero => intro h; exact fa (bank _ h).1
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,a,ha,z,hz,tail⟩
    · exact ih _ bank skip
    · obtain ⟨a1,a2,a3⟩ := bank _ ha
      obtain ⟨b1,b2,b3⟩ := bank _ hb
      exact ih _ (extend bank ⟨ordered_gate a1 b1 hz,ordered_gate a2 b2 hz,ordered_gate a3 b3 hz⟩) tail
    · have hzero : nu = 0 := by omega
      subst nu
      obtain ⟨h₁,h₂,h₃⟩ := bank _ ha
      rcases flipped mi mj mr ms h₁ h₂ h₃ hz with h | h
      · exact no_not fa _ _ (extend (fun w hw => (bank w hw).1) h) tail
      · exact no_not fb _ _ (extend (fun w hw => (bank w hw).2.2) h) tail

end Chain
namespace ReadOnce605
abbrev Pos (t : Nat) := {p : Nat // t.testBit p = true}
abbrev Neg (t : Nat) := {n : Nat // t.testBit n = false}
structure Coloring (t : Nat) (s : Finset Nat) where
  f : Pos t → Neg t → Nat
  inside : ∀ p n, f p n ∈ s
  pos : ∀ p n, (f p n).testBit p.val = true
  neg : ∀ p n, (f p n).testBit n.val = false
  rect : ∀ p n q m, f p n = f q m → f p m = f p n

theorem splitColor {s : Finset Nat} {t a b z : Nat} {rest : Finset Nat}
    (hs : s = insert a (insert b rest)) (ha : a ∉ rest) (hb : b ∉ rest)
    (c : Coloring t (insert z rest))
    (κ : Pos t → Neg t → Nat) (choice : ∀ p n, κ p n = a ∨ κ p n = b)
    (rectangle : ∀ p n q m, κ p n = κ q m → κ p m = κ p n)
    (bits : ∀ p n, c.f p n = z → (κ p n).testBit p.val = true ∧ (κ p n).testBit n.val = false) :
    Nonempty (Coloring t s) := by
  let g (p : Pos t) (n : Neg t) := if c.f p n = z then κ p n else c.f p n
  have hg (p : Pos t) (n : Neg t) (hz : c.f p n ≠ z) : c.f p n ∈ rest :=
    (Finset.mem_insert.mp (c.inside p n)).resolve_left hz
  have hnot (p : Pos t) (n : Neg t) : κ p n ∉ rest := by
    rcases choice p n with h | h <;> simpa only [h] using (by first | exact ha | exact hb)
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩⟩
  · intro p n; rw [hs]; dsimp [g]; split_ifs with h
    · rcases choice p n with v | v <;> simp [v]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hg p n h))
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).1
    · exact c.pos p n
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).2
    · exact c.neg p n
  · intro p n q m eq
    by_cases u : c.f p n = z <;> by_cases v : c.f q m = z
    · have same := c.rect p n q m (u.trans v.symm)
      simpa only [g, u, same, ite_true] using rectangle p n q m (by simpa only [g,u,v,ite_true] using eq)
    · have h : κ p n = c.f q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot p n (h ▸ hg q m v))
    · have h : c.f p n = κ q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot q m (h ▸ hg p n u))
    · have h : c.f p n = c.f q m := by simpa only [g,u,v,ite_false] using eq
      have cross := c.rect p n q m h
      simp only [g, cross, u, ite_false]

theorem tightColor {M t nu : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTrace (bopM M) (uopM M) t nu zs s) (hc : s.card = zs.length+1) :
    Nonempty (Coloring t s) := by
  induction zs generalizing nu s with
  | nil =>
    change s = {t} at h
    exact ⟨⟨fun _ _ => t, fun _ _ => by simp [h], fun p _ => p.property, fun _ n => n.property, fun _ _ _ _ _ => rfl⟩⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, hout, hs, rfl⟩, tail⟩
    have hz : z ∉ rest := fun h => hout (hs ▸ Finset.mem_union_right _ h)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a,b,hab,rfl,op⟩
      have ht := liveTrace_card tail; rw [Finset.card_insert_of_notMem hz] at ht
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      have hup := Finset.card_insert_le a ({b} : Finset Nat)
      simp only [Finset.card_singleton] at hup
      have hc' : (insert z rest).card = zs.length+1 := by
        rw [Finset.card_insert_of_notMem hz]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      have hsize : s.card = rest.card+2 := by rw [Finset.card_insert_of_notMem hz] at hc'; simp only [List.length_cons] at hc; omega
      have ha : a ∉ rest := by
        intro hh; have h : a ∈ insert b rest := Finset.mem_insert_of_mem hh
        rw [hs',Finset.insert_eq_of_mem h] at hsize
        have := Finset.card_insert_le b rest; omega
      have hb : b ∉ rest := by
        intro hh; rw [hs',Finset.insert_eq_of_mem hh] at hsize
        have := Finset.card_insert_le a rest; omega
      obtain ⟨c⟩ := ih tail hc'
      have hop := (Finset.mem_filter.mp op).1
      rcases Finset.mem_insert.mp hop with e | e
      · subst z
        apply splitColor hs' ha hb c (fun _ n => if a.testBit n.val then b else a)
        · intro p n; cases a.testBit n.val <;> simp
        · intro p n q m e; exact e.symm
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_and] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
      · have ee := Finset.mem_singleton.mp e; subst z
        apply splitColor hs' ha hb c (fun p _ => if a.testBit p.val then a else b)
        · intro p n; cases a.testBit p.val <;> simp
        · intro p n q m e; rfl
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_or] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a,rfl,_⟩
      rcases tail with ⟨_,_,tail'⟩
      have ht := liveTrace_card tail'; rw [Finset.card_insert_of_notMem hz] at ht
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
theorem noWitness {t : Nat} {ws : List W} {v : Witness} (h : validate t ws v = true)
    (c : Coloring t (ws.map W.tt).toFinset) : False := by
  simp only [validate, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hp⟩,hn⟩,hm1⟩,hq1⟩,hm2⟩,hq2⟩,u1⟩,u2⟩,v1⟩,v2⟩ := h
  have owner {a : Nat} (p : Pos t) (n : Neg t) (one : onlyWire ws a p.val n.val = true) : c.f p n = a := by
    obtain ⟨w,hw,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp (c.inside p n))
    have hv := List.all_eq_true.mp one w hw
    rw [hh] at hv
    simpa only [c.pos, c.neg, Bool.not_false, Bool.true_and, Bool.not_true, Bool.or_false, Nat.beq_eq] using hv
  let p : Pos t := ⟨v.p,hp⟩
  let n : Neg t := ⟨v.n,hn⟩
  let m1 : Neg t := ⟨v.m1,hm1⟩
  let q1 : Pos t := ⟨v.q1,hq1⟩
  let m2 : Neg t := ⟨v.m2,hm2⟩
  let q2 : Pos t := ⟨v.q2,hq2⟩
  have A := (c.rect p m1 q1 n ((owner p m1 u1).trans (owner q1 n u2).symm)).trans (owner p m1 u1)
  have B := (c.rect p m2 q2 n ((owner p m2 v1).trans (owner q2 n v2).symm)).trans (owner p m2 v1)
  have ne : v.a ≠ v.b := by intro e; simp [e] at hab
  exact ne (A.symm.trans B)


theorem block_sound {M t k nu ls : Nat} {ws : List W} {zs : List Nat}
    (hn : (ws.map W.tt).Nodup) (hl : zs.length ≤ k)
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ block M t k ws = true := by
  intro h
  simp only [block,Bool.and_eq_true] at h
  obtain ⟨⟨_,hsize⟩,hbad⟩ := h
  have hcard : (ws.map W.tt).toFinset.card = k+1 := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
    simpa only [lenW_eq,Nat.beq_eq] using hsize
  have trace := livePor_to_trace tr
  have hc := liveTrace_card trace
  have hlen : (ws.map W.tt).toFinset.card = zs.length+1 := by omega
  obtain ⟨c⟩ := tightColor trace hlen
  cases e : hint M ws with
  | none => simp [e] at hbad
  | some v => exact noWitness (by simpa [e] using hbad) c


theorem falls_sound {M t : Nat} {ws : List W} {ls : Nat} {zs : List Nat} {v : Fall}
    (h : falls M t ws v = true)
    (tr : livePor (bopM M) (uopM M) t 1 ls zs (ws.map W.tt).toFinset) : False := by
  simp only [falls,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,md⟩,⟨⟨⟨ta,tb⟩,tc⟩,td⟩⟩,hw⟩ := h
  apply Chain.two_falls_exclude_one_not ma mb mc md (fun h => h ⟨ta,tb⟩) (fun h => h ⟨tc,td⟩)
    zs.length (ws.map W.tt).toFinset _ (liveTrace_to_build (livePor_to_trace tr))
  intro w mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have hh := hw a ha
  unfold Chain.ordered
  rcases hh with ⟨⟨h1,h2⟩,h3⟩
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h1
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h2
  · rintro ⟨x,y⟩; simp [x,y] at h3
theorem boundary_sound {M t nu k pairs ls : Nat} {ws : List W} {zs : List Nat}
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ boundary M t nu k pairs ws = true := by
  intro h
  simp only [boundary,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hn,_⟩,_⟩,bad⟩ := h
  subst nu
  simp only [inspect,st_eq] at bad
  split at bad
  · contradiction
  split at bad
  · contradiction
  · exact falls_sound bad tr
end ReadOnce605

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        rw [quad_step]
        have both : (ReadOnce605.block M target (k+3) ws || ReadOnce605.boundary M target nu (k+3) (2^pairs.length-1) ws) ≠ true := by
          intro h; simp only [Bool.or_eq_true] at h; exact h.elim (ReadOnce605.block_sound hnd hle hpor) (ReadOnce605.boundary_sound hpor)
        rw [if_neg both]
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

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
def CELL_FULL : ℕ := 0xfffffffff
def TARGET_FULL : ℕ := 0x448615b29

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)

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
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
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

theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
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
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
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
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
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
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (0x448615b29 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

end CircP
end PEqualNP.Outside.V_meta_124955__k14.Search

namespace PEqualNP.Outside.V_meta_124955__k14.Search

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section OneRoot

/-! ### Input pools -/

def maskList1 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList1 xs (am / 2) else maskList1 xs (am / 2)

/-- the input lines whose bit is set in `am` (bit i = INP_ALL[i]: rows 0..5 then columns 0..5). -/
def inpA1 (am : ℕ) : List ℕ := maskList1 INP_ALL am

def avMA1 (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

/-- one-NOT bound of sub-table `M` when only the lines `A` may be read (`nu` NOT gates allowed). -/
def SubRefute1From (M : ℕ) (A : List ℕ) (k nu : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avMA1 M A)

theorem subRefute_of_from_all {M k nu : ℕ} (h : SubRefute1From M INP_ALL k nu) : SubRefute M k nu := h

theorem from_all_of_subRefute {M k nu : ℕ} (h : SubRefute M k nu) : SubRefute1From M INP_ALL k nu := h

theorem avMA1_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA1 M A ⊆ avMA1 M A' := by
  intro x hx
  simp only [avMA1, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefute1From_mono' {M k nu : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefute1From M A' k nu) : SubRefute1From M A k nu :=
  fun hb => h' (build_subset hb (avMA1_mono h))

theorem maskList1_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList1 L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList1] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList1] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

/-- every one-NOT sub-table bound already proved in finalchain (`SubRefute M k 1`, 173 of them) is a lane
for any input pool. -/
theorem subRefute1From_of_full (am : ℕ) {M k nu : ℕ} (h : SubRefute M k nu) :
    SubRefute1From M (inpA1 am) k nu :=
  subRefute1From_mono' (fun a ha => maskList1_sub INP_ALL am a ha) (from_all_of_subRefute h)

theorem ball_full1 (am : ℕ) {nu : ℕ} {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu) :
    ∀ p ∈ lanes, SubRefute1From p.1 (inpA1 am) (p.2 - 1) nu :=
  fun p hp => subRefute1From_of_full am (h p hp)

theorem samePool1 {m k nu : ℕ} {a b : List ℕ} (h : avMA1 m a = avMA1 m b)
    (v : SubRefute1From m b k nu) : SubRefute1From m a k nu := by
  unfold SubRefute1From at *
  rw [h]
  exact v

/-! ### RootFree1: no one-NOT live trace from an exact live set that holds every `req` line -/

def RootFree1 (M : ℕ) (A : List ℕ) (K nu : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA1 M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) nu 0 zs S

theorem subRefute1From_of_rootFree1 {M K nu : ℕ} {A : List ℕ} (h : RootFree1 M A K nu []) :
    SubRefute1From M A K nu := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem subRefute_of_rootFree1 {M K nu : ℕ} (h : RootFree1 M INP_ALL K nu []) : SubRefute M K nu :=
  subRefute_of_from_all (subRefute1From_of_rootFree1 h)

theorem rootFree1_of_subRefute1From {M K nu : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefute1From M A K nu) :
    RootFree1 M A K nu req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

/-- the same branch as FreeCore's `rootFree_split`: either line `w` is in the live set, or it is not
and the pool shrinks to `A'`. -/
theorem rootFree1_split (w : ℕ) {M K nu : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree1 M A' K nu req) (h2 : RootFree1 M A K nu (w :: req)) : RootFree1 M A K nu req := by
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
    simp only [avMA1, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

theorem tooMany1 {m k nu : ℕ} {a req : List ℕ} (h : k + 1 < (req.map (· &&& m)).toFinset.card) :
    RootFree1 m a k nu req := by
  intro zs s len _ incl live
  have sub : (req.map (· &&& m)).toFinset ⊆ s := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact incl v hv
  have hs := Finset.card_le_card sub
  have bound := liveTrace_card (livePor_to_trace live)
  omega

theorem unavailable1 {m k nu i j : ℕ} {a req : List ℕ}
    (pi : m.testBit i = true) (qj : m.testBit j = true)
    (dist : (TARGET_FULL &&& m).testBit i ≠ (TARGET_FULL &&& m).testBit j)
    (same : ∀ w ∈ avMA1 m a, w.testBit i = w.testBit j) : RootFree1 m a k nu req := by
  intro zs s _ sub _ live
  obtain ⟨w, hw, dif⟩ := liveTrace_separates (bop := bopM m) (uop := uopM m) (goal := TARGET_FULL &&& m)
    (fun x => x.testBit i ≠ x.testBit j) dist (bopM_sep m i j) (uopM_sep m i j pi qj) (livePor_to_trace live)
  exact dif (same w (sub hw))

/-! ### The search certificate: finalchain's prove_submat, pool `A`, required lines `req` -/

def reqIn1 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA1 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

/-- finalchain's `checkNode` with the pool `A` in place of `INP_ALL` (same K ≤ 30 and lane bound ≤ 31). -/
def checkNode1A (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree1 {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNode1A M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefute1From p.1 A (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (fun l => reqIn1 M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    RootFree1 M A K nu req := by
  unfold checkNode1A at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avMA1 p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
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
      simp only [avMA1, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA1 M' A) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA1 (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInv_guard (avM_fn := fun M' => avMA1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn1 M req l = true := by
    simp only [reqIn1, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn1 M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA1 M' A) ht0 ht1 hpairs hL_props K nu 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

/-! ### The same certificate shapes as repair-root's Glue.lean / Cut.lean, one NOT -/

abbrev RF1 (m a k r : ℕ) := RootFree1 m (inpA1 a) k 1 (inpA1 r)
abbrev BankLB1 (m a k : ℕ) := SubRefute1From m (inpA1 a) k 1

def passed1 (m a k rq p g bi : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let t := TARGET_FULL &&& m
  let z := m ^^^ t
  let wires := mkInpwA1 m t L (inpA1 a)
  checkNode1A m t z p g bi k L wires (inpA1 a) &&
    (((wires.sublists.filter (fun l => reqIn1 m (inpA1 rq) l && okRoot p g bi k l)).map
      (fun l => (⟨0, Nat.sub bi (sumC l), l⟩ : St))).all
      (fun s => !noptF m t z p g k 1 s.ls s.pz s.ws))

theorem certify1 {m a k rq : ℕ} (p g bi : ℕ) (L : List (ℕ × ℕ))
    (h : passed1 m a k rq p g bi L = true)
    (hs : ∀ l ∈ L, BankLB1 l.1 a (l.2 - 1)) : RF1 m a k rq := by
  unfold passed1 at h
  simp only [Bool.and_eq_true] at h
  exact prove_rootFree1 h.1 hs h.2

/-- one-NOT `cutExact`: project the trace onto sub-table `n`; lines of `r` that are flat on `n` are gates the
projection loses. finalchain's projection keeps the NOT count (`nu_m ≤ 1`). -/
theorem cutExact1 {m n a b k q r : ℕ}
    (sub : n &&& m = n)
    (ne0 : TARGET_FULL &&& n ≠ 0) (ne1 : TARGET_FULL &&& n ≠ n)
    (pool : avMA1 n (inpA1 a) = avMA1 n (inpA1 b))
    (loss : k ≤ q + (((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w = true)).card)
    (child : BankLB1 n b q) : RF1 m a k r := by
  intro zs s len avail required live
  have ht : (TARGET_FULL &&& m) &&& n = TARGET_FULL &&& n := by
    rw [Nat.and_assoc, Nat.and_comm m n, sub]
  have hproj (w) (hw : w ∈ s) : inAvailM n (avMA1 n (inpA1 a)) (w &&& n) := by
    have hm := avail hw
    simp only [avMA1, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨⟨v, hv, rfl⟩, _, _⟩ := hm
    rw [Nat.and_assoc, Nat.and_comm m n, sub]
    by_cases h0 : v &&& n = 0
    · exact Or.inl h0
    by_cases h1 : v &&& n = n
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩), h0, h1⟩))
  have inc : (((inpA1 r).map (· &&& m)).toFinset.filter (fun w => isFlatOn n w = true)) ⊆
      s.filter (fun w => isFlatOn n w = true) := by
    intro x hx
    obtain ⟨hr, flat⟩ := Finset.mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    exact Finset.mem_filter.mpr ⟨required v hv, flat⟩
  obtain ⟨k', nu', hgate, hnu, hbuild⟩ :=
    liveTrace_proj_submat sub (ht ▸ ne0) (ht ▸ ne1) zs s _ (livePor_to_trace live) hproj
  have hcard := Finset.card_le_card inc
  rw [ht, pool] at hbuild
  exact child (build_mono_u (build_mono hbuild (by omega)) hnu)

/-- one-NOT `samePool` for banks. -/
theorem samePoolBank1 {m k : ℕ} {a b : ℕ} (h : avMA1 m (inpA1 a) = avMA1 m (inpA1 b))
    (v : BankLB1 m b k) : BankLB1 m a k := samePool1 h v

end OneRoot

end PEqualNP.Outside.V_meta_124955__k14.Search
namespace PEqualNP.Outside.V_meta_124955__k14.Search

deriving instance DecidableEq for W
deriving instance DecidableEq for St

def roots1C (m a k r p g bi : Nat) (L : List (Nat × Nat)) : List St :=
  (((mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)).sublists.filter
    (fun l => reqIn1 m (inpA1 r) l && okRoot p g bi k l)).map
    (fun l => ⟨0, bi-sumC l,l⟩))
def reject1C (m p g k nu : Nat) (s : St) : Bool :=
  !noptF m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu s.ls s.pz s.ws
def copiedW (tt lo hi a b : Nat) : W :=
  let s1 := Nat.xor lo hi
  ⟨tt,lo,hi,Nat.land lo s1,s1,a,b,Nat.lor a b⟩
theorem oneTrue {α : Type} {f : α → Bool} {x : α} (h : f x = true) : [x].all f = true := by simp [h]
theorem certifyRoots {m a k r : Nat} (p g bi : Nat) (L : List (Nat × Nat))
    (vs : List St)
    (valid : checkNode1A m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L
      (mkInpwA1 m (TARGET_FULL &&& m) L (inpA1 a)) (inpA1 a) = true)
    (listOK : roots1C m a k r p g bi L = vs)
    (v : vs.all (reject1C m p g k 1) = true)
    (subs : ∀ j ∈ L, BankLB1 j.1 a (j.2-1)) : RF1 m a k r := by
  apply prove_rootFree1 valid subs
  change (roots1C m a k r p g bi L).all (reject1C m p g k 1) = true
  rwa [listOK]
theorem rejectGroup {α : Type} {a b : List α} {p : α → Bool}
    (h : a.all p = true) (t : b.all p = true) : (a++b).all p = true := by
  simp [List.all_append,h,t]
theorem splitGroup {α : Type} (l : List α) (n : Nat) {f : α → Bool}
    (front : (l.take n).all f = true) (back : (l.drop n).all f = true) : l.all f = true := by
  have v := rejectGroup front back
  rwa [List.take_append_drop] at v
theorem singletonGroup {α : Type} {l : List α} {x : α} {f : α → Bool}
    (e : l = [x]) (val : f x = true) : l.all f = true := e ▸ oneTrue val

theorem rejectCons {α : Type} {a : α} {b : List α} {p : α → Bool}
    (h : p a = true) (t : b.all p = true) : (a::b).all p = true := by simp [h,t]
theorem fromKids {m p g k nu : Nat} (s : St) (bs us : List St)
    (ng : isGoalW (TARGET_FULL &&& m) s.ws = false)
    (beq : (if Nat.beq nu 0 then kidsL0 m p g (k+2) s else kidsLB m p g (k+2) s) = bs)
    (ueq : (if Nat.beq nu 0 then [] else kidsLU m p g (k+2) s) = us)
    (vb : bs.all (reject1C m p g (k+2) nu) = true)
    (vu : us.all (reject1C m p g (k+2) (nu-1)) = true) : reject1C m p g (k+3) nu s = true := by
  subst bs
  subst us
  have v := expand_refute m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g k nu [s]
    (by simp [ng]) (by
      cases h : Nat.beq nu 0 <;> simpa [h,reject1C] using vb) (by
      cases h : Nat.beq nu 0
      · simpa [h,reject1C] using vu
      · simp)
  simpa [reject1C] using v
end PEqualNP.Outside.V_meta_124955__k14.Search
namespace PEqualNP.Outside.V_meta_124955__k14.Search
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31)

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNode1A M target ngoal m60 guard binit K lanes inpw A =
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
    (mkInpwA1 M target lanes A).map W.tt =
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
    (hw : w ∈ mkInpwA1 M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA1, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNode1A M target ngoal m60 guard binit K lanes (mkInpwA1 M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA1 M target lanes A).map W.tt).contains (Nat.land x M)) = true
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


theorem quickCert {m a k rq : Nat} (p g bi : Nat) (L : List (Nat × Nat))
    (h : (checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) p g bi k L &&
      (roots1C m a k rq p g bi L).all (reject1C m p g k 1)) = true)
    (hs : ∀ j ∈ L, BankLB1 j.1 a (j.2-1)) : RF1 m a k rq := by
  simp only [Bool.and_eq_true] at h
  exact certifyRoots p g bi L _ (checkNodeA_mk h.1) rfl h.2 hs
end PEqualNP.Outside.V_meta_124955__k14.Search
namespace PEqualNP.Outside.V_meta_124955__k14.Search
namespace Sym
def idx (i j r : Nat) := if r = i then j else if r = j then i else r
def sw (i j a : Nat) := if a.testBit i = a.testBit j then a else a ^^^ ((2^i) ||| (2^j))
set_option maxHeartbeats 1000000 in
theorem bit_sw (i j a r : Nat) : (sw i j a).testBit r = a.testBit (idx i j r) := by
  by_cases h : i = j
  · subst j
    simp [sw,idx]; split <;> simp_all
  by_cases hi : r = i
  · subst r
    simp only [sw,idx,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  by_cases hj : r = j
  · subst r
    simp only [sw,idx,if_neg hi,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  simp [sw,idx,hi,hj]
  split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,Ne.symm]
def applySw : List (Nat × Nat) → Nat → Nat
  | [],a => a
  | (i,j)::ps,a => applySw ps (sw i j a)
def loc : List (Nat × Nat) → Nat → Nat
  | [],r => r
  | (i,j)::ps,r => idx i j (loc ps r)
set_option maxHeartbeats 1000000 in
theorem bit_apply (ps : List (Nat × Nat)) (a r : Nat) :
    (applySw ps a).testBit r = a.testBit (loc ps r) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [applySw,loc,ih,bit_sw]
set_option maxHeartbeats 1000000 in
theorem sw_inj (i j : Nat) : Function.Injective (sw i j) := by
  intro a b eq
  apply Nat.eq_of_testBit_eq
  intro r
  have ht := congrArg (fun z : Nat => z.testBit (idx i j r)) eq
  simp only [bit_sw] at ht
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp_all [idx]
set_option maxHeartbeats 1000000 in
theorem inj (ps : List (Nat × Nat)) : Function.Injective (applySw ps) := by
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p _ ih => exact (ih.comp (sw_inj p.1 p.2))
set_option maxHeartbeats 1000000 in
theorem zero (ps) : applySw ps 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply]
set_option maxHeartbeats 1000000 in
theorem andW (ps) (a b : Nat) : applySw ps (a &&& b) = applySw ps a &&& applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_land]
set_option maxHeartbeats 1000000 in
theorem orW (ps) (a b : Nat) : applySw ps (a ||| b) = applySw ps a ||| applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_lor]
set_option maxHeartbeats 1000000 in
theorem xorW (ps) (a b : Nat) : applySw ps (a ^^^ b) = applySw ps a ^^^ applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_xor]
set_option maxHeartbeats 1000000 in
theorem bmap (ps) {M a b z : Nat} (hz : z ∈ bopM M a b) :
    applySw ps z ∈ bopM (applySw ps M) (applySw ps a) (applySw ps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1.elim (fun e => Or.inl (e ▸ andW ps a b)) (fun e => Or.inr (e ▸ orW ps a b)),
    fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem umap (ps) {M a z : Nat} (hz : z ∈ uopM M a) :
    applySw ps z ∈ uopM (applySw ps M) (applySw ps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1 ▸ xorW ps M a, fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem mapBuild (ps) {M t k nu : Nat} {av : Finset Nat}
    (hb : build (bopM M) (uopM M) t k nu av) :
    build (bopM (applySw ps M)) (uopM (applySw ps M)) (applySw ps t) k nu (av.image (applySw ps)) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ hb
  | succ k ih =>
    rcases hb with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨n,hn,a,ha,z,hz,tail⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
        fun e => hab (inj ps e),_,bmap ps hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨_,hn,_,Finset.mem_image_of_mem _ ha,_,umap ps hz,
        by simpa only [Finset.image_insert] using ih tail⟩)
set_option maxHeartbeats 1000000 in
theorem transfer (ps : List (Nat × Nat)) {A B k nu : Nat}
    (hm : applySw ps A = B) (ht : applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (hav : (avM A).image (applySw ps) ⊆ avM B) (hb : SubRefute B k nu) : SubRefute A k nu := by
  intro h
  have hh := mapBuild ps h
  rw [hm,ht] at hh
  exact hb (build_subset hh hav)
theorem reuse (ps : List (Nat × Nat)) {A B k nu : Nat}
    (checks : decide (applySw ps A = B) && decide (applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B) &&
      decide ((avM A).image (applySw ps) ⊆ avM B) = true)
    (h : SubRefute B k nu) : SubRefute A k nu := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  exact transfer ps checks.1.1 checks.1.2 checks.2 h
end Sym

theorem moveBank {m n a b k : Nat} (sw : List (Nat × Nat))
  (ok : (Sym.applySw sw m = n ∧ Sym.applySw sw (TARGET_FULL &&& m) = (TARGET_FULL &&& n)) ∧
    (avMA1 m (inpA1 a)).image (Sym.applySw sw) ⊆ avMA1 n (inpA1 b))
  (dst : BankLB1 n b k) : BankLB1 m a k := by
  intro hb
  have h := Sym.mapBuild sw hb
  rw [ok.1.1,ok.1.2] at h
  exact dst (build_subset h ok.2)
end PEqualNP.Outside.V_meta_124955__k14.Search
namespace PEqualNP.Outside.V_meta_124955__k14.Search
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n0 : BankLB1 26850100800 1098 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=26850100800) (a:=1098) (k:=7) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n1 : BankLB1 52613352561 1091 7 :=
  moveBank [(35,33),(30,34),(11,9),(6,10),(5,21),(0,22),(4,18)] (by decide +kernel) n0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2015 : RF1 68719476735 2015 13 2015 :=
  cutExact1 (m:=68719476735) (n:=52613352561) (a:=2015) (b:=1091) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n1

namespace B1
abbrev f := reject1C 28998108891 0x7fffffffffffffff 0x0
def l0 : List St := roots1C 28998108891 1611 9 0 0x7fffffffffffffff 0x0 0x0 []
def w1 : W := copiedW 0x1b 0x3ffff 0xc06030180c0603 0x0 0x0
def w2 : W := copiedW 0x6c0 0x7fc0000 0x70381c0e070381c 0x0 0x0
def w3 : W := copiedW 0x6c0000 0x1ffff8000000 0x180c06030180c060 0x0 0x0
def w4 : W := copiedW 0x40040041 0x3fe000000001ff 0x904824120904824 0x0 0x0
def w5 : W := copiedW 0x200200208 0xffffffe00 0x4020100804020100 0x0 0x0
def w6 : W := copiedW 0x400400410 0x7fc01ff000000000 0x482412090482412 0x0 0x0
def s7 : St := ⟨0x0,0x0,[w1,w2,w3,w4,w5,w6]⟩
def l8 : List St := kidsLB 28998108891 0x7fffffffffffffff 0x0 8 s7
def l9 : List St := kidsLU 28998108891 0x7fffffffffffffff 0x0 8 s7
def l10 : List St := l8.take 14
def l11 : List St := l8.drop 14
def l12 : List St := l10.take 3
def l13 : List St := l10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : l12.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : l13.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : l10.all (f 8 1) = true := splitGroup l10 3 h14 h15
def l17 : List St := l11.take 9
def l18 : List St := l11.drop 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : l17.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : l18.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : l11.all (f 8 1) = true := splitGroup l11 9 h19 h20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : l8.all (f 8 1) = true := splitGroup l8 14 h16 h21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : l9.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : l0.all (f 9 1) = true := singletonGroup (x:=s7) (by decide +kernel) (fromKids (m:=28998108891) (p:=0x7fffffffffffffff) (g:=0x0) (k:=6) (nu:=1) s7 l8 l9 (by decide +kernel) rfl rfl h22 h23)
end B1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n3 : BankLB1 28998108891 1611 9 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=28998108891) (a:=1611) (k:=9) (r:=0) 0x7fffffffffffffff 0x0 0x0 [] B1.l0 (checkNodeA_mk (by decide +kernel)) rfl B1.h24 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n4 : BankLB1 889412981 1351 9 :=
  moveBank [(29,31),(24,1),(26,19),(28,7),(5,30),(2,18),(4,6),(11,34),(8,22),(17,33),(12,3),(14,21),(16,9)] (by decide +kernel) n3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2031 : RF1 68719476735 2031 13 2031 :=
  cutExact1 (m:=68719476735) (n:=889412981) (a:=2031) (b:=1351) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n6 : RF1 15179328 582 8 0 :=
  unavailable1 (i:=11) (j:=10) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n7 : RF1 15179328 1094 8 1024 :=
  unavailable1 (i:=23) (j:=21) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n8 : RF1 15179328 1542 8 1536 :=
  unavailable1 (i:=11) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n9 : RF1 15179328 1602 8 1600 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n10 : RF1 15179328 1604 8 1604 :=
  unavailable1 (i:=22) (j:=10) (by decide) (by decide) (by decide) (by decide +kernel)

namespace B2
abbrev f := reject1C 15179328 0xfffffffff 0x0
def l0 : List St := roots1C 15179328 1606 8 1606 0xfffffffff 0x0 0x0 []
def w1 : W := copiedW 0xe40 0xfff 0xc30c30c3 0x0 0x0
def w2 : W := copiedW 0x39000 0xfff000 0x30c30c30c 0x0 0x0
def w3 : W := copiedW 0x41040 0x3f000 0x451451451 0x0 0x0
def w4 : W := copiedW 0x208200 0x3f00003f 0x104104104 0x0 0x0
def w5 : W := copiedW 0x410400 0xfc0fc0000 0x82082082 0x0 0x0
def s6 : St := ⟨0x0,0x0,[w1,w2,w3,w4,w5]⟩
def l7 : List St := kidsLB 15179328 0xfffffffff 0x0 7 s6
def l8 : List St := kidsLU 15179328 0xfffffffff 0x0 7 s6
def l9 : List St := l7.take 10
def l10 : List St := l7.drop 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : l9.all (f 7 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : l10.all (f 7 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : l7.all (f 7 1) = true := splitGroup l7 10 h11 h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : l8.all (f 7 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : l0.all (f 8 1) = true := singletonGroup (x:=s6) (by decide +kernel) (fromKids (m:=15179328) (p:=0xfffffffff) (g:=0x0) (k:=5) (nu:=1) s6 l7 l8 (by decide +kernel) rfl rfl h13 h14)
end B2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n11 : RF1 15179328 1606 8 1606 :=
  certifyRoots (m:=15179328) (a:=1606) (k:=8) (r:=1606) 0xfffffffff 0x0 0x0 [] B2.l0 (checkNodeA_mk (by decide +kernel)) rfl B2.h15 ball_nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n12 : RF1 15179328 1606 8 1604 :=
  rootFree1_split 4032 (A' := inpA1 1604) (by decide +kernel) n10 n11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n13 : RF1 15179328 1606 8 1600 :=
  rootFree1_split 258048 (A' := inpA1 1602) (by decide +kernel) n9 n12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n14 : RF1 15179328 1606 8 1536 :=
  rootFree1_split 1090785345 (A' := inpA1 1542) (by decide +kernel) n8 n13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n15 : RF1 15179328 1606 8 1024 :=
  rootFree1_split 8726282760 (A' := inpA1 1094) (by decide +kernel) n7 n14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n16 : RF1 15179328 1606 8 0 :=
  rootFree1_split 17452565520 (A' := inpA1 582) (by decide +kernel) n6 n15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n17 : BankLB1 15179328 1606 8 :=
  subRefute1From_of_rootFree1 n16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2039 : RF1 68719476735 2039 13 2039 :=
  cutExact1 (m:=68719476735) (n:=15179328) (a:=2039) (b:=1606) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n19 : BankLB1 216372 1283 7 :=
  moveBank [(17,33),(14,34),(16,30),(5,9),(2,10),(4,6),(11,21),(8,22),(2,18)] (by decide +kernel) n0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2043 : RF1 68719476735 2043 13 2043 :=
  cutExact1 (m:=68719476735) (n:=216372) (a:=2043) (b:=1283) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n21 : BankLB1 54093 774 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=54093) (a:=774) (k:=7) (rq:=0) 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n22 : BankLB1 153957 325 7 :=
  moveBank [(11,0),(8,3),(6,2),(5,12),(6,15),(11,14),(17,6),(11,9),(5,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2045 : RF1 68719476735 2045 13 2045 :=
  cutExact1 (m:=68719476735) (n:=153957) (a:=2045) (b:=325) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n24 : BankLB1 153957 326 7 :=
  moveBank [(5,0),(5,3),(11,12),(6,15),(8,14),(17,6),(11,9)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2046 : RF1 68719476735 2046 13 2046 :=
  cutExact1 (m:=68719476735) (n:=153957) (a:=2046) (b:=326) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n26 : BankLB1 13045809 3148 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13045809) (a:=3148) (k:=6) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n27 : BankLB1 3461133 841 6 :=
  moveBank [(14,5),(2,17),(20,23),(12,0),(15,4),(3,16),(21,22)] (by decide +kernel) n26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n28 : BankLB1 3461952 842 6 :=
  moveBank [(12,5),(6,17),(18,23),(14,0),(8,12),(20,18),(15,4),(9,16),(21,22)] (by decide +kernel) n26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n29 : BankLB1 12582960 3073 3 :=
  subRefute1From_of_rootFree1 (quickCert (m:=12582960) (a:=3073) (k:=3) (rq:=0) 0xf 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n30 : BankLB1 37440 578 3 :=
  moveBank [(12,22),(6,4),(15,23),(9,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n31 : BankLB1 49164 769 3 :=
  moveBank [(14,22),(2,4),(15,23),(3,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n32 : BankLB1 3461965 843 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=3461965) (a:=843) (k:=8) (rq:=0) 0x7ffffffff 0x820820 0x924861 [(3461133,7),(3461952,7),(37440,4),(49164,4)] (by decide +kernel) (ball_cons (samePool1 (m:=3461133) (a:=inpA1 843) (b:=inpA1 841) (by decide +kernel) n27) (ball_cons (samePool1 (m:=3461952) (a:=inpA1 843) (b:=inpA1 842) (by decide +kernel) n28) (ball_cons (samePool1 (m:=37440) (a:=inpA1 843) (b:=inpA1 578) (by decide +kernel) n30) (ball_cons (samePool1 (m:=49164) (a:=inpA1 843) (b:=inpA1 769) (by decide +kernel) n31) ball_nil)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n33 : BankLB1 120669 1351 8 :=
  moveBank [(3,12),(2,6),(4,18),(9,14),(10,20),(16,21)] (by decide +kernel) n32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n34 : BankLB1 128991 1479 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=128991) (a:=1479) (k:=9) (rq:=0) 0xffffffffffffff 0x20 0x20 [(120669,9)] (by decide +kernel) (ball_cons (samePool1 (m:=120669) (a:=inpA1 1479) (b:=inpA1 1351) (by decide +kernel) n33) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n35 : BankLB1 228855 1479 9 :=
  moveBank [(5,3),(11,9),(17,15)] (by decide +kernel) n34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top2047 : RF1 68719476735 2047 13 2047 :=
  cutExact1 (m:=68719476735) (n:=228855) (a:=2047) (b:=1479) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n37 : BankLB1 26850099225 585 7 :=
  moveBank [(34,0),(30,3),(33,2),(22,12),(18,15),(21,14),(4,6),(34,9),(30,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3039 : RF1 68719476735 3039 13 3039 :=
  cutExact1 (m:=68719476735) (n:=26850099225) (a:=3039) (b:=585) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n37

namespace B3
abbrev f := reject1C 14176800781 0xfffffffff 0x0
def l0 : List St := roots1C 14176800781 805 8 0 0xfffffffff 0x0 0x0 []
def w1 : W := copiedW 0xd 0xfff 0x41041041 0x0 0x0
def w2 : W := copiedW 0xd000 0xfff000 0x82082082 0x0 0x0
def w3 : W := copiedW 0x340000000 0xfc0000000 0xc30c30c30 0x0 0x0
def w4 : W := copiedW 0x104004004 0xfc0000 0x659659659 0x0 0x0
def w5 : W := copiedW 0x208008008 0x3f000fc0 0x8a28a28a2 0x0 0x0
def s6 : St := ⟨0x0,0x0,[w1,w2,w3,w4,w5]⟩
def l7 : List St := kidsLB 14176800781 0xfffffffff 0x0 7 s6
def l8 : List St := kidsLU 14176800781 0xfffffffff 0x0 7 s6
def l9 : List St := l7.take 12
def l10 : List St := l7.drop 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : l9.all (f 7 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : l10.all (f 7 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : l7.all (f 7 1) = true := splitGroup l7 12 h11 h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : l8.all (f 7 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : l0.all (f 8 1) = true := singletonGroup (x:=s6) (by decide +kernel) (fromKids (m:=14176800781) (p:=0xfffffffff) (g:=0x0) (k:=5) (nu:=1) s6 l7 l8 (by decide +kernel) rfl rfl h13 h14)
end B3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n39 : BankLB1 14176800781 805 8 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=14176800781) (a:=805) (k:=8) (r:=0) 0xfffffffff 0x0 0x0 [] B3.l0 (checkNodeA_mk (by decide +kernel)) rfl B3.h15 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n40 : BankLB1 30541987840 812 8 :=
  moveBank [(28,24),(16,12),(22,0),(34,30),(20,2),(21,3)] (by decide +kernel) n39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3055 : RF1 68719476735 3055 13 3055 :=
  cutExact1 (m:=68719476735) (n:=30541987840) (a:=3055) (b:=812) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n42 : BankLB1 26850099225 609 7 :=
  moveBank [(22,0),(21,3),(18,2),(34,12),(33,15),(30,14),(4,6),(21,9),(22,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3063 : RF1 68719476735 3063 13 3063 :=
  cutExact1 (m:=68719476735) (n:=26850099225) (a:=3063) (b:=609) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n44 : BankLB1 6656025 585 7 :=
  moveBank [(16,0),(12,3),(15,2),(22,12),(18,15),(21,14),(4,6),(16,9),(22,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3067 : RF1 68719476735 3067 13 3067 :=
  cutExact1 (m:=68719476735) (n:=6656025) (a:=3067) (b:=585) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n46 : BankLB1 5506389 1098 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=5506389) (a:=1098) (k:=7) (rq:=0) 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n47 : BankLB1 5506389 329 7 :=
  moveBank [(10,2),(8,0),(6,4),(22,8),(20,6),(18,10)] (by decide +kernel) n46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3069 : RF1 68719476735 3069 13 3069 :=
  cutExact1 (m:=68719476735) (n:=5506389) (a:=3069) (b:=329) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n49 : BankLB1 5506389 330 7 :=
  moveBank [(4,2),(22,8),(18,6),(20,10)] (by decide +kernel) n46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3070 : RF1 68719476735 3070 13 3070 :=
  cutExact1 (m:=68719476735) (n:=5506389) (a:=3070) (b:=330) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n51 : BankLB1 13844532 3340 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13844532) (a:=3340) (k:=6) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n52 : BankLB1 12848241 2123 6 :=
  moveBank [(22,5),(23,17),(18,23),(10,2),(11,14),(6,20),(22,16),(0,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n53 : BankLB1 13634868 2315 6 :=
  moveBank [(22,5),(23,17),(20,23),(4,2),(22,14),(4,20),(10,4),(11,16),(8,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n54 : BankLB1 4456465 73 3 :=
  moveBank [(18,4),(18,23),(0,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n55 : BankLB1 5244160 266 3 :=
  moveBank [(20,4),(10,23),(8,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n56 : BankLB1 13897077 2379 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13897077) (a:=2379) (k:=8) (rq:=0) 0x7ffffffff 0x820820 0x924861 [(12848241,7),(13634868,7),(4456465,4),(5244160,4)] (by decide +kernel) (ball_cons (samePool1 (m:=12848241) (a:=inpA1 2379) (b:=inpA1 2123) (by decide +kernel) n52) (ball_cons (samePool1 (m:=13634868) (a:=inpA1 2379) (b:=inpA1 2315) (by decide +kernel) n53) (ball_cons (samePool1 (m:=4456465) (a:=inpA1 2379) (b:=inpA1 73) (by decide +kernel) n54) (ball_cons (samePool1 (m:=5244160) (a:=inpA1 2379) (b:=inpA1 266) (by decide +kernel) n55) ball_nil)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n57 : BankLB1 14421495 2507 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=14421495) (a:=2507) (k:=9) (rq:=0) 0x3ffffffffffff 0x20 0x20 [(13897077,9)] (by decide +kernel) (ball_cons (samePool1 (m:=13897077) (a:=inpA1 2507) (b:=inpA1 2379) (by decide +kernel) n56) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3071 : RF1 68719476735 3071 13 3071 :=
  cutExact1 (m:=68719476735) (n:=14421495) (a:=3071) (b:=2507) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3551 : RF1 68719476735 3551 13 3551 :=
  cutExact1 (m:=68719476735) (n:=26850100800) (a:=3551) (b:=1098) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n60 : BankLB1 30534647808 1316 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=30534647808) (a:=1316) (k:=7) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3567 : RF1 68719476735 3567 13 3567 :=
  cutExact1 (m:=68719476735) (n:=30534647808) (a:=3567) (b:=1316) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n62 : BankLB1 6656025 1093 7 :=
  moveBank [(21,0),(22,3),(18,2),(22,12),(4,15),(21,14),(4,6),(16,9),(22,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3575 : RF1 68719476735 3575 13 3575 :=
  cutExact1 (m:=68719476735) (n:=6656025) (a:=3575) (b:=1093) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n64 : BankLB1 116508 1283 7 :=
  moveBank [(15,33),(14,34),(16,30),(3,9),(2,10),(4,6),(3,21),(8,22),(2,18)] (by decide +kernel) n0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3579 : RF1 68719476735 3579 13 3579 :=
  cutExact1 (m:=68719476735) (n:=116508) (a:=3579) (b:=1283) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n66 : BankLB1 54093 325 7 :=
  moveBank [(9,0),(8,3),(6,2),(8,12),(6,15),(9,14)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3581 : RF1 68719476735 3581 13 3581 :=
  cutExact1 (m:=68719476735) (n:=54093) (a:=3581) (b:=325) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n68 : BankLB1 6656025 1100 7 :=
  moveBank [(3,0),(4,2),(21,12),(18,15),(22,14),(18,6),(21,9),(16,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3582 : RF1 68719476735 3582 13 3582 :=
  cutExact1 (m:=68719476735) (n:=6656025) (a:=3582) (b:=1100) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3583 : RF1 68719476735 3583 13 3583 :=
  cutExact1 (m:=68719476735) (n:=128991) (a:=3583) (b:=1479) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n71 : BankLB1 30064887580 1543 8 :=
  moveBank [(32,23),(14,21),(8,22),(2,18),(34,11),(16,9),(4,6),(33,17),(3,12)] (by decide +kernel) n17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3807 : RF1 68719476735 3807 13 3807 :=
  cutExact1 (m:=68719476735) (n:=30064887580) (a:=3807) (b:=1543) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n73 : BankLB1 30534649600 1574 8 :=
  moveBank [(26,23),(8,21),(14,22),(32,18),(27,11),(15,10),(33,6),(28,17),(34,12)] (by decide +kernel) n17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3823 : RF1 68719476735 3823 13 3823 :=
  cutExact1 (m:=68719476735) (n:=30534649600) (a:=3823) (b:=1574) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n75 : BankLB1 5506389 1091 7 :=
  moveBank [(20,2),(22,0),(18,4),(10,6)] (by decide +kernel) n46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3831 : RF1 68719476735 3831 13 3831 :=
  cutExact1 (m:=68719476735) (n:=5506389) (a:=3831) (b:=1091) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n77 : BankLB1 54093 579 7 :=
  moveBank [(14,0),(12,3),(15,2),(8,12),(6,15),(9,14)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3835 : RF1 68719476735 3835 13 3835 :=
  cutExact1 (m:=68719476735) (n:=54093) (a:=3835) (b:=579) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n79 : BankLB1 54093 581 7 :=
  moveBank [(8,0),(9,3),(6,2),(14,12)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3837 : RF1 68719476735 3837 13 3837 :=
  cutExact1 (m:=68719476735) (n:=54093) (a:=3837) (b:=581) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3838 : RF1 68719476735 3838 13 3838 :=
  cutExact1 (m:=68719476735) (n:=5506389) (a:=3838) (b:=1098) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n82 : BankLB1 22554084672 1130 6 :=
  moveBank [(8,5),(10,17),(6,23),(20,2),(22,14),(18,20),(32,4),(34,16),(30,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n83 : BankLB1 56908533813 3428 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=56908533813) (a:=3428) (k:=7) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n84 : BankLB1 22548665685 1127 7 :=
  moveBank [(14,0),(8,5),(32,4),(16,30),(10,35),(6,17)] (by decide +kernel) n83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n85 : BankLB1 22554170709 1135 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=22554170709) (a:=1135) (k:=8) (rq:=0) 0xffffffffffffff 0x820 0x821 [(22554084672,7),(22548665685,8)] (by decide +kernel) (ball_cons (samePool1 (m:=22554084672) (a:=inpA1 1135) (b:=inpA1 1130) (by decide +kernel) n82) (ball_cons (samePool1 (m:=22548665685) (a:=inpA1 1135) (b:=inpA1 1127) (by decide +kernel) n84) ball_nil)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n86 : BankLB1 3461965 839 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=3461965) (a:=839) (k:=7) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n87 : BankLB1 4456465 1089 3 :=
  moveBank [(18,23),(0,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n88 : BankLB1 5244160 1282 3 :=
  moveBank [(10,4),(20,23),(8,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n89 : BankLB1 7722845 1863 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=7722845) (a:=1863) (k:=8) (rq:=0) 0x7fffffffffffffff 0x20820 0x24920 [(3461965,8),(4456465,4),(5244160,4)] (by decide +kernel) (ball_cons (samePool1 (m:=3461965) (a:=inpA1 1863) (b:=inpA1 839) (by decide +kernel) n86) (ball_cons (samePool1 (m:=4456465) (a:=inpA1 1863) (b:=inpA1 1089) (by decide +kernel) n87) (ball_cons (samePool1 (m:=5244160) (a:=inpA1 1863) (b:=inpA1 1282) (by decide +kernel) n88) ball_nil))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n90 : BankLB1 7722845 1615 8 :=
  moveBank [(8,22),(9,16),(6,4),(2,18),(3,12),(21,14)] (by decide +kernel) n89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n91 : BankLB1 7720989 1613 7 :=
  moveBank [(2,18),(3,12),(4,6),(21,14),(22,8),(16,9)] (by decide +kernel) n86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n92 : BankLB1 13048896 3142 5 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13048896) (a:=3142) (k:=5) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n93 : BankLB1 13962104832 620 5 :=
  moveBank [(32,18),(30,12),(33,6),(14,22),(30,16),(15,10),(20,23),(32,17),(21,11)] (by decide +kernel) n92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n94 : BankLB1 30064885788 1573 5 :=
  moveBank [(32,18),(34,12),(33,6),(14,22),(15,10),(2,23),(4,17),(3,11)] (by decide +kernel) n92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n95 : BankLB1 31146233885 1645 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31146233885) (a:=1645) (k:=8) (rq:=0) 0x7fffffffffffffff 0x20820 0x228a0 [(7720989,8),(13962104832,6),(30064885788,6)] (by decide +kernel) (ball_cons (samePool1 (m:=7720989) (a:=inpA1 1645) (b:=inpA1 1613) (by decide +kernel) n91) (ball_cons (samePool1 (m:=13962104832) (a:=inpA1 1645) (b:=inpA1 620) (by decide +kernel) n93) (ball_cons (samePool1 (m:=30064885788) (a:=inpA1 1645) (b:=inpA1 1573) (by decide +kernel) n94) ball_nil))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n96 : BankLB1 22548579669 1123 6 :=
  moveBank [(8,5),(6,17),(10,23),(0,14),(4,20),(32,4),(30,16),(34,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n97 : BankLB1 13962105664 622 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13962105664) (a:=622) (k:=7) (rq:=0) 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n98 : BankLB1 30064887580 1575 7 :=
  moveBank [(2,20),(3,21),(10,6),(16,12),(4,18),(34,30)] (by decide +kernel) n97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n99 : BankLB1 325 67 3 :=
  moveBank [(8,22),(6,4),(2,23),(0,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n100 : BankLB1 49164 517 3 :=
  moveBank [(14,22),(15,4),(2,23),(3,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n101 : BankLB1 3194880 524 3 :=
  moveBank [(14,22),(15,4),(20,23),(21,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n102 : BankLB1 5244160 1034 3 :=
  moveBank [(8,22),(10,4),(20,23),(8,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n103 : BankLB1 5368709440 98 3 :=
  moveBank [(8,22),(6,4),(32,23),(30,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n104 : BankLB1 21474837760 1058 3 :=
  moveBank [(8,22),(10,4),(32,23),(34,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n105 : BankLB1 13962052416 618 5 :=
  moveBank [(20,18),(21,12),(20,6),(8,22),(9,16),(20,10),(32,23),(33,17),(30,11)] (by decide +kernel) n92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n106 : BankLB1 30064772892 1571 5 :=
  moveBank [(2,18),(3,12),(4,6),(8,22),(9,16),(32,23),(33,17),(34,11)] (by decide +kernel) n92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n107 : BankLB1 31146235741 1647 10 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31146235741) (a:=1647) (k:=10) (rq:=0) 0x7ffffffffffffffffffffffff 0x20820820820820820820820 0x249269a69a69a28a38e1861 [(22554170709,9),(7722845,9),(31146233885,9),(22548579669,7),(22554084672,7),(13962105664,8),(30064887580,8),(325,4),(49164,4),(3194880,4),(5244160,4),(5368709440,4),(21474837760,4),(13962052416,6),(30064772892,6)] (by decide +kernel) (ball_cons (samePool1 (m:=22554170709) (a:=inpA1 1647) (b:=inpA1 1135) (by decide +kernel) n85) (ball_cons (samePool1 (m:=7722845) (a:=inpA1 1647) (b:=inpA1 1615) (by decide +kernel) n90) (ball_cons (samePool1 (m:=31146233885) (a:=inpA1 1647) (b:=inpA1 1645) (by decide +kernel) n95) (ball_cons (samePool1 (m:=22548579669) (a:=inpA1 1647) (b:=inpA1 1123) (by decide +kernel) n96) (ball_cons (samePool1 (m:=22554084672) (a:=inpA1 1647) (b:=inpA1 1130) (by decide +kernel) n82) (ball_cons (samePool1 (m:=13962105664) (a:=inpA1 1647) (b:=inpA1 622) (by decide +kernel) n97) (ball_cons (samePool1 (m:=30064887580) (a:=inpA1 1647) (b:=inpA1 1575) (by decide +kernel) n98) (ball_cons (samePool1 (m:=325) (a:=inpA1 1647) (b:=inpA1 67) (by decide +kernel) n99) (ball_cons (samePool1 (m:=49164) (a:=inpA1 1647) (b:=inpA1 517) (by decide +kernel) n100) (ball_cons (samePool1 (m:=3194880) (a:=inpA1 1647) (b:=inpA1 524) (by decide +kernel) n101) (ball_cons (samePool1 (m:=5244160) (a:=inpA1 1647) (b:=inpA1 1034) (by decide +kernel) n102) (ball_cons (samePool1 (m:=5368709440) (a:=inpA1 1647) (b:=inpA1 98) (by decide +kernel) n103) (ball_cons (samePool1 (m:=21474837760) (a:=inpA1 1647) (b:=inpA1 1058) (by decide +kernel) n104) (ball_cons (samePool1 (m:=13962052416) (a:=inpA1 1647) (b:=inpA1 618) (by decide +kernel) n105) (ball_cons (samePool1 (m:=30064772892) (a:=inpA1 1647) (b:=inpA1 1571) (by decide +kernel) n106) ball_nil))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n108 : BankLB1 33294251999 1775 11 :=
  subRefute1From_of_rootFree1 (quickCert (m:=33294251999) (a:=1775) (k:=11) (rq:=0) 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(31146235741,11)] (by decide +kernel) (ball_cons (samePool1 (m:=31146235741) (a:=inpA1 1775) (b:=inpA1 1647) (by decide +kernel) n107) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3839 : RF1 68719476735 3839 13 3839 :=
  cutExact1 (m:=68719476735) (n:=33294251999) (a:=3839) (b:=1775) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3935 : RF1 68719476735 3935 13 3935 :=
  cutExact1 (m:=68719476735) (n:=28998108891) (a:=3935) (b:=1611) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n111 : BankLB1 251719695 837 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=251719695) (a:=837) (k:=6) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n112 : BankLB1 46892318763 2657 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=46892318763) (a:=2657) (k:=6) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n113 : BankLB1 51254587439 2917 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=51254587439) (a:=2917) (k:=9) (rq:=0) 0x7ffffffffffffffffffffff 0x820 0x8a2 [(251719695,7),(46892318763,7)] (by decide +kernel) (ball_cons (samePool1 (m:=251719695) (a:=inpA1 2917) (b:=inpA1 837) (by decide +kernel) n111) (ball_cons (samePool1 (m:=46892318763) (a:=inpA1 2917) (b:=inpA1 2657) (by decide +kernel) n112) ball_nil)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n114 : BankLB1 33806217247 1893 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=33806217247) (a:=1893) (k:=9) (rq:=0) 0xffffffffffffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n115 : BankLB1 33814343680 1900 9 :=
  moveBank [(28,24),(19,1),(21,3),(22,0),(18,4),(20,2),(34,30),(16,12)] (by decide +kernel) n114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n116 : BankLB1 460173312 1612 6 :=
  moveBank [(28,24),(28,26),(19,1),(21,3),(22,0),(18,2),(16,12),(16,14)] (by decide +kernel) n111

namespace B4
abbrev f := reject1C 528347167 0xffffffffffffffffffffffff 0x820
def l0 : List St := roots1C 528347167 1869 9 0 0xffffffffffffffffffffffff 0x820 0x8a2 [(251719695,7),(460173312,7)]
def w1 : W := copiedW 0x1f 0xffffff 0x7007007007007007007007 0x40 0x0
def w2 : W := copiedW 0x1f000 0xfffffffff000000 0x18018018018018018018018 0x0 0x0
def w3 : W := copiedW 0x7c0000 0xffffff000000000000000 0xe00e00e00e00e00e00e00e0 0x1 0x0
def w4 : W := copiedW 0x1041001 0xfff000fff 0x120120120120120120120120 0x0 0x0
def w5 : W := copiedW 0x4104004 0xfff000000000 0x482482482482482482482482 0x40 0x0
def w6 : W := copiedW 0x8208008 0xfff000fff000000000fff000 0x10010010010010010010010 0x0 0x0
def w7 : W := copiedW 0x10410010 0xfff000fff000000000000 0x804804804804804804804804 0x1 0x0
def s8 : St := ⟨0x0,0x820,[w1,w2,w3,w4,w5,w6,w7]⟩
def l9 : List St := kidsLB 528347167 0xffffffffffffffffffffffff 0x820 8 s8
def l10 : List St := kidsLU 528347167 0xffffffffffffffffffffffff 0x820 8 s8
def l11 : List St := l9.take 9
def l12 : List St := l9.drop 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : l11.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : l12.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : l9.all (f 8 1) = true := splitGroup l9 9 h13 h14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : l10.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : l0.all (f 9 1) = true := singletonGroup (x:=s8) (by decide +kernel) (fromKids (m:=528347167) (p:=0xffffffffffffffffffffffff) (g:=0x820) (k:=6) (nu:=1) s8 l9 l10 (by decide +kernel) rfl rfl h15 h16)
end B4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n117 : BankLB1 528347167 1869 9 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=528347167) (a:=1869) (k:=9) (r:=0) 0xffffffffffffffffffffffff 0x820 0x8a2 [(251719695,7),(460173312,7)] B4.l0 (checkNodeA_mk (by decide +kernel)) rfl B4.h17 (ball_cons (samePool1 (m:=251719695) (a:=inpA1 1869) (b:=inpA1 837) (by decide +kernel) n111) (ball_cons (samePool1 (m:=460173312) (a:=inpA1 1869) (b:=inpA1 1612) (by decide +kernel) n116) ball_nil)))

namespace B5
abbrev f := reject1C 64356089915 0xffffffffffffffffffffffff 0x0
def l0 : List St := roots1C 64356089915 3689 9 0 0xffffffffffffffffffffffff 0x0 0x0 []
def w1 : W := copiedW 0x3b 0xfffffffff 0x3003003003003003003003 0x0 0x0
def w2 : W := copiedW 0xec0000 0xffffff000000000 0x1c01c01c01c01c01c01c01c 0x0 0x0
def w3 : W := copiedW 0xec0000000 0xffffff000000000000000000 0xe00e00e00e00e00e00e00e00 0x0 0x0
def w4 : W := copiedW 0x41040001 0xfff000000000000000fff 0x24024024024024024024024 0x0 0x0
def w5 : W := copiedW 0x208200008 0xfff000fff000fff000 0x400400400400400400400400 0x0 0x0
def w6 : W := copiedW 0x410400010 0xfff000000fff000000000000 0x82082082082082082082082 0x0 0x0
def w7 : W := copiedW 0x820800020 0xfff000000 0x910910910910910910910910 0x0 0x0
def s8 : St := ⟨0x0,0x0,[w1,w2,w3,w4,w5,w6,w7]⟩
def l9 : List St := kidsLB 64356089915 0xffffffffffffffffffffffff 0x0 8 s8
def l10 : List St := kidsLU 64356089915 0xffffffffffffffffffffffff 0x0 8 s8
def l11 : List St := l9.take 14
def l12 : List St := l9.drop 14
def l13 : List St := l11.take 7
def l14 : List St := l11.drop 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : l13.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : l14.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : l11.all (f 8 1) = true := splitGroup l11 7 h15 h16
def l18 : List St := l12.take 8
def l19 : List St := l12.drop 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : l18.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : l19.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : l12.all (f 8 1) = true := splitGroup l12 8 h20 h21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : l9.all (f 8 1) = true := splitGroup l9 14 h17 h22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : l10.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h25 : l0.all (f 9 1) = true := singletonGroup (x:=s8) (by decide +kernel) (fromKids (m:=64356089915) (p:=0xffffffffffffffffffffffff) (g:=0x0) (k:=6) (nu:=1) s8 l9 l10 (by decide +kernel) rfl rfl h23 h24)
end B5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n118 : BankLB1 64356089915 3689 9 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=64356089915) (a:=3689) (k:=9) (r:=0) 0xffffffffffffffffffffffff 0x0 0x0 [] B5.l0 (checkNodeA_mk (by decide +kernel)) rfl B5.h25 ball_nil)

namespace B6
abbrev f := reject1C 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820
def l0 : List St := roots1C 68719472703 3949 12 0 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 0x228a28a2 [(51254587439,10),(33806217247,10),(33814343680,10),(528347167,10),(64356089915,10)]
def w1 : W := copiedW 0x3f 0x1ffffffffffffff 0x1c0003800070000e0001c0003800070000e0001c000380007 0x1000 0x0
def w2 : W := copiedW 0x3f000 0x3fffffffffffffe00000000000000 0xe0001c0003800070000e0001c0003800070000e0001c00038 0x1000000 0x0
def w3 : W := copiedW 0xfc0000 0xfffffffffc0000000000000000000000000000 0xf0001e0003c00078000f0001e0003c00078000f0001e0003c0 0x41 0x0
def w4 : W := copiedW 0xfc0000000 0x1fffffffff8000000000000000000000000000000000000000000 0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000 0x40000 0x0
def w5 : W := copiedW 0x41041001 0x3ffff800000000000000000000000ffffe0000000007ffff 0x110002200044000880011000220004400088001100022000440 0x0 0x0
def w6 : W := copiedW 0x104104004 0x7ffff0000000000000000000 0x4440888811110222204444088881111022220444408888111102 0x1000000 0x0
def w7 : W := copiedW 0x208208008 0x7ffff00001ffffc0000000000000000003ffff80000 0x8004100082001040020800410008200104002080041000820010 0x0 0x0
def w8 : W := copiedW 0x410410010 0x1ffffc000000000ffffe00003ffff800000000000000000000000 0x801010020200404008080101002020040400808010100202004 0x1 0x0
def w9 : W := copiedW 0x820820020 0x1ffffc000000000 0x11088221104422088441108822110442208844110882211044220 0x41040 0x0
def s10 : St := ⟨0x0,0x20820820,[w1,w2,w3,w4,w5,w6,w7,w8,w9]⟩
def l11 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 11 s10
def l12 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 11 s10
def l13 : List St := l11.take 6
def l14 : List St := l11.drop 6
def l15 : List St := l13.take 3
def l16 : List St := l13.drop 3
def l17 : List St := l15.take 1
def l18 : List St := l15.drop 1
def w19 : W := copiedW 0x10410403f 0x7ffff00001ffffffffffffff 0x4441c8883911072220e4441c8883911072220e4441c888391107 0x0 0x0
def s20 : St := ⟨0x10410403f,0x20820820,[w19,w2,w3,w4,w5,w7,w8,w9]⟩
def l21 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s20
def l22 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s20
def l23 : List St := l21.take 9
def l24 : List St := l21.drop 9
def l25 : List St := l23.take 8
def l26 : List St := l23.drop 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h27 : l25.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h28 : l26.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h29 : l23.all (f 10 1) = true := splitGroup l23 8 h27 h28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h30 : l24.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h31 : l21.all (f 10 1) = true := splitGroup l21 9 h29 h30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h32 : l22.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h33 : l17.all (f 11 1) = true := singletonGroup (x:=s20) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s20 l21 l22 (by decide +kernel) rfl rfl h31 h32)
def l34 : List St := l18.take 1
def l35 : List St := l18.drop 1
def w36 : W := copiedW 0x20820803f 0x7ffff00001ffffc00000000000001ffffffffffffff 0x8005d000ba00174002e8005d000ba00174002e8005d000ba0017 0x0 0x0
def s37 : St := ⟨0x20820803f,0x20820820,[w36,w7,w2,w3,w4,w5,w6,w8,w9]⟩
def l38 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s37
def l39 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s37
def l40 : List St := l38.take 7
def l41 : List St := l38.drop 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h42 : l40.all (f 10 1) = true := by decide +kernel
def l43 : List St := l41.take 3
def l44 : List St := l41.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h45 : l43.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h46 : l44.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h47 : l41.all (f 10 1) = true := splitGroup l41 3 h45 h46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h48 : l38.all (f 10 1) = true := splitGroup l38 7 h42 h47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h49 : l39.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h50 : l34.all (f 11 1) = true := singletonGroup (x:=s37) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s37 l38 l39 (by decide +kernel) rfl rfl h48 h49)
def w51 : W := copiedW 0x41041003f 0x1ffffc000000000ffffe00003ffff8000000001ffffffffffffff 0x801c1003820070400e0801c1003820070400e0801c100382007 0x0 0x0
def s52 : St := ⟨0x41041003f,0x20820820,[w51,w2,w3,w4,w5,w6,w7,w9]⟩
def l53 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s52
def l54 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s52
def l55 : List St := l53.take 6
def l56 : List St := l53.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h57 : l55.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h58 : l56.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h59 : l53.all (f 10 1) = true := splitGroup l53 6 h57 h58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h60 : l54.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h61 : l35.all (f 11 1) = true := singletonGroup (x:=s52) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s52 l53 l54 (by decide +kernel) rfl rfl h59 h60)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h62 : l18.all (f 11 1) = true := splitGroup l18 1 h50 h61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h63 : l15.all (f 11 1) = true := splitGroup l15 1 h33 h62
def l64 : List St := l16.take 2
def l65 : List St := l16.drop 2
def l66 : List St := l64.take 1
def l67 : List St := l64.drop 1
def w68 : W := copiedW 0x82083f020 0x3ffffffffffffffffffc000000000 0x1108e2211c4423888471108e2211c4423888471108e2211c44238 0x0 0x0
def s69 : St := ⟨0x82083f020,0x20820820,[w68,w1,w3,w4,w5,w6,w7,w8]⟩
def l70 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s69
def l71 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s69
def l72 : List St := l70.take 2
def l73 : List St := l70.drop 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h74 : l72.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h75 : l73.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h76 : l70.all (f 10 1) = true := splitGroup l70 2 h74 h75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h77 : l71.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h78 : l66.all (f 11 1) = true := singletonGroup (x:=s69) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s69 l70 l71 (by decide +kernel) rfl rfl h76 h77)
def w79 : W := copiedW 0x41fc1001 0x3ffff80000fffffffffc000000000ffffe0000000007ffff 0x1f0003e0007c000f8001f0003e0007c000f8001f0003e0007c0 0x0 0x0
def s80 : St := ⟨0x41fc1001,0x20820820,[w79,w1,w2,w4,w6,w7,w8,w9]⟩
def l81 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s80
def l82 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s80
def l83 : List St := l81.take 6
def l84 : List St := l81.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h85 : l83.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h86 : l84.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h87 : l81.all (f 10 1) = true := splitGroup l81 6 h85 h86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h88 : l82.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h89 : l67.all (f 11 1) = true := singletonGroup (x:=s80) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s80 l81 l82 (by decide +kernel) rfl rfl h87 h88)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h90 : l64.all (f 11 1) = true := splitGroup l64 1 h78 h89
def s91 : St := ⟨0x41fc1001,0x20820820,[w79,w5,w1,w2,w4,w6,w7,w8,w9]⟩
def l92 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s91
def l93 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s91
def l94 : List St := l92.take 12
def l95 : List St := l92.drop 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h96 : l94.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h97 : l95.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h98 : l92.all (f 10 1) = true := splitGroup l92 12 h96 h97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h99 : l93.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h100 : l65.all (f 11 1) = true := singletonGroup (x:=s91) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s91 l92 l93 (by decide +kernel) rfl rfl h98 h99)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h101 : l16.all (f 11 1) = true := splitGroup l16 2 h90 h100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h102 : l13.all (f 11 1) = true := splitGroup l13 3 h63 h101
def l103 : List St := l14.take 6
def l104 : List St := l14.drop 6
def l105 : List St := l103.take 2
def l106 : List St := l103.drop 2
def l107 : List St := l105.take 1
def l108 : List St := l105.drop 1
def w109 : W := copiedW 0x104fc4004 0xfffffffffc00007ffff0000000000000000000 0x44f0889e1113c22278444f0889e1113c22278444f0889e1113c2 0x0 0x0
def s110 : St := ⟨0x104fc4004,0x20820820,[w109,w1,w2,w4,w5,w7,w8,w9]⟩
def l111 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s110
def l112 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s110
def l113 : List St := l111.take 10
def l114 : List St := l111.drop 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h115 : l113.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h116 : l114.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h117 : l111.all (f 10 1) = true := splitGroup l111 10 h115 h116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h118 : l112.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h119 : l107.all (f 11 1) = true := singletonGroup (x:=s110) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s110 l111 l112 (by decide +kernel) rfl rfl h117 h118)
def w120 : W := copiedW 0x208fc8008 0x7fffffffffffffc0000000000000000003ffff80000 0x80f4101e8203d0407a080f4101e8203d0407a080f4101e8203d0 0x0 0x0
def s121 : St := ⟨0x208fc8008,0x20820820,[w120,w7,w1,w2,w4,w5,w6,w8,w9]⟩
def l122 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s121
def l123 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s121
def l124 : List St := l122.take 10
def l125 : List St := l122.drop 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h126 : l124.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h127 : l125.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h128 : l122.all (f 10 1) = true := splitGroup l122 10 h126 h127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h129 : l123.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h130 : l108.all (f 11 1) = true := singletonGroup (x:=s121) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s121 l122 l123 (by decide +kernel) rfl rfl h128 h129)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h131 : l105.all (f 11 1) = true := splitGroup l105 1 h119 h130
def l132 : List St := l106.take 3
def l133 : List St := l106.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h134 : l132.all (f 11 1) = true := by decide +kernel
def w135 : W := copiedW 0x145145005 0x3ffff80000000000000000007ffffffffe0000000007ffff 0x455088aa11154222a84455088aa11154222a84455088aa111542 0x0 0x0
def s136 : St := ⟨0x145145005,0x20820820,[w135,w5,w1,w2,w3,w4,w7,w8,w9]⟩
def l137 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s136
def l138 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s136
def l139 : List St := l137.take 13
def l140 : List St := l137.drop 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h141 : l139.all (f 10 1) = true := by decide +kernel
def l142 : List St := l140.take 2
def l143 : List St := l140.drop 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h144 : l142.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h145 : l143.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h146 : l140.all (f 10 1) = true := splitGroup l140 2 h144 h145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h147 : l137.all (f 10 1) = true := splitGroup l137 13 h141 h146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h148 : l138.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h149 : l133.all (f 11 1) = true := singletonGroup (x:=s136) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s136 l137 l138 (by decide +kernel) rfl rfl h147 h148)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h150 : l106.all (f 11 1) = true := splitGroup l106 3 h134 h149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h151 : l103.all (f 11 1) = true := splitGroup l103 2 h131 h150
def l152 : List St := l104.take 3
def l153 : List St := l104.drop 3
def l154 : List St := l152.take 1
def l155 : List St := l152.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h156 : l154.all (f 11 1) = true := by decide +kernel
def l157 : List St := l155.take 1
def l158 : List St := l155.drop 1
def w159 : W := copiedW 0x249249009 0x3fffffffff00001ffffc000000000ffffe00003fffffffff 0x81141022820450408a081141022820450408a081141022820450 0x0 0x0
def s160 : St := ⟨0x249249009,0x20820820,[w159,w7,w1,w2,w3,w4,w6,w8,w9]⟩
def l161 : List St := kidsLB 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s160
def l162 : List St := kidsLU 68719472703 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 10 s160
def l163 : List St := l161.take 6
def l164 : List St := l161.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h165 : l163.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h166 : l164.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h167 : l161.all (f 10 1) = true := splitGroup l161 6 h165 h166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h168 : l162.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h169 : l157.all (f 11 1) = true := singletonGroup (x:=s160) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=8) (nu:=1) s160 l161 l162 (by decide +kernel) rfl rfl h167 h168)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h170 : l158.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h171 : l155.all (f 11 1) = true := splitGroup l155 1 h169 h170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h172 : l152.all (f 11 1) = true := splitGroup l152 1 h156 h171
def l173 : List St := l153.take 3
def l174 : List St := l153.drop 3
def l175 : List St := l173.take 2
def l176 : List St := l173.drop 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h177 : l175.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h178 : l176.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h179 : l173.all (f 11 1) = true := splitGroup l173 2 h177 h178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h180 : l174.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h181 : l153.all (f 11 1) = true := splitGroup l153 3 h179 h180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h182 : l104.all (f 11 1) = true := splitGroup l104 3 h172 h181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h183 : l14.all (f 11 1) = true := splitGroup l14 6 h151 h182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h184 : l11.all (f 11 1) = true := splitGroup l11 6 h102 h183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h185 : l12.all (f 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h186 : l0.all (f 12 1) = true := singletonGroup (x:=s10) (by decide +kernel) (fromKids (m:=68719472703) (p:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (g:=0x20820820) (k:=9) (nu:=1) s10 l11 l12 (by decide +kernel) rfl rfl h184 h185)
end B6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n119 : BankLB1 68719472703 3949 12 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=68719472703) (a:=3949) (k:=12) (r:=0) 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 0x228a28a2 [(51254587439,10),(33806217247,10),(33814343680,10),(528347167,10),(64356089915,10)] B6.l0 (checkNodeA_mk (by decide +kernel)) rfl B6.h186 (ball_cons (samePool1 (m:=51254587439) (a:=inpA1 3949) (b:=inpA1 2917) (by decide +kernel) n113) (ball_cons (samePool1 (m:=33806217247) (a:=inpA1 3949) (b:=inpA1 1893) (by decide +kernel) n114) (ball_cons (samePool1 (m:=33814343680) (a:=inpA1 3949) (b:=inpA1 1900) (by decide +kernel) n115) (ball_cons (samePool1 (m:=528347167) (a:=inpA1 3949) (b:=inpA1 1869) (by decide +kernel) n117) (ball_cons (samePool1 (m:=64356089915) (a:=inpA1 3949) (b:=inpA1 3689) (by decide +kernel) n118) ball_nil))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3951 : RF1 68719476735 3951 13 3951 :=
  cutExact1 (m:=68719476735) (n:=68719472703) (a:=3951) (b:=3949) (q:=12) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n121 : BankLB1 7188507 1605 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=7188507) (a:=1605) (k:=7) (rq:=0) 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n122 : BankLB1 7989120 1798 7 :=
  moveBank [(20,18),(7,1),(9,3),(10,4),(8,0),(14,12)] (by decide +kernel) n121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n123 : BankLB1 6125015 1351 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=6125015) (a:=1351) (k:=8) (rq:=0) 0xfffffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n124 : BankLB1 6030807 1347 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=6030807) (a:=1347) (k:=6) (rq:=0) 0x7ffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n125 : BankLB1 3993615 837 6 :=
  moveBank [(19,25),(21,27),(18,24),(20,26)] (by decide +kernel) n111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n126 : BankLB1 8255455 1863 10 :=
  subRefute1From_of_rootFree1 (quickCert (m:=8255455) (a:=1863) (k:=10) (rq:=0) 0x7ffffffffffffffffffffffff 0x20820820 0x238e18a2 [(7188507,8),(7989120,8),(6125015,9),(6030807,7),(3993615,7)] (by decide +kernel) (ball_cons (samePool1 (m:=7188507) (a:=inpA1 1863) (b:=inpA1 1605) (by decide +kernel) n121) (ball_cons (samePool1 (m:=7989120) (a:=inpA1 1863) (b:=inpA1 1798) (by decide +kernel) n122) (ball_cons (samePool1 (m:=6125015) (a:=inpA1 1863) (b:=inpA1 1351) (by decide +kernel) n123) (ball_cons (samePool1 (m:=6030807) (a:=inpA1 1863) (b:=inpA1 1347) (by decide +kernel) n124) (ball_cons (samePool1 (m:=3993615) (a:=inpA1 1863) (b:=inpA1 837) (by decide +kernel) n125) ball_nil))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n127 : BankLB1 16777215 3911 11 :=
  subRefute1From_of_rootFree1 (quickCert (m:=16777215) (a:=3911) (k:=11) (rq:=0) 0x7fffffffffffffffffffffffffffffffffff 0x20 0x20 [(8255455,11)] (by decide +kernel) (ball_cons (samePool1 (m:=8255455) (a:=inpA1 3911) (b:=inpA1 1863) (by decide +kernel) n126) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3959 : RF1 68719476735 3959 13 3959 :=
  cutExact1 (m:=68719476735) (n:=16777215) (a:=3959) (b:=3911) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n129 : BankLB1 7190235 1611 9 :=
  moveBank [(13,31),(12,30),(16,34),(15,33)] (by decide +kernel) n3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3963 : RF1 68719476735 3963 13 3963 :=
  cutExact1 (m:=68719476735) (n:=7190235) (a:=3963) (b:=1611) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n129

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n131 : BankLB1 16106189775 869 9 :=
  moveBank [(7,31),(13,19),(9,30),(3,0),(15,18),(33,6),(8,34),(2,4),(14,22),(32,10),(12,21)] (by decide +kernel) n3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3965 : RF1 68719476735 3965 13 3965 :=
  cutExact1 (m:=68719476735) (n:=16106189775) (a:=3965) (b:=869) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n133 : BankLB1 162279 2374 7 :=
  moveBank [(1,19),(0,21),(5,22),(2,18),(13,1),(12,3),(17,4),(14,0),(7,13),(6,15),(11,16),(8,12)] (by decide +kernel) n121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n134 : BankLB1 13578291 3148 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13578291) (a:=3148) (k:=7) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n135 : BankLB1 6125015 1358 8 :=
  moveBank [(1,19),(7,1),(0,22),(12,16),(6,4),(18,10),(2,18),(14,12),(8,0),(20,6)] (by decide +kernel) n123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n136 : BankLB1 14421495 3402 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=14421495) (a:=3402) (k:=8) (rq:=0) 0x3ffffffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n137 : BankLB1 14646775 3406 10 :=
  subRefute1From_of_rootFree1 (quickCert (m:=14646775) (a:=3406) (k:=10) (rq:=0) 0xffffffffffffffffffffffff 0x820820 0x8618a2 [(162279,8),(13578291,8),(6125015,9),(14421495,9)] (by decide +kernel) (ball_cons (samePool1 (m:=162279) (a:=inpA1 3406) (b:=inpA1 2374) (by decide +kernel) n133) (ball_cons (samePool1 (m:=13578291) (a:=inpA1 3406) (b:=inpA1 3148) (by decide +kernel) n134) (ball_cons (samePool1 (m:=6125015) (a:=inpA1 3406) (b:=inpA1 1358) (by decide +kernel) n135) (ball_cons (samePool1 (m:=14421495) (a:=inpA1 3406) (b:=inpA1 3402) (by decide +kernel) n136) ball_nil)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n138 : BankLB1 16777215 3918 11 :=
  subRefute1From_of_rootFree1 (quickCert (m:=16777215) (a:=3918) (k:=11) (rq:=0) 0x7fffffffffffffffffffffffffffffffffff 0x20 0x20 [(14646775,11)] (by decide +kernel) (ball_cons (samePool1 (m:=14646775) (a:=inpA1 3918) (b:=inpA1 3406) (by decide +kernel) n137) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3966 : RF1 68719476735 3966 13 3966 :=
  cutExact1 (m:=68719476735) (n:=16777215) (a:=3966) (b:=3918) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n138

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n140 : BankLB1 62415 839 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=62415) (a:=839) (k:=6) (rq:=0) 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n141 : BankLB1 7188507 1613 6 :=
  moveBank [(1,13),(0,12),(3,14),(4,15),(4,2),(16,3),(19,7),(18,6),(21,8),(22,9)] (by decide +kernel) n140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n142 : BankLB1 7989120 1806 6 :=
  moveBank [(7,13),(8,12),(9,14),(10,15),(7,1),(9,0),(10,2),(16,3),(19,7),(20,6),(21,8),(22,9)] (by decide +kernel) n140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n143 : BankLB1 3993615 845 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=3993615) (a:=845) (k:=6) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n144 : BankLB1 112347 1607 6 :=
  moveBank [(7,19),(9,21),(6,18),(10,20),(4,2),(16,14)] (by decide +kernel) n143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n145 : BankLB1 124830 1799 6 :=
  moveBank [(1,19),(3,21),(2,18),(4,20),(7,1),(9,3),(8,0),(10,2),(14,12),(16,14)] (by decide +kernel) n143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n146 : BankLB1 3994560 846 6 :=
  moveBank [(20,18),(7,1),(9,3),(8,0),(6,2),(14,12)] (by decide +kernel) n143

namespace B7
abbrev f := reject1C 8255455 0x7ffffffffffffffffffffffff 0x20820820820
def l0 : List St := roots1C 8255455 1871 10 0 0x7ffffffffffffffffffffffff 0x20820820820 0x238e38e38e3 [(62415,7),(7188507,7),(7989120,7),(112347,7),(124830,7),(3993615,7),(3994560,7)]
def l1 : List St := l0.take 4
def l2 : List St := l0.drop 4
def l3 : List St := l1.take 2
def l4 : List St := l1.drop 2
def l5 : List St := l3.take 1
def l6 : List St := l3.drop 1
def w7 : W := copiedW 0x1f 0x3fffff 0x700e01c0380700e01c03807 0x1000001000 0x0
def w8 : W := copiedW 0x7c0 0xfffffc00000 0x380700e01c0380700e01c038 0x40000040 0x0
def w9 : W := copiedW 0x1f000 0x1ffffffff00000000000 0xc0180300600c0180300600c0 0x0 0x0
def w10 : W := copiedW 0x41041 0x7ff000000007ff 0x1082104208410821042084108 0x1001000 0x0
def w11 : W := copiedW 0x104104 0x3ff800001ffc00000 0x40280500a0140280500a01402 0x40040 0x0
def w12 : W := copiedW 0x208208 0xffe00000000ffe003ff800 0x801002004008010020040080 0x0 0x0
def w13 : W := copiedW 0x410410 0x7ff001ffc0000000000000000 0x240480901202404809012024 0x1040000001 0x0
def s14 : St := ⟨0x0,0x218628a1862,[w7,w8,w9,w10,w11,w12,w13]⟩
def l15 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s14
def l16 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s14
def l17 : List St := l15.take 16
def l18 : List St := l15.drop 16
def l19 : List St := l17.take 7
def l20 : List St := l17.drop 7
def l21 : List St := l19.take 6
def l22 : List St := l19.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : l21.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : l22.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h25 : l19.all (f 9 1) = true := splitGroup l19 6 h23 h24
def l26 : List St := l20.take 4
def l27 : List St := l20.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h28 : l26.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h29 : l27.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h30 : l20.all (f 9 1) = true := splitGroup l20 4 h28 h29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h31 : l17.all (f 9 1) = true := splitGroup l17 7 h25 h30
def l32 : List St := l18.take 4
def l33 : List St := l18.drop 4
def l34 : List St := l32.take 1
def l35 : List St := l32.drop 1
def w36 : W := copiedW 0x417c1 0x7fffffffc007ff 0x1382704e09c1382704e09c138 0x0 0x0
def s37 : St := ⟨0x417c1,0x218628a1862,[w36,w7,w9,w11,w12,w13]⟩
def l38 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s37
def l39 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s37
def l40 : List St := l38.take 11
def l41 : List St := l38.drop 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h42 : l40.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h43 : l41.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h44 : l38.all (f 8 1) = true := splitGroup l38 11 h42 h43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h45 : l39.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h46 : l34.all (f 9 1) = true := singletonGroup (x:=s37) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s37 l38 l39 (by decide +kernel) rfl rfl h44 h45)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h47 : l35.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h48 : l32.all (f 9 1) = true := splitGroup l32 1 h46 h47
def l49 : List St := l33.take 13
def l50 : List St := l33.drop 13
def l51 : List St := l49.take 6
def l52 : List St := l49.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h53 : l51.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h54 : l52.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h55 : l49.all (f 9 1) = true := splitGroup l49 6 h53 h54
def l56 : List St := l50.take 4
def l57 : List St := l50.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h58 : l56.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h59 : l57.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h60 : l50.all (f 9 1) = true := splitGroup l50 4 h58 h59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h61 : l33.all (f 9 1) = true := splitGroup l33 13 h55 h60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h62 : l18.all (f 9 1) = true := splitGroup l18 4 h48 h61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h63 : l15.all (f 9 1) = true := splitGroup l15 16 h31 h62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h64 : l16.all (f 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h65 : l5.all (f 10 1) = true := singletonGroup (x:=s14) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=7) (nu:=1) s14 l15 l16 (by decide +kernel) rfl rfl h63 h64)
def w66 : W := copiedW 0x7c0000 0x7ffffe0000000000000000000 0x700e01c0380700e01c0380700 0x1040001 0x0
def s67 : St := ⟨0x0,0x21861861861,[w7,w8,w66,w10,w11,w12,w13]⟩
def l68 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s67
def l69 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s67
def l70 : List St := l68.take 16
def l71 : List St := l68.drop 16
def l72 : List St := l70.take 7
def l73 : List St := l70.drop 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h74 : l72.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h75 : l73.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h76 : l70.all (f 9 1) = true := splitGroup l70 7 h74 h75
def l77 : List St := l71.take 11
def l78 : List St := l71.drop 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h79 : l77.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h80 : l78.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h81 : l71.all (f 9 1) = true := splitGroup l71 11 h79 h80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h82 : l68.all (f 9 1) = true := splitGroup l68 16 h76 h81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h83 : l69.all (f 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h84 : l6.all (f 10 1) = true := singletonGroup (x:=s67) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=7) (nu:=1) s67 l68 l69 (by decide +kernel) rfl rfl h82 h83)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h85 : l3.all (f 10 1) = true := splitGroup l3 1 h65 h84
def l86 : List St := l4.take 1
def l87 : List St := l4.drop 1
def s88 : St := ⟨0x0,0x218a18618a1,[w7,w9,w66,w10,w11,w12,w13]⟩
def l89 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s88
def l90 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s88
def l91 : List St := l89.take 20
def l92 : List St := l89.drop 20
def l93 : List St := l91.take 9
def l94 : List St := l91.drop 9
def l95 : List St := l93.take 6
def l96 : List St := l93.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h97 : l95.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h98 : l96.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h99 : l93.all (f 9 1) = true := splitGroup l93 6 h97 h98
def l100 : List St := l94.take 4
def l101 : List St := l94.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h102 : l100.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h103 : l101.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h104 : l94.all (f 9 1) = true := splitGroup l94 4 h102 h103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h105 : l91.all (f 9 1) = true := splitGroup l91 9 h99 h104
def l106 : List St := l92.take 13
def l107 : List St := l92.drop 13
def l108 : List St := l106.take 9
def l109 : List St := l106.drop 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h110 : l108.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h111 : l109.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h112 : l106.all (f 9 1) = true := splitGroup l106 9 h110 h111
def l113 : List St := l107.take 6
def l114 : List St := l107.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h115 : l113.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h116 : l114.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h117 : l107.all (f 9 1) = true := splitGroup l107 6 h115 h116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h118 : l92.all (f 9 1) = true := splitGroup l92 13 h112 h117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h119 : l89.all (f 9 1) = true := splitGroup l89 20 h105 h118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h120 : l90.all (f 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h121 : l86.all (f 10 1) = true := singletonGroup (x:=s88) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=7) (nu:=1) s88 l89 l90 (by decide +kernel) rfl rfl h119 h120)
def s122 : St := ⟨0x0,0x22861862861,[w8,w9,w66,w10,w11,w12,w13]⟩
def l123 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s122
def l124 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s122
def l125 : List St := l123.take 20
def l126 : List St := l123.drop 20
def l127 : List St := l125.take 9
def l128 : List St := l125.drop 9
def l129 : List St := l127.take 6
def l130 : List St := l127.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h131 : l129.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h132 : l130.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h133 : l127.all (f 9 1) = true := splitGroup l127 6 h131 h132
def l134 : List St := l128.take 4
def l135 : List St := l128.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h136 : l134.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h137 : l135.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h138 : l128.all (f 9 1) = true := splitGroup l128 4 h136 h137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h139 : l125.all (f 9 1) = true := splitGroup l125 9 h133 h138
def l140 : List St := l126.take 14
def l141 : List St := l126.drop 14
def l142 : List St := l140.take 10
def l143 : List St := l140.drop 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h144 : l142.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h145 : l143.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h146 : l140.all (f 9 1) = true := splitGroup l140 10 h144 h145
def l147 : List St := l141.take 6
def l148 : List St := l141.drop 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h149 : l147.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h150 : l148.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h151 : l141.all (f 9 1) = true := splitGroup l141 6 h149 h150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h152 : l126.all (f 9 1) = true := splitGroup l126 14 h146 h151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h153 : l123.all (f 9 1) = true := splitGroup l123 20 h139 h152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h154 : l124.all (f 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h155 : l87.all (f 10 1) = true := singletonGroup (x:=s122) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=7) (nu:=1) s122 l123 l124 (by decide +kernel) rfl rfl h153 h154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h156 : l4.all (f 10 1) = true := splitGroup l4 1 h121 h155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h157 : l1.all (f 10 1) = true := splitGroup l1 2 h85 h156
def s158 : St := ⟨0x0,0x21861861861,[w7,w8,w9,w66,w10,w11,w12,w13]⟩
def l159 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s158
def l160 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 9 s158
def l161 : List St := l159.take 27
def l162 : List St := l159.drop 27
def l163 : List St := l161.take 18
def l164 : List St := l161.drop 18
def l165 : List St := l163.take 11
def l166 : List St := l163.drop 11
def l167 : List St := l165.take 10
def l168 : List St := l165.drop 10
def l169 : List St := l167.take 4
def l170 : List St := l167.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h171 : l169.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h172 : l170.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h173 : l167.all (f 9 1) = true := splitGroup l167 4 h171 h172
def w174 : W := copiedW 0x10411f 0x3ff800001ffffffff 0x40780f01e03c0780f01e03c07 0x0 0x0
def s175 : St := ⟨0x10411f,0x21861861861,[w174,w8,w9,w66,w10,w12,w13]⟩
def l176 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s175
def l177 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s175
def l178 : List St := l176.take 27
def l179 : List St := l176.drop 27
def l180 : List St := l178.take 11
def l181 : List St := l178.drop 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h182 : l180.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h183 : l181.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h184 : l178.all (f 8 1) = true := splitGroup l178 11 h182 h183
def l185 : List St := l179.take 1
def l186 : List St := l179.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h187 : l185.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h188 : l186.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h189 : l179.all (f 8 1) = true := splitGroup l179 1 h187 h188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h190 : l176.all (f 8 1) = true := splitGroup l176 27 h184 h189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h191 : l177.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h192 : l168.all (f 9 1) = true := singletonGroup (x:=s175) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s175 l176 l177 (by decide +kernel) rfl rfl h190 h191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h193 : l165.all (f 9 1) = true := splitGroup l165 10 h173 h192
def l194 : List St := l166.take 2
def l195 : List St := l166.drop 2
def l196 : List St := l194.take 1
def l197 : List St := l194.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h198 : l196.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h199 : l197.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h200 : l194.all (f 9 1) = true := splitGroup l194 1 h198 h199
def l201 : List St := l195.take 4
def l202 : List St := l195.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h203 : l201.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h204 : l202.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h205 : l195.all (f 9 1) = true := splitGroup l195 4 h203 h204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h206 : l166.all (f 9 1) = true := splitGroup l166 2 h200 h205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h207 : l163.all (f 9 1) = true := splitGroup l163 11 h193 h206
def l208 : List St := l164.take 8
def l209 : List St := l164.drop 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h210 : l208.all (f 9 1) = true := by decide +kernel
def s211 : St := ⟨0x417c1,0x21861861861,[w36,w7,w9,w66,w11,w12,w13]⟩
def l212 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s211
def l213 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s211
def l214 : List St := l212.take 21
def l215 : List St := l212.drop 21
def l216 : List St := l214.take 20
def l217 : List St := l214.drop 20
def l218 : List St := l216.take 5
def l219 : List St := l216.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h220 : l218.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h221 : l219.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h222 : l216.all (f 8 1) = true := splitGroup l216 5 h220 h221
def s223 : St := ⟨0x10411f,0x21861861861,[w174,w36,w9,w66,w12,w13]⟩
def l224 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 7 s223
def l225 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 7 s223
def l226 : List St := l224.take 25
def l227 : List St := l224.drop 25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h228 : l226.all (f 7 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h229 : l227.all (f 7 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h230 : l224.all (f 7 1) = true := splitGroup l224 25 h228 h229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h231 : l225.all (f 7 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h232 : l217.all (f 8 1) = true := singletonGroup (x:=s223) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=5) (nu:=1) s223 l224 l225 (by decide +kernel) rfl rfl h230 h231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h233 : l214.all (f 8 1) = true := splitGroup l214 20 h222 h232
def l234 : List St := l215.take 12
def l235 : List St := l215.drop 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h236 : l234.all (f 8 1) = true := by decide +kernel
def l237 : List St := l235.take 1
def l238 : List St := l235.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h239 : l237.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h240 : l238.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h241 : l235.all (f 8 1) = true := splitGroup l235 1 h239 h240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h242 : l215.all (f 8 1) = true := splitGroup l215 12 h236 h241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h243 : l212.all (f 8 1) = true := splitGroup l212 21 h233 h242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h244 : l213.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h245 : l209.all (f 9 1) = true := singletonGroup (x:=s211) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s211 l212 l213 (by decide +kernel) rfl rfl h243 h244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h246 : l164.all (f 9 1) = true := splitGroup l164 8 h210 h245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h247 : l161.all (f 9 1) = true := splitGroup l161 18 h207 h246
def l248 : List St := l162.take 19
def l249 : List St := l162.drop 19
def l250 : List St := l248.take 4
def l251 : List St := l248.drop 4
def l252 : List St := l250.take 1
def l253 : List St := l250.drop 1
def s254 : St := ⟨0x417c1,0x21821861821,[w36,w8,w7,w9,w66,w11,w12,w13]⟩
def l255 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s254
def l256 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s254
def l257 : List St := l255.take 17
def l258 : List St := l255.drop 17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h259 : l257.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h260 : l258.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h261 : l255.all (f 8 1) = true := splitGroup l255 17 h259 h260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h262 : l256.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h263 : l252.all (f 9 1) = true := singletonGroup (x:=s254) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s254 l255 l256 (by decide +kernel) rfl rfl h261 h262)
def l264 : List St := l253.take 1
def l265 : List St := l253.drop 1
def s266 : St := ⟨0x417c1,0x21860860861,[w36,w10,w7,w9,w66,w11,w12,w13]⟩
def l267 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s266
def l268 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s266
def l269 : List St := l267.take 16
def l270 : List St := l267.drop 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h271 : l269.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h272 : l270.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h273 : l267.all (f 8 1) = true := splitGroup l267 16 h271 h272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h274 : l268.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h275 : l264.all (f 9 1) = true := singletonGroup (x:=s266) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s266 l267 l268 (by decide +kernel) rfl rfl h273 h274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h276 : l265.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h277 : l253.all (f 9 1) = true := splitGroup l253 1 h275 h276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h278 : l250.all (f 9 1) = true := splitGroup l250 1 h263 h277
def l279 : List St := l251.take 5
def l280 : List St := l251.drop 5
def l281 : List St := l279.take 3
def l282 : List St := l279.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h283 : l281.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h284 : l282.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h285 : l279.all (f 9 1) = true := splitGroup l279 3 h283 h284
def l286 : List St := l280.take 7
def l287 : List St := l280.drop 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h288 : l286.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h289 : l287.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h290 : l280.all (f 9 1) = true := splitGroup l280 7 h288 h289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h291 : l251.all (f 9 1) = true := splitGroup l251 5 h285 h290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h292 : l248.all (f 9 1) = true := splitGroup l248 4 h278 h291
def l293 : List St := l249.take 2
def l294 : List St := l249.drop 2
def l295 : List St := l293.take 1
def l296 : List St := l293.drop 1
def w297 : W := copiedW 0x21f208 0xfffffffffffffe003ff800 0xc0180300600c0180300600c0 0x0 0x0
def s298 : St := ⟨0x21f208,0x21861861861,[w297,w7,w8,w66,w10,w11,w13]⟩
def l299 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s298
def l300 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s298
def l301 : List St := l299.take 18
def l302 : List St := l299.drop 18
def l303 : List St := l301.take 15
def l304 : List St := l301.drop 15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h305 : l303.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h306 : l304.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h307 : l301.all (f 8 1) = true := splitGroup l301 15 h305 h306
def l308 : List St := l302.take 5
def l309 : List St := l302.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h310 : l308.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h311 : l309.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h312 : l302.all (f 8 1) = true := splitGroup l302 5 h310 h311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h313 : l299.all (f 8 1) = true := splitGroup l299 18 h307 h312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h314 : l300.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h315 : l295.all (f 9 1) = true := singletonGroup (x:=s298) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s298 l299 l300 (by decide +kernel) rfl rfl h313 h314)
def s316 : St := ⟨0x21f208,0x21861861861,[w297,w9,w7,w8,w66,w10,w11,w13]⟩
def l317 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s316
def l318 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h319 : l317.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h320 : l318.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h321 : l296.all (f 9 1) = true := singletonGroup (x:=s316) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s316 l317 l318 (by decide +kernel) rfl rfl h319 h320)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h322 : l293.all (f 9 1) = true := splitGroup l293 1 h315 h321
def l323 : List St := l294.take 5
def l324 : List St := l294.drop 5
def l325 : List St := l323.take 1
def l326 : List St := l323.drop 1
def s327 : St := ⟨0x21f208,0x21861861861,[w297,w12,w7,w8,w66,w10,w11,w13]⟩
def l328 : List St := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s327
def l329 : List St := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820 8 s327
def l330 : List St := l328.take 20
def l331 : List St := l328.drop 20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h332 : l330.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h333 : l331.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h334 : l328.all (f 8 1) = true := splitGroup l328 20 h332 h333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h335 : l329.all (f 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h336 : l325.all (f 9 1) = true := singletonGroup (x:=s327) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=6) (nu:=1) s327 l328 l329 (by decide +kernel) rfl rfl h334 h335)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h337 : l326.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h338 : l323.all (f 9 1) = true := splitGroup l323 1 h336 h337
def l339 : List St := l324.take 12
def l340 : List St := l324.drop 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h341 : l339.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h342 : l340.all (f 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h343 : l324.all (f 9 1) = true := splitGroup l324 12 h341 h342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h344 : l294.all (f 9 1) = true := splitGroup l294 5 h338 h343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h345 : l249.all (f 9 1) = true := splitGroup l249 2 h322 h344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h346 : l162.all (f 9 1) = true := splitGroup l162 19 h292 h345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h347 : l159.all (f 9 1) = true := splitGroup l159 27 h247 h346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h348 : l160.all (f 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h349 : l2.all (f 10 1) = true := singletonGroup (x:=s158) (by decide +kernel) (fromKids (m:=8255455) (p:=0x7ffffffffffffffffffffffff) (g:=0x20820820820) (k:=7) (nu:=1) s158 l159 l160 (by decide +kernel) rfl rfl h347 h348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h350 : l0.all (f 10 1) = true := splitGroup l0 4 h157 h349
end B7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n147 : BankLB1 8255455 1871 10 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=8255455) (a:=1871) (k:=10) (r:=0) 0x7ffffffffffffffffffffffff 0x20820820820 0x238e38e38e3 [(62415,7),(7188507,7),(7989120,7),(112347,7),(124830,7),(3993615,7),(3994560,7)] B7.l0 (checkNodeA_mk (by decide +kernel)) rfl B7.h350 (ball_cons (samePool1 (m:=62415) (a:=inpA1 1871) (b:=inpA1 839) (by decide +kernel) n140) (ball_cons (samePool1 (m:=7188507) (a:=inpA1 1871) (b:=inpA1 1613) (by decide +kernel) n141) (ball_cons (samePool1 (m:=7989120) (a:=inpA1 1871) (b:=inpA1 1806) (by decide +kernel) n142) (ball_cons (samePool1 (m:=112347) (a:=inpA1 1871) (b:=inpA1 1607) (by decide +kernel) n144) (ball_cons (samePool1 (m:=124830) (a:=inpA1 1871) (b:=inpA1 1799) (by decide +kernel) n145) (ball_cons (samePool1 (m:=3993615) (a:=inpA1 1871) (b:=inpA1 845) (by decide +kernel) n143) (ball_cons (samePool1 (m:=3994560) (a:=inpA1 1871) (b:=inpA1 846) (by decide +kernel) n146) ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3967 : RF1 68719476735 3967 13 3967 :=
  cutExact1 (m:=68719476735) (n:=8255455) (a:=3967) (b:=1871) (q:=10) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n149 : BankLB1 26850099225 1545 7 :=
  moveBank [(30,0),(34,3),(33,2),(30,12),(4,15),(34,14),(18,6),(22,9),(21,8)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top3999 : RF1 68719476735 3999 13 3999 :=
  cutExact1 (m:=68719476735) (n:=26850099225) (a:=3999) (b:=1545) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4015 : RF1 68719476735 4015 13 4015 :=
  cutExact1 (m:=68719476735) (n:=14176800781) (a:=4015) (b:=805) (q:=8) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n152 : BankLB1 5506389 1283 7 :=
  moveBank [(18,2),(22,0),(20,4),(22,8),(20,6),(18,10)] (by decide +kernel) n46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4023 : RF1 68719476735 4023 13 4023 :=
  cutExact1 (m:=68719476735) (n:=5506389) (a:=4023) (b:=1283) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n154 : BankLB1 54093 771 7 :=
  moveBank [(12,0),(14,3),(15,2),(8,9)] (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4027 : RF1 68719476735 4027 13 4027 :=
  cutExact1 (m:=68719476735) (n:=54093) (a:=4027) (b:=771) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n156 : BankLB1 5506389 1289 7 :=
  moveBank [(6,2),(8,0),(10,4),(18,20)] (by decide +kernel) n46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4029 : RF1 68719476735 4029 13 4029 :=
  cutExact1 (m:=68719476735) (n:=5506389) (a:=4029) (b:=1289) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4030 : RF1 68719476735 4030 13 4030 :=
  cutExact1 (m:=68719476735) (n:=54093) (a:=4030) (b:=774) (q:=7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n159 : BankLB1 10918464 2574 6 :=
  moveBank [(12,5),(15,17),(15,23),(18,2),(21,14),(15,20),(6,4),(9,16),(11,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n160 : BankLB1 13958697792 806 6 :=
  moveBank [(30,5),(32,17),(33,23),(12,0),(14,12),(15,18),(6,4),(8,16),(9,22)] (by decide +kernel) n26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n161 : BankLB1 13962052416 810 6 :=
  moveBank [(30,5),(33,17),(32,23),(18,2),(21,14),(6,4),(9,16),(8,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n162 : BankLB1 39728601408 2342 6 :=
  moveBank [(30,5),(32,17),(35,23),(12,0),(14,12),(32,18),(6,4),(8,16),(11,22)] (by decide +kernel) n26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n163 : BankLB1 44034165312 2602 6 :=
  moveBank [(30,5),(33,17),(35,23),(18,2),(21,14),(35,20),(6,4),(9,16),(11,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n164 : BankLB1 48330365760 2862 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=48330365760) (a:=2862) (k:=9) (rq:=0) 0x7fffffffffffffff 0x20820820 0x228a28a2 [(10918464,7),(13958697792,7),(13962052416,7),(39728601408,7),(44034165312,7)] (by decide +kernel) (ball_cons (samePool1 (m:=10918464) (a:=inpA1 2862) (b:=inpA1 2574) (by decide +kernel) n159) (ball_cons (samePool1 (m:=13958697792) (a:=inpA1 2862) (b:=inpA1 806) (by decide +kernel) n160) (ball_cons (samePool1 (m:=13962052416) (a:=inpA1 2862) (b:=inpA1 810) (by decide +kernel) n161) (ball_cons (samePool1 (m:=39728601408) (a:=inpA1 2862) (b:=inpA1 2342) (by decide +kernel) n162) (ball_cons (samePool1 (m:=44034165312) (a:=inpA1 2862) (b:=inpA1 2602) (by decide +kernel) n163) ball_nil))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n165 : BankLB1 39738149221 2347 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=39738149221) (a:=2347) (k:=7) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n166 : BankLB1 56922210357 3432 7 :=
  moveBank [(5,30),(4,6),(2,18),(23,32),(22,8),(34,11)] (by decide +kernel) n165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n167 : BankLB1 147492 2308 3 :=
  moveBank [(5,22),(17,4),(2,23),(14,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n168 : BankLB1 196656 3076 3 :=
  moveBank [(5,22),(17,4),(17,23),(16,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n169 : BankLB1 4456465 1096 3 :=
  moveBank [(0,22),(18,4),(18,23),(0,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n170 : BankLB1 56922427445 3436 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=56922427445) (a:=3436) (k:=9) (rq:=0) 0xffffffffffffffff 0x20820820820 0x259658618a2 [(13045809,7),(13844532,7),(56908533813,8),(56922210357,8),(147492,4),(196656,4),(4456465,4)] (by decide +kernel) (ball_cons (samePool1 (m:=13045809) (a:=inpA1 3436) (b:=inpA1 3148) (by decide +kernel) n26) (ball_cons (samePool1 (m:=13844532) (a:=inpA1 3436) (b:=inpA1 3340) (by decide +kernel) n51) (ball_cons (samePool1 (m:=56908533813) (a:=inpA1 3436) (b:=inpA1 3428) (by decide +kernel) n83) (ball_cons (samePool1 (m:=56922210357) (a:=inpA1 3436) (b:=inpA1 3432) (by decide +kernel) n166) (ball_cons (samePool1 (m:=147492) (a:=inpA1 3436) (b:=inpA1 2308) (by decide +kernel) n167) (ball_cons (samePool1 (m:=196656) (a:=inpA1 3436) (b:=inpA1 3076) (by decide +kernel) n168) (ball_cons (samePool1 (m:=4456465) (a:=inpA1 3436) (b:=inpA1 1096) (by decide +kernel) n169) ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n171 : BankLB1 48330181485 2859 9 :=
  moveBank [(30,5),(33,17),(32,23),(18,2),(21,14),(3,12),(6,4),(9,16),(11,34),(8,22)] (by decide +kernel) n170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n172 : BankLB1 48330365805 2863 10 :=
  subRefute1From_of_rootFree1 (quickCert (m:=48330365805) (a:=2863) (k:=10) (rq:=0) 0xfffffffffffffffffffffffff 0x820 0x820 [(48330365760,10),(48330181485,10)] (by decide +kernel) (ball_cons (samePool1 (m:=48330365760) (a:=inpA1 2863) (b:=inpA1 2862) (by decide +kernel) n164) (ball_cons (samePool1 (m:=48330181485) (a:=inpA1 2863) (b:=inpA1 2859) (by decide +kernel) n171) ball_nil)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4031 : RF1 68719476735 4031 13 4031 :=
  cutExact1 (m:=68719476735) (n:=48330365805) (a:=4031) (b:=2863) (q:=10) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n172

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n174 : BankLB1 221565773 859 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=221565773) (a:=859) (k:=9) (rq:=0) 0xffffffffffffff 0x20 0x20 [(3461965,9)] (by decide +kernel) (ball_cons (samePool1 (m:=3461965) (a:=inpA1 859) (b:=inpA1 843) (by decide +kernel) n32) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n175 : BankLB1 27269531225 1627 9 :=
  moveBank [(30,12),(18,6),(34,14),(4,2),(22,8),(10,20),(28,26),(33,15),(21,9)] (by decide +kernel) n174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4063 : RF1 68719476735 4063 13 4063 :=
  cutExact1 (m:=68719476735) (n:=27269531225) (a:=4063) (b:=1627) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n177 : BankLB1 14176800768 868 6 :=
  moveBank [(27,5),(15,17),(33,23),(26,2),(32,20),(24,4),(12,16),(30,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n178 : BankLB1 30534647808 1828 6 :=
  moveBank [(27,5),(15,17),(33,23),(26,2),(32,20),(28,4),(34,22)] (by decide +kernel) n51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n179 : BankLB1 426086425 1613 7 :=
  moveBank [(24,18),(24,6),(28,20),(16,14),(4,2),(22,8),(27,21),(27,9)] (by decide +kernel) n86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n180 : BankLB1 477218560 1806 7 :=
  moveBank [(26,18),(14,12),(8,0),(20,6),(28,20),(16,14),(10,2),(22,8),(27,21),(9,3),(27,9)] (by decide +kernel) n86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n181 : BankLB1 9814671360 608 3 :=
  moveBank [(27,22),(33,4),(24,23),(30,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n182 : BankLB1 26172456960 1568 3 :=
  moveBank [(27,22),(33,4),(28,23),(34,5)] (by decide +kernel) n29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n183 : BankLB1 14176748352 866 5 :=
  moveBank [(26,18),(8,12),(32,6),(27,22),(9,16),(33,10),(24,23),(32,17),(30,11)] (by decide +kernel) n92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n184 : BankLB1 31625054045 1891 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31625054045) (a:=1891) (k:=8) (rq:=0) 0x7fffffffffffffff 0x20820 0x22924 [(9814671360,4),(26172456960,4),(14176748352,6)] (by decide +kernel) (ball_cons (samePool1 (m:=9814671360) (a:=inpA1 1891) (b:=inpA1 608) (by decide +kernel) n181) (ball_cons (samePool1 (m:=26172456960) (a:=inpA1 1891) (b:=inpA1 1568) (by decide +kernel) n182) (ball_cons (samePool1 (m:=14176748352) (a:=inpA1 1891) (b:=inpA1 866) (by decide +kernel) n183) ball_nil))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n185 : BankLB1 402751488 1540 3 :=
  moveBank [(27,22),(15,4),(28,23),(16,5)] (by decide +kernel) n29

namespace B8
abbrev f := reject1C 31632775005 0xffffffffffffffffffffffffffffffffffff 0x20820820820
def l0 : List St := roots1C 31632775005 1903 11 0 0xffffffffffffffffffffffffffffffffffff 0x20820820820 0x279e28e3924 [(14176800768,7),(30534647808,7),(426086425,8),(477218560,8),(31625054045,9),(402751488,4),(9814671360,4)]
def l1 : List St := l0.take 3
def l2 : List St := l0.drop 3
def l3 : List St := l1.take 1
def l4 : List St := l1.drop 1
def w5 : W := copiedW 0x1d 0xffffff 0x3003003003003003003003003003003003 0x1040040041 0x0
def w6 : W := copiedW 0x740 0xffffff000000 0xc00c00c00c00c00c00c00c00c00c00c00c 0x1040001041 0x0
def w7 : W := copiedW 0x1d000 0xfffffffff000000000000 0x10010010010010010010010010010010010 0x1001000000 0x0
def w8 : W := copiedW 0x740000 0xffffff000000000000000000000 0x60060060060060060060060060060060060 0x1041000041 0x0
def w9 : W := copiedW 0x740000000 0xffffff000000000000000000000000000000 0xc00c00c00c00c00c00c00c00c00c00c00c00 0x40041000 0x0
def w10 : W := copiedW 0x41041041 0xfff000000000000000fff000000000fff 0xa40a40a40a40a40a40a40a40a40a40a40a4 0x40040040 0x0
def w11 : W := copiedW 0x104104104 0xfff000000fff000000 0x541541541541541541541541541541541541 0x1040001000 0x0
def w12 : W := copiedW 0x208208208 0xfff000fff000000000fff000fff000 0x810810810810810810810810810810810810 0x0 0x0
def s13 : St := ⟨0x0,0x22860820821,[w5,w6,w7,w8,w9,w10,w11,w12]⟩
def l14 : List St := kidsLB 31632775005 0xffffffffffffffffffffffffffffffffffff 0x20820820820 10 s13
def l15 : List St := kidsLU 31632775005 0xffffffffffffffffffffffffffffffffffff 0x20820820820 10 s13
def l16 : List St := l14.take 2
def l17 : List St := l14.drop 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : l16.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : l17.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : l14.all (f 10 1) = true := splitGroup l14 2 h18 h19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : l15.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : l3.all (f 11 1) = true := singletonGroup (x:=s13) (by decide +kernel) (fromKids (m:=31632775005) (p:=0xffffffffffffffffffffffffffffffffffff) (g:=0x20820820820) (k:=8) (nu:=1) s13 l14 l15 (by decide +kernel) rfl rfl h20 h21)
def l23 : List St := l4.take 1
def l24 : List St := l4.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h25 : l23.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26 : l24.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h27 : l4.all (f 11 1) = true := splitGroup l4 1 h25 h26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h28 : l1.all (f 11 1) = true := splitGroup l1 1 h22 h27
def l29 : List St := l2.take 1
def l30 : List St := l2.drop 1
def w31 : W := copiedW 0x410410410 0xfff000000fff000fff000000000000000000 0x20a20a20a20a20a20a20a20a20a20a20a20a 0x1000000001 0x0
def s32 : St := ⟨0x0,0x218a0860860,[w5,w6,w7,w8,w9,w11,w12,w31]⟩
def l33 : List St := kidsLB 31632775005 0xffffffffffffffffffffffffffffffffffff 0x20820820820 10 s32
def l34 : List St := kidsLU 31632775005 0xffffffffffffffffffffffffffffffffffff 0x20820820820 10 s32
def l35 : List St := l33.take 4
def l36 : List St := l33.drop 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h37 : l35.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h38 : l36.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h39 : l33.all (f 10 1) = true := splitGroup l33 4 h37 h38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h40 : l34.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h41 : l29.all (f 11 1) = true := singletonGroup (x:=s32) (by decide +kernel) (fromKids (m:=31632775005) (p:=0xffffffffffffffffffffffffffffffffffff) (g:=0x20820820820) (k:=8) (nu:=1) s32 l33 l34 (by decide +kernel) rfl rfl h39 h40)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h42 : l30.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h43 : l2.all (f 11 1) = true := splitGroup l2 1 h41 h42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h44 : l0.all (f 11 1) = true := splitGroup l0 3 h28 h43
end B8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n186 : BankLB1 31632775005 1903 11 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=31632775005) (a:=1903) (k:=11) (r:=0) 0xffffffffffffffffffffffffffffffffffff 0x20820820820 0x279e28e3924 [(14176800768,7),(30534647808,7),(426086425,8),(477218560,8),(31625054045,9),(402751488,4),(9814671360,4)] B8.l0 (checkNodeA_mk (by decide +kernel)) rfl B8.h44 (ball_cons (samePool1 (m:=14176800768) (a:=inpA1 1903) (b:=inpA1 868) (by decide +kernel) n177) (ball_cons (samePool1 (m:=30534647808) (a:=inpA1 1903) (b:=inpA1 1828) (by decide +kernel) n178) (ball_cons (samePool1 (m:=426086425) (a:=inpA1 1903) (b:=inpA1 1613) (by decide +kernel) n179) (ball_cons (samePool1 (m:=477218560) (a:=inpA1 1903) (b:=inpA1 1806) (by decide +kernel) n180) (ball_cons (samePool1 (m:=31625054045) (a:=inpA1 1903) (b:=inpA1 1891) (by decide +kernel) n184) (ball_cons (samePool1 (m:=402751488) (a:=inpA1 1903) (b:=inpA1 1540) (by decide +kernel) n185) (ball_cons (samePool1 (m:=9814671360) (a:=inpA1 1903) (b:=inpA1 608) (by decide +kernel) n181) ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4079 : RF1 68719476735 4079 13 4079 :=
  cutExact1 (m:=68719476735) (n:=31632775005) (a:=4079) (b:=1903) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n188 : BankLB1 16244605 3911 10 :=
  moveBank [(21,14),(22,8),(23,32),(18,2),(3,12),(4,6),(5,30),(9,16),(11,34),(17,33)] (by decide +kernel) n107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n189 : BankLB1 1039654781 3927 11 :=
  subRefute1From_of_rootFree1 (quickCert (m:=1039654781) (a:=3927) (k:=11) (rq:=0) 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(16244605,11)] (by decide +kernel) (ball_cons (samePool1 (m:=16244605) (a:=inpA1 3927) (b:=inpA1 3911) (by decide +kernel) n188) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4087 : RF1 68719476735 4087 13 4087 :=
  cutExact1 (m:=68719476735) (n:=1039654781) (a:=4087) (b:=3927) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n189

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4091 : RF1 68719476735 4091 13 4091 :=
  cutExact1 (m:=68719476735) (n:=221565773) (a:=4091) (b:=859) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n192 : BankLB1 13958697805 869 8 :=
  moveBank [(9,12),(3,0),(15,6),(33,18),(8,14),(32,20),(30,21)] (by decide +kernel) n32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n193 : BankLB1 13962105677 877 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=13962105677) (a:=877) (k:=9) (rq:=0) 0xffffffffffffff 0x20 0x20 [(13958697805,9)] (by decide +kernel) (ball_cons (samePool1 (m:=13958697805) (a:=inpA1 877) (b:=inpA1 869) (by decide +kernel) n192) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4093 : RF1 68719476735 4093 13 4093 :=
  cutExact1 (m:=68719476735) (n:=13962105677) (a:=4093) (b:=877) (q:=9) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n193

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n195 : BankLB1 56922430837 3438 10 :=
  subRefute1From_of_rootFree1 (quickCert (m:=56922430837) (a:=3438) (k:=10) (rq:=0) 0xfffffffffffffffffffffffff 0x20 0x20 [(56922427445,10)] (by decide +kernel) (ball_cons (samePool1 (m:=56922427445) (a:=inpA1 3438) (b:=inpA1 3436) (by decide +kernel) n170) ball_nil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4094 : RF1 68719476735 4094 13 4094 :=
  cutExact1 (m:=68719476735) (n:=56922430837) (a:=4094) (b:=3438) (q:=10) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n195

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n197 : BankLB1 116508 1799 5 :=
  subRefute1From_of_rootFree1 (quickCert (m:=116508) (a:=1799) (k:=5) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n198 : BankLB1 218157069 853 5 :=
  moveBank [(27,3),(24,2),(26,4),(27,9),(0,8),(24,10),(12,14),(12,16)] (by decide +kernel) n197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n199 : BankLB1 218157888 854 5 :=
  moveBank [(27,3),(26,2),(24,4),(6,10),(12,16)] (by decide +kernel) n197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n200 : BankLB1 14176748352 882 5 :=
  subRefute1From_of_rootFree1 (quickCert (m:=14176748352) (a:=882) (k:=5) (rq:=0) 0xfffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n201 : BankLB1 688036416 2646 5 :=
  moveBank [(29,26),(15,33),(12,30),(17,32),(11,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n202 : BankLB1 738377772 2837 5 :=
  moveBank [(26,24),(29,26),(15,33),(14,30),(17,32),(3,9),(2,6),(5,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n203 : BankLB1 153957 2375 5 :=
  subRefute1From_of_rootFree1 (quickCert (m:=153957) (a:=2375) (k:=5) (rq:=0) 0x3ffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n204 : BankLB1 54093 839 5 :=
  moveBank [(15,17),(3,5),(9,11)] (by decide +kernel) n203

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n205 : BankLB1 620910949 2391 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=620910949) (a:=2391) (k:=6) (rq:=0) 0xfffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

namespace B9
abbrev f := reject1C 755161965 0x7fffffffffffffff 0x20820820820
def l0 : List St := roots1C 755161965 2903 8 0 0x7fffffffffffffff 0x20820820820 0x218a28a28a2 [(218157069,6),(218157888,6),(688036416,6),(738377772,6),(54093,6),(153957,6),(620910949,7)]
def l1 : List St := l0.take 13
def l2 : List St := l0.drop 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : l1.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : l2.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : l0.all (f 8 1) = true := splitGroup l0 13 h3 h4
end B9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n206 : BankLB1 755161965 2903 8 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=755161965) (a:=2903) (k:=8) (r:=0) 0x7fffffffffffffff 0x20820820820 0x218a28a28a2 [(218157069,6),(218157888,6),(688036416,6),(738377772,6),(54093,6),(153957,6),(620910949,7)] B9.l0 (checkNodeA_mk (by decide +kernel)) rfl B9.h5 (ball_cons (samePool1 (m:=218157069) (a:=inpA1 2903) (b:=inpA1 853) (by decide +kernel) n198) (ball_cons (samePool1 (m:=218157888) (a:=inpA1 2903) (b:=inpA1 854) (by decide +kernel) n199) (ball_cons (samePool1 (m:=688036416) (a:=inpA1 2903) (b:=inpA1 2646) (by decide +kernel) n201) (ball_cons (samePool1 (m:=738377772) (a:=inpA1 2903) (b:=inpA1 2837) (by decide +kernel) n202) (ball_cons (samePool1 (m:=54093) (a:=inpA1 2903) (b:=inpA1 839) (by decide +kernel) n204) (ball_cons (samePool1 (m:=153957) (a:=inpA1 2903) (b:=inpA1 2375) (by decide +kernel) n203) (ball_cons (samePool1 (m:=620910949) (a:=inpA1 2903) (b:=inpA1 2391) (by decide +kernel) n205) ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n207 : BankLB1 13958644557 867 5 :=
  moveBank [(30,3),(33,2),(32,4),(0,9),(30,8),(33,10),(6,15),(0,14),(30,16)] (by decide +kernel) n197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n208 : BankLB1 22548579669 1379 5 :=
  moveBank [(0,27),(2,24),(4,26),(6,33),(8,30),(10,32),(8,9),(10,6),(34,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n209 : BankLB1 26843547225 1635 5 :=
  moveBank [(9,3),(6,2),(10,4),(0,8),(33,15),(30,14),(34,16)] (by decide +kernel) n197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n210 : BankLB1 31138514781 1891 7 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31138514781) (a:=1891) (k:=7) (rq:=0) 0xfffffffff 0x20820 0x21861 [(13958644557,6),(22548579669,6),(26843547225,6)] (by decide +kernel) (ball_cons (samePool1 (m:=13958644557) (a:=inpA1 1891) (b:=inpA1 867) (by decide +kernel) n207) (ball_cons (samePool1 (m:=22548579669) (a:=inpA1 1891) (b:=inpA1 1379) (by decide +kernel) n208) (ball_cons (samePool1 (m:=26843547225) (a:=inpA1 1891) (b:=inpA1 1635) (by decide +kernel) n209) ball_nil))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n211 : BankLB1 30064887580 1831 7 :=
  moveBank [(8,0),(14,3),(2,4),(32,2),(9,30),(15,33),(14,34),(15,32),(10,6),(16,9),(15,10),(14,8)] (by decide +kernel) n210

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n212 : BankLB1 31138633565 1895 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31138633565) (a:=1895) (k:=8) (rq:=0) 0x7fffffffffffffff 0x820 0x820 [(31138514781,8),(30064887580,8)] (by decide +kernel) (ball_cons (samePool1 (m:=31138514781) (a:=inpA1 1895) (b:=inpA1 1891) (by decide +kernel) n210) (ball_cons (samePool1 (m:=30064887580) (a:=inpA1 1895) (b:=inpA1 1831) (by decide +kernel) n211) ball_nil)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n213 : BankLB1 56908537205 3431 8 :=
  moveBank [(5,3),(35,33),(11,9),(17,15)] (by decide +kernel) n212

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n214 : BankLB1 27262976025 1649 5 :=
  moveBank [(27,3),(24,2),(28,4),(27,9),(0,8),(28,10),(33,15),(30,14),(34,16)] (by decide +kernel) n197

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n215 : BankLB1 31625054045 1907 8 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31625054045) (a:=1907) (k:=8) (rq:=0) 0x7fffffffffffffff 0x20820 0x228a0 [(31138514781,8),(14176748352,6),(27262976025,6)] (by decide +kernel) (ball_cons (samePool1 (m:=31138514781) (a:=inpA1 1907) (b:=inpA1 1891) (by decide +kernel) n210) (ball_cons (samePool1 (m:=14176748352) (a:=inpA1 1907) (b:=inpA1 882) (by decide +kernel) n200) (ball_cons (samePool1 (m:=27262976025) (a:=inpA1 1907) (b:=inpA1 1649) (by decide +kernel) n214) ball_nil))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n216 : BankLB1 49073544000 2934 8 :=
  moveBank [(30,34),(33,10),(32,4),(35,28),(24,32),(27,8),(26,2),(29,26),(12,30),(15,6),(14,0),(17,24),(15,33),(27,3),(11,27)] (by decide +kernel) n215

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n217 : BankLB1 65431392000 3894 8 :=
  moveBank [(33,10),(32,4),(35,28),(35,32),(27,8),(26,2),(29,26),(16,30),(15,6),(14,0),(17,24),(27,3),(11,27)] (by decide +kernel) n215

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n218 : BankLB1 44711283264 2674 5 :=
  moveBank [(29,26),(35,32),(11,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n219 : BankLB1 61069066296 3633 5 :=
  moveBank [(28,24),(29,26),(34,30),(35,32),(3,9),(4,6),(5,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n220 : BankLB1 61069069824 3634 5 :=
  moveBank [(28,24),(29,26),(34,30),(35,32),(10,6),(11,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n221 : BankLB1 31138631709 1893 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31138631709) (a:=1893) (k:=6) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n222 : BankLB1 44711283305 2675 6 :=
  moveBank [(5,30),(11,34),(35,33),(29,32),(6,4),(5,3),(24,2),(5,12),(9,16),(35,15),(27,14)] (by decide +kernel) n221

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n223 : BankLB1 31625052189 1905 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=31625052189) (a:=1905) (k:=6) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n224 : BankLB1 53435436145 3187 6 :=
  moveBank [(34,27),(4,24),(10,28),(10,26),(30,3),(6,4),(6,2),(35,33),(5,30),(11,34),(29,32)] (by decide +kernel) n223

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n225 : BankLB1 249660 3847 6 :=
  subRefute1From_of_rootFree1 (quickCert (m:=249660) (a:=3847) (k:=6) (rq:=0) 0x7ffffffff 0x0 0x0 [] (by decide +kernel) ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n226 : BankLB1 61203287673 3683 6 :=
  moveBank [(9,3),(11,5),(6,2),(10,4),(0,8),(33,15),(35,17),(30,14),(34,16)] (by decide +kernel) n225

namespace B10
abbrev f := reject1C 62159588985 0xffffffffffffffff 0x820820820820
def l0 : List St := roots1C 62159588985 3699 8 0 0xffffffffffffffff 0x820820820820 0x8618628a28a2 [(26843547225,6),(27262976025,6),(44711283264,6),(61069066296,6),(61069069824,6),(44711283305,7),(53435436145,7),(61203287673,7)]
def l1 : List St := l0.take 18
def l2 : List St := l0.drop 18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : l1.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : l2.all (f 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : l0.all (f 8 1) = true := splitGroup l0 18 h3 h4
end B10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n227 : BankLB1 62159588985 3699 8 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=62159588985) (a:=3699) (k:=8) (r:=0) 0xffffffffffffffff 0x820820820820 0x8618628a28a2 [(26843547225,6),(27262976025,6),(44711283264,6),(61069066296,6),(61069069824,6),(44711283305,7),(53435436145,7),(61203287673,7)] B10.l0 (checkNodeA_mk (by decide +kernel)) rfl B10.h5 (ball_cons (samePool1 (m:=26843547225) (a:=inpA1 3699) (b:=inpA1 1635) (by decide +kernel) n209) (ball_cons (samePool1 (m:=27262976025) (a:=inpA1 3699) (b:=inpA1 1649) (by decide +kernel) n214) (ball_cons (samePool1 (m:=44711283264) (a:=inpA1 3699) (b:=inpA1 2674) (by decide +kernel) n218) (ball_cons (samePool1 (m:=61069066296) (a:=inpA1 3699) (b:=inpA1 3633) (by decide +kernel) n219) (ball_cons (samePool1 (m:=61069069824) (a:=inpA1 3699) (b:=inpA1 3634) (by decide +kernel) n220) (ball_cons (samePool1 (m:=44711283305) (a:=inpA1 3699) (b:=inpA1 2675) (by decide +kernel) n222) (ball_cons (samePool1 (m:=53435436145) (a:=inpA1 3699) (b:=inpA1 3187) (by decide +kernel) n224) (ball_cons (samePool1 (m:=61203287673) (a:=inpA1 3699) (b:=inpA1 3683) (by decide +kernel) n226) ball_nil)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n228 : BankLB1 1006882620 3863 8 :=
  moveBank [(16,34),(10,4),(14,30),(8,0),(2,6),(26,24),(17,35),(11,5),(15,33),(9,3)] (by decide +kernel) n227

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n229 : BankLB1 31625170973 1909 8 :=
  moveBank [(27,34),(24,4),(28,10),(26,28),(3,30),(24,6),(2,24),(33,35),(3,5),(27,11),(32,29),(15,33),(12,3),(16,9),(14,27)] (by decide +kernel) n227

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n230 : BankLB1 939753528 3605 5 :=
  moveBank [(28,24),(29,26),(15,33),(16,30),(17,32),(3,9),(4,6),(5,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n231 : BankLB1 55834787892 3365 5 :=
  moveBank [(34,27),(35,24),(32,26),(4,33),(5,30),(2,32),(16,9),(17,6),(14,8)] (by decide +kernel) n200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n232 : BankLB1 66521911357 3957 9 :=
  subRefute1From_of_rootFree1 (quickCert (m:=66521911357) (a:=3957) (k:=9) (rq:=0) 0x7ffffffffffffffffffffffff 0x820820 0x8e38e0 [(31625170973,9),(738377772,6),(939753528,6),(55834787892,6)] (by decide +kernel) (ball_cons (samePool1 (m:=31625170973) (a:=inpA1 3957) (b:=inpA1 1909) (by decide +kernel) n229) (ball_cons (samePool1 (m:=738377772) (a:=inpA1 3957) (b:=inpA1 2837) (by decide +kernel) n202) (ball_cons (samePool1 (m:=939753528) (a:=inpA1 3957) (b:=inpA1 3605) (by decide +kernel) n230) (ball_cons (samePool1 (m:=55834787892) (a:=inpA1 3957) (b:=inpA1 3365) (by decide +kernel) n231) ball_nil)))))

namespace B11
abbrev f := reject1C 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820
def l0 : List St := roots1C 66521915261 3959 11 0 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x218a28a28a28a2 [(755161965,9),(31138633565,9),(56908537205,9),(31625054045,9),(49073544000,9),(65431392000,9),(62159588985,9),(1006882620,9),(66521911357,10)]
def l1 : List St := l0.take 24
def l2 : List St := l0.drop 24
def l3 : List St := l1.take 7
def l4 : List St := l1.drop 7
def l5 : List St := l3.take 3
def l6 : List St := l3.drop 3
def l7 : List St := l5.take 1
def l8 : List St := l5.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : l7.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : l8.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : l5.all (f 11 1) = true := splitGroup l5 1 h9 h10
def l12 : List St := l6.take 2
def l13 : List St := l6.drop 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : l12.all (f 11 1) = true := by decide +kernel
def l15 : List St := l13.take 1
def l16 : List St := l13.drop 1
def w17 : W := copiedW 0x3d 0x7fffffffff 0x1800c006003001800c006003001800c006003 0x41000000 0x0
def w18 : W := copiedW 0xf40 0x3fffffffff8000000000 0x6003001800c006003001800c006003001800c 0x1000000000000 0x0
def w19 : W := copiedW 0x3d000 0x1fffffffffc0000000000000000000 0x1800c006003001800c006003001800c0060030 0x1000040000 0x0
def w20 : W := copiedW 0x3d000000 0x3ffe00000000000000000000000000000 0x1e00f007803c01e00f007803c01e00f007803c0 0x1040 0x0
def w21 : W := copiedW 0xf40000000 0xffffffc00000000000000000000000000000000 0xe007003801c00e007003801c00e007003801c00 0x40000000001 0x0
def w22 : W := copiedW 0x41001041 0x7ffc0000000007ffc0000000000000001fff 0x22011008804402201100880440220110088044 0x40040000000 0x0
def w23 : W := copiedW 0x104004104 0xfff8000000000fff8000000000 0x240920490248124092049024812409204902481 0x1000000000 0x0
def w24 : W := copiedW 0x208008208 0x3ffe0000000000001fff0000003ffe000 0x408204102081040820410208104082041020810 0x1000 0x0
def w25 : W := copiedW 0x410010410 0xfff8000001fff00000000000000000000000000 0x85042821410a085042821410a085042821410a 0x1000001 0x0
def s26 : St := ⟨0x0,0x20820820860860,[w17,w18,w19,w20,w21,w22,w23,w24,w25]⟩
def l27 : List St := kidsLB 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 s26
def l28 : List St := kidsLU 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 s26
def l29 : List St := l27.take 5
def l30 : List St := l27.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h31 : l29.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h32 : l30.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h33 : l27.all (f 10 1) = true := splitGroup l27 5 h31 h32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h34 : l28.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h35 : l15.all (f 11 1) = true := singletonGroup (x:=s26) (by decide +kernel) (fromKids (m:=66521915261) (p:=0xfffffffffffffffffffffffffffffffffffffff) (g:=0x20820820820820) (k:=8) (nu:=1) s26 l27 l28 (by decide +kernel) rfl rfl h33 h34)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h36 : l16.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h37 : l13.all (f 11 1) = true := splitGroup l13 1 h35 h36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h38 : l6.all (f 11 1) = true := splitGroup l6 2 h14 h37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h39 : l3.all (f 11 1) = true := splitGroup l3 3 h11 h38
def l40 : List St := l4.take 10
def l41 : List St := l4.drop 10
def l42 : List St := l40.take 1
def l43 : List St := l40.drop 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h44 : l42.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h45 : l43.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h46 : l40.all (f 11 1) = true := splitGroup l40 1 h44 h45
def l47 : List St := l41.take 5
def l48 : List St := l41.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h49 : l47.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h50 : l48.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h51 : l41.all (f 11 1) = true := splitGroup l41 5 h49 h50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h52 : l4.all (f 11 1) = true := splitGroup l4 10 h46 h51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h53 : l1.all (f 11 1) = true := splitGroup l1 7 h39 h52
def l54 : List St := l2.take 9
def l55 : List St := l2.drop 9
def l56 : List St := l54.take 7
def l57 : List St := l54.drop 7
def l58 : List St := l56.take 5
def l59 : List St := l56.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h60 : l58.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h61 : l59.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h62 : l56.all (f 11 1) = true := splitGroup l56 5 h60 h61
def l63 : List St := l57.take 1
def l64 : List St := l57.drop 1
def w65 : W := copiedW 0x820020820 0x3ffe0000007ffc000000 0x910488244122091048824412209104882441220 0x40040 0x0
def s66 : St := ⟨0x0,0x20820820821860,[w17,w18,w19,w21,w22,w23,w24,w25,w65]⟩
def l67 : List St := kidsLB 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 s66
def l68 : List St := kidsLU 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 s66
def l69 : List St := l67.take 5
def l70 : List St := l67.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h71 : l69.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h72 : l70.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h73 : l67.all (f 10 1) = true := splitGroup l67 5 h71 h72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h74 : l68.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h75 : l63.all (f 11 1) = true := singletonGroup (x:=s66) (by decide +kernel) (fromKids (m:=66521915261) (p:=0xfffffffffffffffffffffffffffffffffffffff) (g:=0x20820820820820) (k:=8) (nu:=1) s66 l67 l68 (by decide +kernel) rfl rfl h73 h74)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h76 : l64.all (f 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h77 : l57.all (f 11 1) = true := splitGroup l57 1 h75 h76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h78 : l54.all (f 11 1) = true := splitGroup l54 7 h62 h77
def l79 : List St := l55.take 2
def l80 : List St := l55.drop 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h81 : l79.all (f 11 1) = true := by decide +kernel
def s82 : St := ⟨0x0,0x20820820820820,[w17,w18,w19,w20,w21,w22,w23,w24,w25,w65]⟩
def l83 : List St := kidsLB 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 s82
def l84 : List St := kidsLU 66521915261 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 s82
def l85 : List St := l83.take 8
def l86 : List St := l83.drop 8
def l87 : List St := l85.take 5
def l88 : List St := l85.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h89 : l87.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h90 : l88.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h91 : l85.all (f 10 1) = true := splitGroup l85 5 h89 h90
def l92 : List St := l86.take 5
def l93 : List St := l86.drop 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h94 : l92.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h95 : l93.all (f 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h96 : l86.all (f 10 1) = true := splitGroup l86 5 h94 h95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h97 : l83.all (f 10 1) = true := splitGroup l83 8 h91 h96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h98 : l84.all (f 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h99 : l80.all (f 11 1) = true := singletonGroup (x:=s82) (by decide +kernel) (fromKids (m:=66521915261) (p:=0xfffffffffffffffffffffffffffffffffffffff) (g:=0x20820820820820) (k:=8) (nu:=1) s82 l83 l84 (by decide +kernel) rfl rfl h97 h98)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h100 : l55.all (f 11 1) = true := splitGroup l55 2 h81 h99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h101 : l2.all (f 11 1) = true := splitGroup l2 9 h78 h100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h102 : l0.all (f 11 1) = true := splitGroup l0 24 h53 h101
end B11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n233 : BankLB1 66521915261 3959 11 :=
  subRefute1From_of_rootFree1 (certifyRoots (m:=66521915261) (a:=3959) (k:=11) (r:=0) 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x218a28a28a28a2 [(755161965,9),(31138633565,9),(56908537205,9),(31625054045,9),(49073544000,9),(65431392000,9),(62159588985,9),(1006882620,9),(66521911357,10)] B11.l0 (checkNodeA_mk (by decide +kernel)) rfl B11.h102 (ball_cons (samePool1 (m:=755161965) (a:=inpA1 3959) (b:=inpA1 2903) (by decide +kernel) n206) (ball_cons (samePool1 (m:=31138633565) (a:=inpA1 3959) (b:=inpA1 1895) (by decide +kernel) n212) (ball_cons (samePool1 (m:=56908537205) (a:=inpA1 3959) (b:=inpA1 3431) (by decide +kernel) n213) (ball_cons (samePool1 (m:=31625054045) (a:=inpA1 3959) (b:=inpA1 1907) (by decide +kernel) n215) (ball_cons (samePool1 (m:=49073544000) (a:=inpA1 3959) (b:=inpA1 2934) (by decide +kernel) n216) (ball_cons (samePool1 (m:=65431392000) (a:=inpA1 3959) (b:=inpA1 3894) (by decide +kernel) n217) (ball_cons (samePool1 (m:=62159588985) (a:=inpA1 3959) (b:=inpA1 3699) (by decide +kernel) n227) (ball_cons (samePool1 (m:=1006882620) (a:=inpA1 3959) (b:=inpA1 3863) (by decide +kernel) n228) (ball_cons (samePool1 (m:=66521911357) (a:=inpA1 3959) (b:=inpA1 3957) (by decide +kernel) n232) ball_nil))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem top4095 : RF1 68719476735 4095 13 4095 :=
  cutExact1 (m:=68719476735) (n:=66521915261) (a:=4095) (b:=3959) (q:=11) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) n233

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n235 : RF1 68719476735 1023 13 0 :=
  unavailable1 (i:=5) (j:=4) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n236 : RF1 68719476735 1535 13 1024 :=
  unavailable1 (i:=23) (j:=21) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n237 : RF1 68719476735 1791 13 1536 :=
  unavailable1 (i:=5) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n238 : RF1 68719476735 1919 13 1792 :=
  unavailable1 (i:=5) (j:=1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n239 : RF1 68719476735 1983 13 1920 :=
  unavailable1 (i:=11) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n240 : RF1 68719476735 1999 13 1984 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n241 : RF1 68719476735 2007 13 2000 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n242 : RF1 68719476735 2011 13 2008 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n243 : RF1 68719476735 2013 13 2012 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n244 : RF1 68719476735 2014 13 2014 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n245 : RF1 68719476735 2015 13 2014 :=
  rootFree1_split 63 (A' := inpA1 2014) (by decide +kernel) n244 top2015

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n246 : RF1 68719476735 2015 13 2012 :=
  rootFree1_split 4032 (A' := inpA1 2013) (by decide +kernel) n243 n245

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n247 : RF1 68719476735 2015 13 2008 :=
  rootFree1_split 258048 (A' := inpA1 2011) (by decide +kernel) n242 n246

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n248 : RF1 68719476735 2015 13 2000 :=
  rootFree1_split 16515072 (A' := inpA1 2007) (by decide +kernel) n241 n247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n249 : RF1 68719476735 2015 13 1984 :=
  rootFree1_split 1056964608 (A' := inpA1 1999) (by decide +kernel) n240 n248

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n250 : RF1 68719476735 2023 13 2016 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n251 : RF1 68719476735 2027 13 2024 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n252 : RF1 68719476735 2029 13 2028 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n253 : RF1 68719476735 2030 13 2030 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n254 : RF1 68719476735 2031 13 2030 :=
  rootFree1_split 63 (A' := inpA1 2030) (by decide +kernel) n253 top2031

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n255 : RF1 68719476735 2031 13 2028 :=
  rootFree1_split 4032 (A' := inpA1 2029) (by decide +kernel) n252 n254

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n256 : RF1 68719476735 2031 13 2024 :=
  rootFree1_split 258048 (A' := inpA1 2027) (by decide +kernel) n251 n255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n257 : RF1 68719476735 2031 13 2016 :=
  rootFree1_split 16515072 (A' := inpA1 2023) (by decide +kernel) n250 n256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n258 : RF1 68719476735 2035 13 2032 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n259 : RF1 68719476735 2037 13 2036 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n260 : RF1 68719476735 2038 13 2038 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n261 : RF1 68719476735 2039 13 2038 :=
  rootFree1_split 63 (A' := inpA1 2038) (by decide +kernel) n260 top2039

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n262 : RF1 68719476735 2039 13 2036 :=
  rootFree1_split 4032 (A' := inpA1 2037) (by decide +kernel) n259 n261

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n263 : RF1 68719476735 2039 13 2032 :=
  rootFree1_split 258048 (A' := inpA1 2035) (by decide +kernel) n258 n262

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n264 : RF1 68719476735 2041 13 2040 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n265 : RF1 68719476735 2042 13 2042 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n266 : RF1 68719476735 2043 13 2042 :=
  rootFree1_split 63 (A' := inpA1 2042) (by decide +kernel) n265 top2043

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n267 : RF1 68719476735 2043 13 2040 :=
  rootFree1_split 4032 (A' := inpA1 2041) (by decide +kernel) n264 n266

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n268 : RF1 68719476735 2044 13 2044 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n269 : RF1 68719476735 2045 13 2044 :=
  rootFree1_split 63 (A' := inpA1 2044) (by decide +kernel) n268 top2045

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n270 : RF1 68719476735 2047 13 2046 :=
  rootFree1_split 63 (A' := inpA1 2046) (by decide +kernel) top2046 top2047

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n271 : RF1 68719476735 2047 13 2044 :=
  rootFree1_split 4032 (A' := inpA1 2045) (by decide +kernel) n269 n270

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n272 : RF1 68719476735 2047 13 2040 :=
  rootFree1_split 258048 (A' := inpA1 2043) (by decide +kernel) n267 n271

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n273 : RF1 68719476735 2047 13 2032 :=
  rootFree1_split 16515072 (A' := inpA1 2039) (by decide +kernel) n263 n272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n274 : RF1 68719476735 2047 13 2016 :=
  rootFree1_split 1056964608 (A' := inpA1 2031) (by decide +kernel) n257 n273

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n275 : RF1 68719476735 2047 13 1984 :=
  rootFree1_split 67645734912 (A' := inpA1 2015) (by decide +kernel) n249 n274

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n276 : RF1 68719476735 2047 13 1920 :=
  rootFree1_split 1090785345 (A' := inpA1 1983) (by decide +kernel) n239 n275

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n277 : RF1 68719476735 2047 13 1792 :=
  rootFree1_split 2181570690 (A' := inpA1 1919) (by decide +kernel) n238 n276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n278 : RF1 68719476735 2047 13 1536 :=
  rootFree1_split 4363141380 (A' := inpA1 1791) (by decide +kernel) n237 n277

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n279 : RF1 68719476735 2047 13 1024 :=
  rootFree1_split 8726282760 (A' := inpA1 1535) (by decide +kernel) n236 n278

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n280 : RF1 68719476735 2047 13 0 :=
  rootFree1_split 17452565520 (A' := inpA1 1023) (by decide +kernel) n235 n279

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n281 : RF1 68719476735 2559 13 2048 :=
  unavailable1 (i:=4) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n282 : RF1 68719476735 2815 13 2560 :=
  unavailable1 (i:=10) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n283 : RF1 68719476735 2943 13 2816 :=
  unavailable1 (i:=16) (j:=13) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n284 : RF1 68719476735 3007 13 2944 :=
  unavailable1 (i:=4) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n285 : RF1 68719476735 3023 13 3008 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n286 : RF1 68719476735 3031 13 3024 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n287 : RF1 68719476735 3035 13 3032 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n288 : RF1 68719476735 3037 13 3036 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n289 : RF1 68719476735 3038 13 3038 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n290 : RF1 68719476735 3039 13 3038 :=
  rootFree1_split 63 (A' := inpA1 3038) (by decide +kernel) n289 top3039

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n291 : RF1 68719476735 3039 13 3036 :=
  rootFree1_split 4032 (A' := inpA1 3037) (by decide +kernel) n288 n290

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n292 : RF1 68719476735 3039 13 3032 :=
  rootFree1_split 258048 (A' := inpA1 3035) (by decide +kernel) n287 n291

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n293 : RF1 68719476735 3039 13 3024 :=
  rootFree1_split 16515072 (A' := inpA1 3031) (by decide +kernel) n286 n292

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n294 : RF1 68719476735 3039 13 3008 :=
  rootFree1_split 1056964608 (A' := inpA1 3023) (by decide +kernel) n285 n293

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n295 : RF1 68719476735 3047 13 3040 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n296 : RF1 68719476735 3051 13 3048 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n297 : RF1 68719476735 3053 13 3052 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n298 : RF1 68719476735 3054 13 3054 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n299 : RF1 68719476735 3055 13 3054 :=
  rootFree1_split 63 (A' := inpA1 3054) (by decide +kernel) n298 top3055

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n300 : RF1 68719476735 3055 13 3052 :=
  rootFree1_split 4032 (A' := inpA1 3053) (by decide +kernel) n297 n299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n301 : RF1 68719476735 3055 13 3048 :=
  rootFree1_split 258048 (A' := inpA1 3051) (by decide +kernel) n296 n300

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n302 : RF1 68719476735 3055 13 3040 :=
  rootFree1_split 16515072 (A' := inpA1 3047) (by decide +kernel) n295 n301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n303 : RF1 68719476735 3059 13 3056 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n304 : RF1 68719476735 3061 13 3060 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n305 : RF1 68719476735 3062 13 3062 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n306 : RF1 68719476735 3063 13 3062 :=
  rootFree1_split 63 (A' := inpA1 3062) (by decide +kernel) n305 top3063

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n307 : RF1 68719476735 3063 13 3060 :=
  rootFree1_split 4032 (A' := inpA1 3061) (by decide +kernel) n304 n306

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n308 : RF1 68719476735 3063 13 3056 :=
  rootFree1_split 258048 (A' := inpA1 3059) (by decide +kernel) n303 n307

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n309 : RF1 68719476735 3065 13 3064 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n310 : RF1 68719476735 3066 13 3066 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n311 : RF1 68719476735 3067 13 3066 :=
  rootFree1_split 63 (A' := inpA1 3066) (by decide +kernel) n310 top3067

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n312 : RF1 68719476735 3067 13 3064 :=
  rootFree1_split 4032 (A' := inpA1 3065) (by decide +kernel) n309 n311

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n313 : RF1 68719476735 3068 13 3068 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n314 : RF1 68719476735 3069 13 3068 :=
  rootFree1_split 63 (A' := inpA1 3068) (by decide +kernel) n313 top3069

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n315 : RF1 68719476735 3071 13 3070 :=
  rootFree1_split 63 (A' := inpA1 3070) (by decide +kernel) top3070 top3071

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n316 : RF1 68719476735 3071 13 3068 :=
  rootFree1_split 4032 (A' := inpA1 3069) (by decide +kernel) n314 n315

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n317 : RF1 68719476735 3071 13 3064 :=
  rootFree1_split 258048 (A' := inpA1 3067) (by decide +kernel) n312 n316

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n318 : RF1 68719476735 3071 13 3056 :=
  rootFree1_split 16515072 (A' := inpA1 3063) (by decide +kernel) n308 n317

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n319 : RF1 68719476735 3071 13 3040 :=
  rootFree1_split 1056964608 (A' := inpA1 3055) (by decide +kernel) n302 n318

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n320 : RF1 68719476735 3071 13 3008 :=
  rootFree1_split 67645734912 (A' := inpA1 3039) (by decide +kernel) n294 n319

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n321 : RF1 68719476735 3071 13 2944 :=
  rootFree1_split 1090785345 (A' := inpA1 3007) (by decide +kernel) n284 n320

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n322 : RF1 68719476735 3071 13 2816 :=
  rootFree1_split 2181570690 (A' := inpA1 2943) (by decide +kernel) n283 n321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n323 : RF1 68719476735 3071 13 2560 :=
  rootFree1_split 4363141380 (A' := inpA1 2815) (by decide +kernel) n282 n322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n324 : RF1 68719476735 3071 13 2048 :=
  rootFree1_split 8726282760 (A' := inpA1 2559) (by decide +kernel) n281 n323

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n325 : RF1 68719476735 3327 13 3072 :=
  unavailable1 (i:=3) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n326 : RF1 68719476735 3455 13 3328 :=
  unavailable1 (i:=3) (j:=1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n327 : RF1 68719476735 3519 13 3456 :=
  unavailable1 (i:=9) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n328 : RF1 68719476735 3535 13 3520 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n329 : RF1 68719476735 3543 13 3536 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n330 : RF1 68719476735 3547 13 3544 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n331 : RF1 68719476735 3549 13 3548 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n332 : RF1 68719476735 3550 13 3550 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n333 : RF1 68719476735 3551 13 3550 :=
  rootFree1_split 63 (A' := inpA1 3550) (by decide +kernel) n332 top3551

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n334 : RF1 68719476735 3551 13 3548 :=
  rootFree1_split 4032 (A' := inpA1 3549) (by decide +kernel) n331 n333

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n335 : RF1 68719476735 3551 13 3544 :=
  rootFree1_split 258048 (A' := inpA1 3547) (by decide +kernel) n330 n334

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n336 : RF1 68719476735 3551 13 3536 :=
  rootFree1_split 16515072 (A' := inpA1 3543) (by decide +kernel) n329 n335

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n337 : RF1 68719476735 3551 13 3520 :=
  rootFree1_split 1056964608 (A' := inpA1 3535) (by decide +kernel) n328 n336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n338 : RF1 68719476735 3559 13 3552 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n339 : RF1 68719476735 3563 13 3560 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n340 : RF1 68719476735 3565 13 3564 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n341 : RF1 68719476735 3566 13 3566 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n342 : RF1 68719476735 3567 13 3566 :=
  rootFree1_split 63 (A' := inpA1 3566) (by decide +kernel) n341 top3567

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n343 : RF1 68719476735 3567 13 3564 :=
  rootFree1_split 4032 (A' := inpA1 3565) (by decide +kernel) n340 n342

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n344 : RF1 68719476735 3567 13 3560 :=
  rootFree1_split 258048 (A' := inpA1 3563) (by decide +kernel) n339 n343

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n345 : RF1 68719476735 3567 13 3552 :=
  rootFree1_split 16515072 (A' := inpA1 3559) (by decide +kernel) n338 n344

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n346 : RF1 68719476735 3571 13 3568 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n347 : RF1 68719476735 3573 13 3572 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n348 : RF1 68719476735 3574 13 3574 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n349 : RF1 68719476735 3575 13 3574 :=
  rootFree1_split 63 (A' := inpA1 3574) (by decide +kernel) n348 top3575

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n350 : RF1 68719476735 3575 13 3572 :=
  rootFree1_split 4032 (A' := inpA1 3573) (by decide +kernel) n347 n349

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n351 : RF1 68719476735 3575 13 3568 :=
  rootFree1_split 258048 (A' := inpA1 3571) (by decide +kernel) n346 n350

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n352 : RF1 68719476735 3577 13 3576 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n353 : RF1 68719476735 3578 13 3578 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n354 : RF1 68719476735 3579 13 3578 :=
  rootFree1_split 63 (A' := inpA1 3578) (by decide +kernel) n353 top3579

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n355 : RF1 68719476735 3579 13 3576 :=
  rootFree1_split 4032 (A' := inpA1 3577) (by decide +kernel) n352 n354

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n356 : RF1 68719476735 3580 13 3580 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n357 : RF1 68719476735 3581 13 3580 :=
  rootFree1_split 63 (A' := inpA1 3580) (by decide +kernel) n356 top3581

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n358 : RF1 68719476735 3583 13 3582 :=
  rootFree1_split 63 (A' := inpA1 3582) (by decide +kernel) top3582 top3583

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n359 : RF1 68719476735 3583 13 3580 :=
  rootFree1_split 4032 (A' := inpA1 3581) (by decide +kernel) n357 n358

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n360 : RF1 68719476735 3583 13 3576 :=
  rootFree1_split 258048 (A' := inpA1 3579) (by decide +kernel) n355 n359

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n361 : RF1 68719476735 3583 13 3568 :=
  rootFree1_split 16515072 (A' := inpA1 3575) (by decide +kernel) n351 n360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n362 : RF1 68719476735 3583 13 3552 :=
  rootFree1_split 1056964608 (A' := inpA1 3567) (by decide +kernel) n345 n361

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n363 : RF1 68719476735 3583 13 3520 :=
  rootFree1_split 67645734912 (A' := inpA1 3551) (by decide +kernel) n337 n362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n364 : RF1 68719476735 3583 13 3456 :=
  rootFree1_split 1090785345 (A' := inpA1 3519) (by decide +kernel) n327 n363

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n365 : RF1 68719476735 3583 13 3328 :=
  rootFree1_split 2181570690 (A' := inpA1 3455) (by decide +kernel) n326 n364

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n366 : RF1 68719476735 3583 13 3072 :=
  rootFree1_split 4363141380 (A' := inpA1 3327) (by decide +kernel) n325 n365

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n367 : RF1 68719476735 3711 13 3584 :=
  unavailable1 (i:=8) (j:=7) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n368 : RF1 68719476735 3775 13 3712 :=
  unavailable1 (i:=2) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n369 : RF1 68719476735 3791 13 3776 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n370 : RF1 68719476735 3799 13 3792 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n371 : RF1 68719476735 3803 13 3800 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n372 : RF1 68719476735 3805 13 3804 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n373 : RF1 68719476735 3806 13 3806 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n374 : RF1 68719476735 3807 13 3806 :=
  rootFree1_split 63 (A' := inpA1 3806) (by decide +kernel) n373 top3807

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n375 : RF1 68719476735 3807 13 3804 :=
  rootFree1_split 4032 (A' := inpA1 3805) (by decide +kernel) n372 n374

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n376 : RF1 68719476735 3807 13 3800 :=
  rootFree1_split 258048 (A' := inpA1 3803) (by decide +kernel) n371 n375

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n377 : RF1 68719476735 3807 13 3792 :=
  rootFree1_split 16515072 (A' := inpA1 3799) (by decide +kernel) n370 n376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n378 : RF1 68719476735 3807 13 3776 :=
  rootFree1_split 1056964608 (A' := inpA1 3791) (by decide +kernel) n369 n377

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n379 : RF1 68719476735 3815 13 3808 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n380 : RF1 68719476735 3819 13 3816 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n381 : RF1 68719476735 3821 13 3820 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n382 : RF1 68719476735 3822 13 3822 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n383 : RF1 68719476735 3823 13 3822 :=
  rootFree1_split 63 (A' := inpA1 3822) (by decide +kernel) n382 top3823

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n384 : RF1 68719476735 3823 13 3820 :=
  rootFree1_split 4032 (A' := inpA1 3821) (by decide +kernel) n381 n383

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n385 : RF1 68719476735 3823 13 3816 :=
  rootFree1_split 258048 (A' := inpA1 3819) (by decide +kernel) n380 n384

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n386 : RF1 68719476735 3823 13 3808 :=
  rootFree1_split 16515072 (A' := inpA1 3815) (by decide +kernel) n379 n385

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n387 : RF1 68719476735 3827 13 3824 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n388 : RF1 68719476735 3829 13 3828 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n389 : RF1 68719476735 3830 13 3830 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n390 : RF1 68719476735 3831 13 3830 :=
  rootFree1_split 63 (A' := inpA1 3830) (by decide +kernel) n389 top3831

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n391 : RF1 68719476735 3831 13 3828 :=
  rootFree1_split 4032 (A' := inpA1 3829) (by decide +kernel) n388 n390

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n392 : RF1 68719476735 3831 13 3824 :=
  rootFree1_split 258048 (A' := inpA1 3827) (by decide +kernel) n387 n391

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n393 : RF1 68719476735 3833 13 3832 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n394 : RF1 68719476735 3834 13 3834 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n395 : RF1 68719476735 3835 13 3834 :=
  rootFree1_split 63 (A' := inpA1 3834) (by decide +kernel) n394 top3835

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n396 : RF1 68719476735 3835 13 3832 :=
  rootFree1_split 4032 (A' := inpA1 3833) (by decide +kernel) n393 n395

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n397 : RF1 68719476735 3836 13 3836 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n398 : RF1 68719476735 3837 13 3836 :=
  rootFree1_split 63 (A' := inpA1 3836) (by decide +kernel) n397 top3837

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n399 : RF1 68719476735 3839 13 3838 :=
  rootFree1_split 63 (A' := inpA1 3838) (by decide +kernel) top3838 top3839

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n400 : RF1 68719476735 3839 13 3836 :=
  rootFree1_split 4032 (A' := inpA1 3837) (by decide +kernel) n398 n399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n401 : RF1 68719476735 3839 13 3832 :=
  rootFree1_split 258048 (A' := inpA1 3835) (by decide +kernel) n396 n400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n402 : RF1 68719476735 3839 13 3824 :=
  rootFree1_split 16515072 (A' := inpA1 3831) (by decide +kernel) n392 n401

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n403 : RF1 68719476735 3839 13 3808 :=
  rootFree1_split 1056964608 (A' := inpA1 3823) (by decide +kernel) n386 n402

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n404 : RF1 68719476735 3839 13 3776 :=
  rootFree1_split 67645734912 (A' := inpA1 3807) (by decide +kernel) n378 n403

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n405 : RF1 68719476735 3839 13 3712 :=
  rootFree1_split 1090785345 (A' := inpA1 3775) (by decide +kernel) n368 n404

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n406 : RF1 68719476735 3839 13 3584 :=
  rootFree1_split 2181570690 (A' := inpA1 3711) (by decide +kernel) n367 n405

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n407 : RF1 68719476735 3903 13 3840 :=
  unavailable1 (i:=1) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n408 : RF1 68719476735 3919 13 3904 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n409 : RF1 68719476735 3927 13 3920 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n410 : RF1 68719476735 3931 13 3928 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n411 : RF1 68719476735 3933 13 3932 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n412 : RF1 68719476735 3934 13 3934 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n413 : RF1 68719476735 3935 13 3934 :=
  rootFree1_split 63 (A' := inpA1 3934) (by decide +kernel) n412 top3935

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n414 : RF1 68719476735 3935 13 3932 :=
  rootFree1_split 4032 (A' := inpA1 3933) (by decide +kernel) n411 n413

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n415 : RF1 68719476735 3935 13 3928 :=
  rootFree1_split 258048 (A' := inpA1 3931) (by decide +kernel) n410 n414

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n416 : RF1 68719476735 3935 13 3920 :=
  rootFree1_split 16515072 (A' := inpA1 3927) (by decide +kernel) n409 n415

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n417 : RF1 68719476735 3935 13 3904 :=
  rootFree1_split 1056964608 (A' := inpA1 3919) (by decide +kernel) n408 n416

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n418 : RF1 68719476735 3943 13 3936 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n419 : RF1 68719476735 3947 13 3944 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n420 : RF1 68719476735 3949 13 3948 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n421 : RF1 68719476735 3950 13 3950 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n422 : RF1 68719476735 3951 13 3950 :=
  rootFree1_split 63 (A' := inpA1 3950) (by decide +kernel) n421 top3951

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n423 : RF1 68719476735 3951 13 3948 :=
  rootFree1_split 4032 (A' := inpA1 3949) (by decide +kernel) n420 n422

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n424 : RF1 68719476735 3951 13 3944 :=
  rootFree1_split 258048 (A' := inpA1 3947) (by decide +kernel) n419 n423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n425 : RF1 68719476735 3951 13 3936 :=
  rootFree1_split 16515072 (A' := inpA1 3943) (by decide +kernel) n418 n424

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n426 : RF1 68719476735 3955 13 3952 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n427 : RF1 68719476735 3957 13 3956 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n428 : RF1 68719476735 3958 13 3958 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n429 : RF1 68719476735 3959 13 3958 :=
  rootFree1_split 63 (A' := inpA1 3958) (by decide +kernel) n428 top3959

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n430 : RF1 68719476735 3959 13 3956 :=
  rootFree1_split 4032 (A' := inpA1 3957) (by decide +kernel) n427 n429

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n431 : RF1 68719476735 3959 13 3952 :=
  rootFree1_split 258048 (A' := inpA1 3955) (by decide +kernel) n426 n430

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n432 : RF1 68719476735 3961 13 3960 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n433 : RF1 68719476735 3962 13 3962 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n434 : RF1 68719476735 3963 13 3962 :=
  rootFree1_split 63 (A' := inpA1 3962) (by decide +kernel) n433 top3963

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n435 : RF1 68719476735 3963 13 3960 :=
  rootFree1_split 4032 (A' := inpA1 3961) (by decide +kernel) n432 n434

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n436 : RF1 68719476735 3964 13 3964 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n437 : RF1 68719476735 3965 13 3964 :=
  rootFree1_split 63 (A' := inpA1 3964) (by decide +kernel) n436 top3965

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n438 : RF1 68719476735 3967 13 3966 :=
  rootFree1_split 63 (A' := inpA1 3966) (by decide +kernel) top3966 top3967

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n439 : RF1 68719476735 3967 13 3964 :=
  rootFree1_split 4032 (A' := inpA1 3965) (by decide +kernel) n437 n438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n440 : RF1 68719476735 3967 13 3960 :=
  rootFree1_split 258048 (A' := inpA1 3963) (by decide +kernel) n435 n439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n441 : RF1 68719476735 3967 13 3952 :=
  rootFree1_split 16515072 (A' := inpA1 3959) (by decide +kernel) n431 n440

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n442 : RF1 68719476735 3967 13 3936 :=
  rootFree1_split 1056964608 (A' := inpA1 3951) (by decide +kernel) n425 n441

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n443 : RF1 68719476735 3967 13 3904 :=
  rootFree1_split 67645734912 (A' := inpA1 3935) (by decide +kernel) n417 n442

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n444 : RF1 68719476735 3967 13 3840 :=
  rootFree1_split 1090785345 (A' := inpA1 3903) (by decide +kernel) n407 n443

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n445 : RF1 68719476735 3983 13 3968 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n446 : RF1 68719476735 3991 13 3984 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n447 : RF1 68719476735 3995 13 3992 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n448 : RF1 68719476735 3997 13 3996 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n449 : RF1 68719476735 3998 13 3998 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n450 : RF1 68719476735 3999 13 3998 :=
  rootFree1_split 63 (A' := inpA1 3998) (by decide +kernel) n449 top3999

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n451 : RF1 68719476735 3999 13 3996 :=
  rootFree1_split 4032 (A' := inpA1 3997) (by decide +kernel) n448 n450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n452 : RF1 68719476735 3999 13 3992 :=
  rootFree1_split 258048 (A' := inpA1 3995) (by decide +kernel) n447 n451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n453 : RF1 68719476735 3999 13 3984 :=
  rootFree1_split 16515072 (A' := inpA1 3991) (by decide +kernel) n446 n452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n454 : RF1 68719476735 3999 13 3968 :=
  rootFree1_split 1056964608 (A' := inpA1 3983) (by decide +kernel) n445 n453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n455 : RF1 68719476735 4007 13 4000 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n456 : RF1 68719476735 4011 13 4008 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n457 : RF1 68719476735 4013 13 4012 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n458 : RF1 68719476735 4014 13 4014 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n459 : RF1 68719476735 4015 13 4014 :=
  rootFree1_split 63 (A' := inpA1 4014) (by decide +kernel) n458 top4015

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n460 : RF1 68719476735 4015 13 4012 :=
  rootFree1_split 4032 (A' := inpA1 4013) (by decide +kernel) n457 n459

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n461 : RF1 68719476735 4015 13 4008 :=
  rootFree1_split 258048 (A' := inpA1 4011) (by decide +kernel) n456 n460

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n462 : RF1 68719476735 4015 13 4000 :=
  rootFree1_split 16515072 (A' := inpA1 4007) (by decide +kernel) n455 n461

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n463 : RF1 68719476735 4019 13 4016 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n464 : RF1 68719476735 4021 13 4020 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n465 : RF1 68719476735 4022 13 4022 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n466 : RF1 68719476735 4023 13 4022 :=
  rootFree1_split 63 (A' := inpA1 4022) (by decide +kernel) n465 top4023

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n467 : RF1 68719476735 4023 13 4020 :=
  rootFree1_split 4032 (A' := inpA1 4021) (by decide +kernel) n464 n466

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n468 : RF1 68719476735 4023 13 4016 :=
  rootFree1_split 258048 (A' := inpA1 4019) (by decide +kernel) n463 n467

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n469 : RF1 68719476735 4025 13 4024 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n470 : RF1 68719476735 4026 13 4026 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n471 : RF1 68719476735 4027 13 4026 :=
  rootFree1_split 63 (A' := inpA1 4026) (by decide +kernel) n470 top4027

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n472 : RF1 68719476735 4027 13 4024 :=
  rootFree1_split 4032 (A' := inpA1 4025) (by decide +kernel) n469 n471

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n473 : RF1 68719476735 4028 13 4028 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n474 : RF1 68719476735 4029 13 4028 :=
  rootFree1_split 63 (A' := inpA1 4028) (by decide +kernel) n473 top4029

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n475 : RF1 68719476735 4031 13 4030 :=
  rootFree1_split 63 (A' := inpA1 4030) (by decide +kernel) top4030 top4031

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n476 : RF1 68719476735 4031 13 4028 :=
  rootFree1_split 4032 (A' := inpA1 4029) (by decide +kernel) n474 n475

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n477 : RF1 68719476735 4031 13 4024 :=
  rootFree1_split 258048 (A' := inpA1 4027) (by decide +kernel) n472 n476

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n478 : RF1 68719476735 4031 13 4016 :=
  rootFree1_split 16515072 (A' := inpA1 4023) (by decide +kernel) n468 n477

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n479 : RF1 68719476735 4031 13 4000 :=
  rootFree1_split 1056964608 (A' := inpA1 4015) (by decide +kernel) n462 n478

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n480 : RF1 68719476735 4031 13 3968 :=
  rootFree1_split 67645734912 (A' := inpA1 3999) (by decide +kernel) n454 n479

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n481 : RF1 68719476735 4047 13 4032 :=
  unavailable1 (i:=30) (j:=24) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n482 : RF1 68719476735 4055 13 4048 :=
  unavailable1 (i:=30) (j:=18) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n483 : RF1 68719476735 4059 13 4056 :=
  unavailable1 (i:=32) (j:=14) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n484 : RF1 68719476735 4061 13 4060 :=
  unavailable1 (i:=30) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n485 : RF1 68719476735 4062 13 4062 :=
  unavailable1 (i:=33) (j:=3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n486 : RF1 68719476735 4063 13 4062 :=
  rootFree1_split 63 (A' := inpA1 4062) (by decide +kernel) n485 top4063

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n487 : RF1 68719476735 4063 13 4060 :=
  rootFree1_split 4032 (A' := inpA1 4061) (by decide +kernel) n484 n486

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n488 : RF1 68719476735 4063 13 4056 :=
  rootFree1_split 258048 (A' := inpA1 4059) (by decide +kernel) n483 n487

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n489 : RF1 68719476735 4063 13 4048 :=
  rootFree1_split 16515072 (A' := inpA1 4055) (by decide +kernel) n482 n488

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n490 : RF1 68719476735 4063 13 4032 :=
  rootFree1_split 1056964608 (A' := inpA1 4047) (by decide +kernel) n481 n489

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n491 : RF1 68719476735 4071 13 4064 :=
  unavailable1 (i:=28) (j:=22) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n492 : RF1 68719476735 4075 13 4072 :=
  unavailable1 (i:=24) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n493 : RF1 68719476735 4077 13 4076 :=
  unavailable1 (i:=26) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n494 : RF1 68719476735 4078 13 4078 :=
  unavailable1 (i:=24) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n495 : RF1 68719476735 4079 13 4078 :=
  rootFree1_split 63 (A' := inpA1 4078) (by decide +kernel) n494 top4079

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n496 : RF1 68719476735 4079 13 4076 :=
  rootFree1_split 4032 (A' := inpA1 4077) (by decide +kernel) n493 n495

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n497 : RF1 68719476735 4079 13 4072 :=
  rootFree1_split 258048 (A' := inpA1 4075) (by decide +kernel) n492 n496

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n498 : RF1 68719476735 4079 13 4064 :=
  rootFree1_split 16515072 (A' := inpA1 4071) (by decide +kernel) n491 n497

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n499 : RF1 68719476735 4083 13 4080 :=
  unavailable1 (i:=18) (j:=12) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n500 : RF1 68719476735 4085 13 4084 :=
  unavailable1 (i:=20) (j:=8) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n501 : RF1 68719476735 4086 13 4086 :=
  unavailable1 (i:=18) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n502 : RF1 68719476735 4087 13 4086 :=
  rootFree1_split 63 (A' := inpA1 4086) (by decide +kernel) n501 top4087

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n503 : RF1 68719476735 4087 13 4084 :=
  rootFree1_split 4032 (A' := inpA1 4085) (by decide +kernel) n500 n502

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n504 : RF1 68719476735 4087 13 4080 :=
  rootFree1_split 258048 (A' := inpA1 4083) (by decide +kernel) n499 n503

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n505 : RF1 68719476735 4089 13 4088 :=
  unavailable1 (i:=12) (j:=6) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n506 : RF1 68719476735 4090 13 4090 :=
  unavailable1 (i:=14) (j:=2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n507 : RF1 68719476735 4091 13 4090 :=
  rootFree1_split 63 (A' := inpA1 4090) (by decide +kernel) n506 top4091

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n508 : RF1 68719476735 4091 13 4088 :=
  rootFree1_split 4032 (A' := inpA1 4089) (by decide +kernel) n505 n507

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n509 : RF1 68719476735 4092 13 4092 :=
  unavailable1 (i:=6) (j:=0) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n510 : RF1 68719476735 4093 13 4092 :=
  rootFree1_split 63 (A' := inpA1 4092) (by decide +kernel) n509 top4093

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n511 : RF1 68719476735 4095 13 4094 :=
  rootFree1_split 63 (A' := inpA1 4094) (by decide +kernel) top4094 top4095

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n512 : RF1 68719476735 4095 13 4092 :=
  rootFree1_split 4032 (A' := inpA1 4093) (by decide +kernel) n510 n511

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n513 : RF1 68719476735 4095 13 4088 :=
  rootFree1_split 258048 (A' := inpA1 4091) (by decide +kernel) n508 n512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n514 : RF1 68719476735 4095 13 4080 :=
  rootFree1_split 16515072 (A' := inpA1 4087) (by decide +kernel) n504 n513

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n515 : RF1 68719476735 4095 13 4064 :=
  rootFree1_split 1056964608 (A' := inpA1 4079) (by decide +kernel) n498 n514

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n516 : RF1 68719476735 4095 13 4032 :=
  rootFree1_split 67645734912 (A' := inpA1 4063) (by decide +kernel) n490 n515

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n517 : RF1 68719476735 4095 13 3968 :=
  rootFree1_split 1090785345 (A' := inpA1 4031) (by decide +kernel) n480 n516

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n518 : RF1 68719476735 4095 13 3840 :=
  rootFree1_split 2181570690 (A' := inpA1 3967) (by decide +kernel) n444 n517

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n519 : RF1 68719476735 4095 13 3584 :=
  rootFree1_split 4363141380 (A' := inpA1 3839) (by decide +kernel) n406 n518

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n520 : RF1 68719476735 4095 13 3072 :=
  rootFree1_split 8726282760 (A' := inpA1 3583) (by decide +kernel) n366 n519

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n521 : RF1 68719476735 4095 13 2048 :=
  rootFree1_split 17452565520 (A' := inpA1 3071) (by decide +kernel) n324 n520

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem n522 : RF1 68719476735 4095 13 0 :=
  rootFree1_split 34905131040 (A' := inpA1 2047) (by decide +kernel) n280 n521

theorem repairedFull : SubRefute 68719476735 13 1 := subRefute_of_from_all (subRefute1From_of_rootFree1 n522)
end PEqualNP.Outside.V_meta_124955__k14.Search

namespace PEqualNP.Outside.V_meta_124955__k14.Search
section CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (0x448615b29 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact repairedFull hb

end CircP
end PEqualNP.Outside.V_meta_124955__k14.Search

namespace PEqualNP.Outside.V_meta_124955__k14.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.or, [1, 12]⟩,
      ⟨GateOp.or, [13, 5]⟩,
      ⟨GateOp.or, [12, 19]⟩,
      ⟨GateOp.and, [14, 20]⟩,
      ⟨GateOp.or, [17, 21]⟩,
      ⟨GateOp.or, [11, 19]⟩,
      ⟨GateOp.and, [18, 23]⟩,
      ⟨GateOp.or, [22, 24]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124955__k14.Wit

open PEqualNP.Outside.V_meta_124955__k14.Wit PEqualNP.Outside.V_meta_124955__k14.Search in
theorem PEqualNP.Outside.V_meta_124955__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 0x448615b29 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 0x448615b29 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [isNotOp]
  by_contra hlt
  exact refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr
