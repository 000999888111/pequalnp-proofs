import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_124748__k14.PorTransfer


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

def atlas (m : Nat) : Layout := if Nat.beq m 65447120640 then ⟨12,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x81b59140e2c9,0x8e285d71a5d550f288,8⟩ else if Nat.beq m 67628691328 then ⟨16,0xffff,0x800080008000800080008000800080008000,0x100010001000100010001000100010001,0x206d645038b247,0x8e285f75c6995d55133cd288,9⟩ else if Nat.beq m 65447120700 then ⟨12,0xfff,0x800800800800800800800800800800800800,0x1001001001001001001001001001001001,0x81b59140e2c91440c2,0x8e285d71a5d550f288,12⟩ else if Nat.beq m 66537905984 then ⟨14,0x3fff,0x200080020008002000800200080020008002000,0x100040010004001000400100040010004001,0x206d649140e30b246,0x8e285e75c6985d550f288,11⟩ else if Nat.beq m 59993193920 then ⟨15,0x7fff,0x20004000800100020004000800100020004000,0x8001000200040008001000200040008001,0x81649140e30b1c6,0x2389f79d71a6585d44cd288,10⟩ else if Nat.beq m 67628691390 then ⟨16,0xffff,0x80008000800080008000800080008000800080008000800080008000,0x10001000100010001000100010001000100010001000100010001,0x81b59140e2c91c5103081,0x8e285f75c6995d55133cd288,14⟩ else if Nat.beq m 66537906045 then ⟨14,0x3fff,0x80020008002000800200080020008002000800200080020008002000,0x40010004001000400100040010004001000400100040010004001,0x81b59245038c2c9185103080,0x8e285e75c6985d550f288,16⟩ else if Nat.beq m 57996438912 then ⟨9,0x1ff,0x4020100804020100,0x40201008040201,0x2059140e2c7,0x2389f5d44cd288,7⟩ else if Nat.beq m 62174764608 then ⟨11,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1b59245030b246,0x238a179d7185d53ca,9⟩ else if Nat.beq m 31632656192 then ⟨10,0x3ff,0x802008020080200,0x4010040100401,0x81b592246,0x8a179c698554288,6⟩ else if Nat.beq m 67628687360 then ⟨14,0x3fff,0x800200080020008002000,0x400100040010004001,0x81b59140e,0x8e285f75c6995d55133cd,6⟩ else if Nat.beq m 14176801600 then ⟨6,0x3f,0x820820820,0x41041041,0x81b38c246,0x85e6983c8,6⟩ else if Nat.beq m 66588503936 then ⟨12,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x81645038b247,0x8e285f5d55133cd288,8⟩ else if Nat.beq m 57996438966 then ⟨9,0x1ff,0x4020100804020100804020100,0x40201008040201008040201,0x2059140e2c7144081,0x2389f5d44cd288,11⟩ else if Nat.beq m 494262080 then ⟨8,0xff,0x8080808080808080,0x101010101010101,0x6d649038c246,0x71a61550f288,8⟩ else if Nat.beq m 22554170709 then ⟨5,0x1f,0x2108421084210,0x210842108421,0x81649038c184080,0x22794288,10⟩ else if Nat.beq m 971480697 then ⟨7,0x7f,0x40810204081020408102040,0x1020408102040810204081,0x1b59245030b2461440c0,0x1d7185d53ca,13⟩ else if Nat.beq m 65514495869 then ⟨10,0x3ff,0x20080200802008020080200802008020080200,0x100401004010040100401004010040100401,0x2059245038c2c9185103080,0x8e285e5d550f288,15⟩ else if Nat.beq m 31632656221 then ⟨10,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x81b592246103080,0x8a179c698554288,10⟩ else if Nat.beq m 66588503998 then ⟨12,0xfff,0x800800800800800800800800800800800800800,0x1001001001001001001001001001001001001,0x2059140e2c91c5103081,0x8e285f5d55133cd288,13⟩ else if Nat.beq m 392000960 then ⟨9,0x1ff,0x4020100804020100,0x40201008040201,0x1649038c1c6,0x1c6996144cd288,7⟩ else if Nat.beq m 51266911168 then ⟨15,0x7fff,0x20004000800100020004000800100020004000,0x8001000200040008001000200040008001,0x81b49138c2c91c6,0x2385f79d6996175544cf348,10⟩ else if Nat.beq m 494262109 then ⟨8,0xff,0x808080808080808080808080,0x10101010101010101010101,0x6d649038c246103080,0x71a61550f288,12⟩ else if Nat.beq m 528349151 then ⟨11,0x7ff,0x200400801002004008010020040080100200400,0x801002004008010020040080100200400801,0x6d649038c2471840c2040,0x1c6996155133cd288,14⟩ else ⟨0,0,0,0,0,0,0⟩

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



def validateCross (m t : Nat) (ws : List W) (p1 n1 p2 n2 : Nat) : Bool :=
  m.testBit p1 && m.testBit n1 && m.testBit p2 && m.testBit n2 &&
  t.testBit p1 && !t.testBit n1 && t.testBit p2 && !t.testBit n2 &&
  ws.all fun w =>
    !(w.tt.testBit p1 && !w.tt.testBit n1) &&
    !(w.tt.testBit p2 && !w.tt.testBit n2) &&
    !(!w.tt.testBit p1 && w.tt.testBit n2)

def negCuts (ws : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (Nat.land w.hi w.s1) ih) ws

def crossHint (m m60 : Nat) (ws : List W) : Option (Nat × Nat × Nat × Nat) :=
  let c := atlas m
  if c.width == 0 then none else
  stT (ncuts false ws) fun posCov =>
  if Nat.beq posCov m60 then none else
  stT (Nat.xor m60 posCov) fun u =>
  stT (negCuts ws) fun negCov =>
  let low := c.high - c.col
  stT (Nat.land c.high (Nat.lor u (Nat.add (Nat.land u low) low))) fun rows =>
  stT (Nat.sub (rows <<< 1) (rows >>> (c.width - 1))) fun rowSpan =>
  stT (rowCol c u) fun cols =>
  stT (Nat.mul c.col cols) fun colSpan =>
  stT (Nat.land (Nat.land rowSpan colSpan) (Nat.xor m60 negCov)) fun bad =>
  if bad == 0 then none else
  stT bad.log2 fun pos =>
  stT (pos / c.width) fun i1 =>
  stT (pos % c.width) fun j2 =>
  stT (((u >>> (i1 * c.width)) &&& c.low).log2) fun j1 =>
  stT ((u &&& (c.col <<< j2)).log2 / c.width) fun i2 =>
  some (cellAt c.rowLut i1, cellAt c.colLut j1, cellAt c.rowLut i2, cellAt c.colLut j2)

def crossBlock (m t m60 nu : Nat) (ws : List W) : Bool :=
  Nat.beq nu 1 &&
    match crossHint m m60 ws with
    | none => false
    | some (p1, n1, p2, n2) => validateCross m t ws p1 n1 p2 n2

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
              if ReadOnce605.block cell target (k2 + 3) ws || ReadOnce605.crossBlock cell target m60 nu ws then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if ReadOnce605.block cell target (k + 3) ws || ReadOnce605.crossBlock cell target m60 nu ws then false else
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
  by_cases hcut : (ReadOnce605.block cell target (k + 3) s.ws || ReadOnce605.crossBlock cell target m60 nu s.ws) = true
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


theorem mono_and_bit {a b c d : Bool} (hp : (a && b) = true) (hn : (c && d) = false) :
    (a = true ∧ c = false) ∨ (b = true ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem mono_or_bit {a b c d : Bool} (hp : (a || b) = true) (hn : (c || d) = false) :
    (a = true ∧ c = false) ∨ (b = true ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem mono_trace {M t : Nat} {zs : List Nat} {s : Finset Nat} {p n : Nat}
    (h : liveTrace (bopM M) (uopM M) t 0 zs s)
    (hp : t.testBit p = true) (hn : t.testBit n = false) :
    ∃ w ∈ s, w.testBit p = true ∧ w.testBit n = false := by
  induction zs generalizing s with
  | nil =>
    change s = {t} at h; subst h; exact ⟨t, by simp, hp, hn⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, _, hs, rfl⟩, tail⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, op⟩
      obtain ⟨w, hw, hwp, hwn⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hwr
      · have hop := (Finset.mem_filter.mp op).1
        rcases Finset.mem_insert.mp hop with rfl | h2
        · rw [Nat.testBit_and] at hwp hwn
          rcases mono_and_bit hwp hwn with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨a, by rw [hs]; simp, h1, h2⟩
          · exact ⟨b, by rw [hs]; simp, h1, h2⟩
        · have heq := Finset.mem_singleton.mp h2; subst heq
          rw [Nat.testBit_or] at hwp hwn
          rcases mono_or_bit hwp hwn with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨a, by rw [hs]; simp, h1, h2⟩
          · exact ⟨b, by rw [hs]; simp, h1, h2⟩
      · exact ⟨w, by rw [hs]; exact Finset.mem_union_right _ hwr, hwp, hwn⟩
    · rcases tail with ⟨h0, _, _⟩; omega

theorem mono_step_bit {a b c d : Bool}
    (ha : ¬(a = true ∧ c = false)) (hb : ¬(b = true ∧ d = false)) :
    ¬((a && b) = true ∧ (c && d) = false) ∧ ¬((a || b) = true ∧ (c || d) = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem cross_trace {M t nu : Nat} {zs : List Nat} {s : Finset Nat} {p1 n1 p2 n2 : Nat}
    (h : liveTrace (bopM M) (uopM M) t nu zs s) (hnu : nu ≤ 1)
    (hm1 : M.testBit p1 = true) (hmn2 : M.testBit n2 = true)
    (hp1 : t.testBit p1 = true) (hn1 : t.testBit n1 = false)
    (hp2 : t.testBit p2 = true) (hn2 : t.testBit n2 = false)
    (h1 : ∀ w ∈ s, ¬(w.testBit p1 = true ∧ w.testBit n1 = false))
    (h2 : ∀ w ∈ s, ¬(w.testBit p2 = true ∧ w.testBit n2 = false))
    (h3 : ∀ w ∈ s, ¬(w.testBit n2 = true ∧ w.testBit p1 = false)) : False := by
  induction zs generalizing nu s with
  | nil =>
    change s = {t} at h; subst h; exact h1 t (by simp) ⟨hp1, hn1⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, _, hs, rfl⟩, tail⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, op⟩
      have ha : a ∈ s := by rw [hs]; simp
      have hb : b ∈ s := by rw [hs]; simp
      have hsub : ∀ w ∈ rest, w ∈ s := fun w hw => by rw [hs]; exact Finset.mem_union_right _ hw
      have hpres : ∀ (q1 q2 : Nat),
          (∀ w ∈ s, ¬(w.testBit q1 = true ∧ w.testBit q2 = false)) →
          ∀ w ∈ insert z rest, ¬(w.testBit q1 = true ∧ w.testBit q2 = false) := by
        intro q1 q2 hq w hw
        rcases Finset.mem_insert.mp hw with rfl | hwr
        · have hop := (Finset.mem_filter.mp op).1
          have hstep := mono_step_bit (hq a ha) (hq b hb)
          rcases Finset.mem_insert.mp hop with rfl | h2'
          · simpa only [Nat.testBit_and] using hstep.1
          · have heq := Finset.mem_singleton.mp h2'; subst heq
            simpa only [Nat.testBit_or] using hstep.2
        · exact hq w (hsub w hwr)
      exact ih tail hnu (hpres p1 n1 h1) (hpres p2 n2 h2) (hpres n2 p1 h3)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, op⟩
      have ha : a ∈ s := by rw [hs]; simp
      have hsub : ∀ w ∈ rest, w ∈ s := fun w hw => by rw [hs]; exact Finset.mem_union_right _ hw
      have hz_eq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp op).1
      rcases tail with ⟨nu', hnu_eq, tail'⟩
      have hnu0 : nu' = 0 := by omega
      subst hnu0
      obtain ⟨w1, hw1, hw1p, hw1n⟩ := mono_trace tail' hp1 hn1
      have hw1z : w1 = z := (Finset.mem_insert.mp hw1).resolve_right (fun hr => h1 w1 (hsub w1 hr) ⟨hw1p, hw1n⟩)
      obtain ⟨w2, hw2, hw2p, hw2n⟩ := mono_trace tail' hp2 hn2
      have hw2z : w2 = z := (Finset.mem_insert.mp hw2).resolve_right (fun hr => h2 w2 (hsub w2 hr) ⟨hw2p, hw2n⟩)
      rw [hw1z, hz_eq, Nat.testBit_xor, hm1] at hw1p
      rw [hw2z, hz_eq, Nat.testBit_xor, hmn2] at hw2n
      exact h3 a ha ⟨by cases a.testBit n2 <;> simp_all, by cases a.testBit p1 <;> simp_all⟩

theorem validateCross_sound {M t nu : Nat} {ws : List W} {zs : List Nat} {p1 n1 p2 n2 : Nat}
    (hnu : nu ≤ 1) (tr : liveTrace (bopM M) (uopM M) t nu zs (ws.map W.tt).toFinset)
    (hv : validateCross M t ws p1 n1 p2 n2 = true) : False := by
  simp only [validateCross, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm1, _⟩, _⟩, hmn2⟩, hp1⟩, hn1⟩, hp2⟩, hn2⟩, hall⟩ := hv
  have memW : ∀ w ∈ (ws.map W.tt).toFinset, ∃ x ∈ ws, x.tt = w := fun w hw =>
    List.mem_map.mp (List.mem_toFinset.mp hw)
  refine cross_trace tr hnu hm1 hmn2 hp1 hn1 hp2 hn2 ?_ ?_ ?_
  · intro w hw ⟨a, b⟩; obtain ⟨x, hx, rfl⟩ := memW w hw; have hx' := hall x hx; simp_all
  · intro w hw ⟨a, b⟩; obtain ⟨x, hx, rfl⟩ := memW w hw; have hx' := hall x hx; simp_all
  · intro w hw ⟨a, b⟩; obtain ⟨x, hx, rfl⟩ := memW w hw; have hx' := hall x hx; simp_all

theorem crossBlock_sound {M t m60 nu ls : Nat} {ws : List W} {zs : List Nat}
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ crossBlock M t m60 nu ws = true := by
  intro h
  simp only [crossBlock, Bool.and_eq_true] at h
  have hnu : nu ≤ 1 := by have := Nat.beq_eq.mp h.1; omega
  cases e : crossHint M m60 ws with
  | none => simp [e] at h
  | some v => exact validateCross_sound hnu (livePor_to_trace tr) (by simpa [e] using h.2)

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
        have hnb : (ReadOnce605.block M target (k + 3) ws || ReadOnce605.crossBlock M target (2 ^ pairs.length - 1) nu ws) = false := by
          have h1 := ReadOnce605.block_sound hnd hle hpor
          have h2 := ReadOnce605.crossBlock_sound (m60 := 2 ^ pairs.length - 1) hpor
          cases hb1 : ReadOnce605.block M target (k + 3) ws <;> cases hb2 : ReadOnce605.crossBlock M target (2 ^ pairs.length - 1) nu ws <;> simp_all
        rw [quad_step, hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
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
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 4433861375

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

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

end CircP
end PEqualNP.Outside.V_meta_124748__k14.PorTransfer
namespace PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Grid605

set_option maxRecDepth 100000 in
structure Job where
  cell : Nat
  target : Nat
  neg : Nat
  pairs : Nat
  guard : Nat
  init : Nat
  budget : Nat
  lanes : List (Nat × Nat)

set_option maxRecDepth 100000 in
def Job.inputs (p : Job) := mkInpw p.cell p.target p.lanes
set_option maxRecDepth 100000 in
def Job.roots (p : Job) : List St :=
  (p.inputs.sublists.filter (okRoot p.pairs p.guard p.init p.budget)).map
    (fun l => ⟨0,p.init - sumC l,l⟩)
set_option maxRecDepth 100000 in
def Job.valid (p : Job) := checkNode p.cell p.target p.neg p.pairs p.guard p.init p.budget p.lanes p.inputs
set_option maxRecDepth 100000 in
def Job.reject (p : Job) (s : St) := !noptF p.cell p.target p.neg p.pairs p.guard p.budget 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def Job.clear (p : Job) := p.roots.all p.reject

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Job.cert (p : Job) (hv : p.valid = true)
    (sub : ∀ a ∈ p.lanes, SubRefute a.1 (a.2 - 1) 1)
    (hr : p.clear = true) : SubRefute p.cell p.budget 1 :=
  prove_submat hv sub hr

end PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Sym605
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
end PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Sym605
namespace PEqualNP.Outside.V_meta_124748__k14.PorTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

set_option maxRecDepth 100000 in
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

set_option maxRecDepth 100000 in
def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

set_option maxRecDepth 100000 in
def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX_len : X_FULL.length = NM := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (allCells.map (fun p => (4433861375 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (main_refute : SubRefute CELL_FULL 13 1) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4433861375 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  exact main_refute hb

set_option maxRecDepth 100000 in
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.and, [13, 18]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.not, [19]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [22, 23]⟩,
    ⟨.or, [21, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperNot : PEqualNP.NotBracket.notCount upperCircuit ≤ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperSize : upperCircuit.size ≤ 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish_from_certificate (hfull : SubRefute CELL_FULL 13 1) : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : PEqualNP.Outside.V_meta_124748__k14.PorTransfer.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_124748__k14.PorTransfer.uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [PEqualNP.Outside.V_meta_124748__k14.PorTransfer.isNotOp]
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124748__k14.PorTransfer.refute_core hfull C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr

end PEqualNP.Outside.V_meta_124748__k14.PorTransfer
namespace PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Grid605
private theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := ball_cons ha hl
def j0 : Job := ⟨0x34d00d340,4429206080,9747595520,0xfffffffff,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0 : SubRefute 0x34d00d340 7 1 := j0.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g1 : SubRefute 47983020800 7 1 := Sym605.transfer [(6,11),(7,11),(10,11),(12,17),(13,17),(16,17),(24,29),(25,29),(28,29),(30,35),(31,35),(34,35)] (B := 14176801600) (by decide +kernel) (by decide +kernel) (by decide +kernel) g0
set_option maxRecDepth 100000 in
theorem g2 : SubRefute 954437120 7 1 := Sym605.transfer [(6,11),(7,11),(8,10),(10,11),(12,17),(13,17),(14,16),(16,17),(21,24),(22,25),(23,26),(24,29),(25,30),(26,28),(28,31),(29,32),(30,31),(31,33),(32,33)] (B := 14176801600) (by decide +kernel) (by decide +kernel) (by decide +kernel) g0
namespace N0
def job : Job := ⟨0xd80db6d80,4299376768,0xc80982500,0x7fffffffffffffff,0,0,8,[]⟩
def w0 : W := ⟨3456,262143,0xc06030180c0603,260604,0xc06030180ff9fc,0,0,0⟩
def w1 : W := ⟨221184,0x1ffffffc0000,0x100804020100804,0x1fbfdfec0000,0x1009fbfdfec0804,0,0,0⟩
def w2 : W := ⟨0xd80000,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,0,0,0⟩
def w3 : W := ⟨0xd80000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩
def w4 : W := ⟨0x80082080,511,0x130984c26130984c,435,0x130984c2613099b3,0,0,0⟩
def w5 : W := ⟨4296032512,0x7fc0000007fc0000,0x442211088442211,0x7b80000007b80000,0x7b8221108fb82211,0,0,0⟩
def w6 : W := ⟨0x400410400,0x3fe00ff8000000,0x2090482412090482,0x2fa00be8000000,0x20afa82bea090482,0,0,0⟩
def w7 : W := ⟨0x800820800,0x1ff00003fe00,0x4824120904824120,0xdf00001be00,0x48240df90481bf20,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6]⟩
def s1 : St := ⟨0,0,[w0,w1,w3,w4,w5,w6]⟩
def s2 : St := ⟨0,0,[w0,w2,w3,w4,w5,w6]⟩
def s3 : St := ⟨0,0,[w1,w2,w3,w4,w5,w6]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
def s5 : St := ⟨0,0,[w0,w1,w2,w4,w5,w7]⟩
def s6 : St := ⟨0,0,[w0,w1,w3,w4,w5,w7]⟩
def s7 : St := ⟨0,0,[w0,w2,w3,w4,w5,w7]⟩
def s8 : St := ⟨0,0,[w1,w2,w3,w4,w5,w7]⟩
def s9 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w7]⟩
def s10 : St := ⟨0,0,[w0,w1,w2,w4,w6,w7]⟩
def s11 : St := ⟨0,0,[w0,w1,w3,w4,w6,w7]⟩
def s12 : St := ⟨0,0,[w0,w2,w3,w4,w6,w7]⟩
def s13 : St := ⟨0,0,[w1,w2,w3,w4,w6,w7]⟩
def s14 : St := ⟨0,0,[w0,w1,w2,w3,w4,w6,w7]⟩
def s15 : St := ⟨0,0,[w0,w1,w2,w5,w6,w7]⟩
def s16 : St := ⟨0,0,[w0,w1,w3,w5,w6,w7]⟩
def s17 : St := ⟨0,0,[w0,w2,w3,w5,w6,w7]⟩
def s18 : St := ⟨0,0,[w1,w2,w3,w5,w6,w7]⟩
def s19 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6,w7]⟩
def s20 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6,w7]⟩
def s21 : St := ⟨0,0,[w0,w1,w3,w4,w5,w6,w7]⟩
def s22 : St := ⟨0,0,[w0,w2,w3,w4,w5,w6,w7]⟩
def s23 : St := ⟨0,0,[w1,w2,w3,w4,w5,w6,w7]⟩
def s24 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : job.reject s6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : job.reject s7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : job.reject s8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : job.reject s9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : job.reject s10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : job.reject s11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : job.reject s12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : job.reject s13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : job.reject s14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : job.reject s15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : job.reject s16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : job.reject s17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : job.reject s18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : job.reject s19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : job.reject s20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : job.reject s21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : job.reject s22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : job.reject s23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : job.reject s24 = true := by decide +kernel
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 rfl)))))))))))))))))))))))))
end N0
theorem g3 : SubRefute 57996438912 8 1 := N0.job.cert N0.valid ball_nil N0.result
set_option maxRecDepth 100000 in
theorem g4 : SubRefute 64440487680 8 1 := Sym605.transfer [(7,9),(13,15),(19,21),(31,33)] (B := 57996438912) (by decide +kernel) (by decide +kernel) (by decide +kernel) g3
def j1 : Job := ⟨0x71c71c000,4433461248,0x614308000,0x7ffffffff,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g5 : SubRefute 0x71c71c000 6 1 := j1.cert (by decide +kernel) ball_nil (by decide +kernel)
def j2 : Job := ⟨0xb2c000b00,4429187584,0xa24000100,0xfffff,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g6 : SubRefute 0xb2c000b00 5 1 := j2.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g7 : SubRefute 443025024 5 1 := Sym605.transfer [(7,8),(8,10),(10,11),(19,20),(20,23),(21,24),(22,26),(23,29),(24,30),(25,31),(26,28),(28,32),(29,31),(30,33),(31,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
def j3 : Job := ⟨0x79e780780,4433379968,0x696380500,0x7fffffffffffff,32,33,7,[(443025024,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g8 : SubRefute 0x79e780780 7 1 := j3.cert (by decide +kernel) (bc g7 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g9 : SubRefute 65446874880 7 1 := Sym605.transfer [(7,11),(19,23),(25,29),(31,35)] (B := 32723437440) (by decide +kernel) (by decide +kernel) (by decide +kernel) g8
set_option maxRecDepth 100000 in
theorem g10 : SubRefute 15267267456 5 1 := Sym605.transfer [(7,10),(10,11),(25,28),(28,29),(31,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
set_option maxRecDepth 100000 in
theorem g11 : SubRefute 234939264 5 1 := Sym605.transfer [(7,10),(10,11),(13,16),(14,17),(15,18),(16,19),(17,20),(18,21),(19,22),(20,23),(21,24),(22,28),(23,29),(24,30),(25,31),(28,32),(29,31),(30,33),(31,34),(32,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
def j4 : Job := ⟨0x38e00e380,4429202048,0x28600a100,0x7ffffffff,2080,2080,6,[(0x38e000380,6),(0xe00e380,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g12 : SubRefute 0x38e00e380 6 1 := j4.cert (by decide +kernel) (bc g10 (bc g11 ball_nil)) (by decide +kernel)
def j5 : Job := ⟨0x980026980,4295116928,0x880002100,0xfffff,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g13 : SubRefute 0x980026980 5 1 := j5.cert (by decide +kernel) ball_nil (by decide +kernel)
def j6 : Job := ⟨0xbae02eb80,4429335168,0xaa600a100,0x7fffffffffffffff,133152,141408,8,[(0xb2c02cb00,8),(0x38e00e380,7),(0x980026980,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g14 : SubRefute 0xbae02eb80 8 1 := j6.cert (by decide +kernel) (bc g1 (bc g12 (bc g13 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g15 : SubRefute 65431392000 8 1 := Sym605.transfer [(7,16),(8,15),(9,14),(10,16),(11,17),(13,16),(25,34),(26,33),(27,32),(28,34),(29,35),(31,34)] (B := 50164067200) (by decide +kernel) (by decide +kernel) (by decide +kernel) g14
set_option maxRecDepth 100000 in
theorem g16 : SubRefute 1022611200 8 1 := Sym605.transfer [(7,14),(8,15),(9,16),(10,14),(11,17),(13,15),(14,16),(15,16),(20,24),(21,25),(22,30),(23,31),(24,32),(25,32),(26,32),(27,30),(28,33),(29,31),(30,34),(31,32),(32,34),(34,35)] (B := 50164067200) (by decide +kernel) (by decide +kernel) (by decide +kernel) g14
def j7 : Job := ⟨0xf3cf3c000,4433592320,0xe34b08000,0xfffffffffffffff,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g17 : SubRefute 0xf3cf3c000 7 1 := j7.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g18 : SubRefute 477218560 6 1 := Sym605.transfer [(7,14),(8,15),(9,16),(10,14),(13,15),(14,16),(15,16),(20,23),(21,24),(22,25),(23,29),(24,30),(25,29),(26,30),(27,29),(28,31),(29,32),(30,33),(31,33)] (B := 15267324800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g12
set_option maxRecDepth 100000 in
theorem g19 : SubRefute 954207744 5 1 := Sym605.transfer [(8,10),(21,24),(22,25),(23,26),(24,30),(25,31),(26,28),(28,32),(30,33),(31,34),(32,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
set_option maxRecDepth 100000 in
theorem g20 : SubRefute 30534647808 5 1 := Sym605.transfer [(8,15),(9,14),(10,15),(11,16),(12,14),(13,15),(14,16),(15,16),(26,33),(27,32),(28,29),(29,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
set_option maxRecDepth 100000 in
theorem g21 : SubRefute 477216768 5 1 := Sym605.transfer [(8,15),(9,16),(10,15),(11,14),(12,16),(13,15),(15,16),(20,23),(21,24),(22,25),(23,29),(24,30),(25,31),(26,30),(27,31),(28,32),(30,33),(31,34),(32,34),(33,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
set_option maxRecDepth 100000 in
theorem g22 : SubRefute 47983017984 5 1 := Sym605.transfer [(8,15),(9,14),(10,15),(11,17),(12,14),(13,15),(14,17),(15,17),(16,17),(26,33),(27,32),(29,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
set_option maxRecDepth 100000 in
theorem g23 : SubRefute 954433536 5 1 := Sym605.transfer [(8,15),(9,16),(10,15),(11,17),(12,16),(13,15),(14,17),(15,16),(21,24),(22,25),(23,26),(24,30),(25,31),(26,30),(27,31),(28,32),(29,30),(30,33),(31,34),(32,34),(33,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
namespace N1
def job : Job := ⟨0xf3cf3cf00,4433594880,0xe34b08500,0xffffffffffffffffffffffff,0x20820820820820820820820,0x249249249238a18628e18a2,10,[(0xb2c02cb00,8),(954437120,8),(0xf00f3cf00,9),(0x71c71c000,7),(0xf3cf00f00,8),(0xf3c03cf00,9),(0x3cf3cf00,9),(0xf3cf3c000,8),(477218560,7),(0xb2c000b00,6),(954207744,6),(0x71c01c000,6),(477216768,6),(0xb2c02c000,6),(954433536,6)]⟩
def w0 : W := ⟨3840,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,0x1041040000040000040000,0,0x1041040000040000040000⟩
def w1 : W := ⟨245760,0xfffffffff000000,0x4004004004004004004004,0xffbffbffb000000,0x4004004ffbffbffb004004,0x1040000001000000,0,0x1040000001000000⟩
def w2 : W := ⟨0xf00000,0xfff000000000000000,0x38038038038038038038038,0xfc7000000000000000,0x38038fc7038038038038038,0x40040040000040000001,0,0x40040040000040000001⟩
def w3 : W := ⟨0x3c000000,0xfff000000000000000000,0x1c01c01c01c01c01c01c01c0,0xe3f000000000000000000,0x1c0e3f1c01c01c01c01c01c0,4096,0,4096⟩
def w4 : W := ⟨0xf00000000,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0x1001001001001000000040,0,0x1001001001001000000040⟩
def w5 : W := ⟨4363141376,0xfff000000000000fff000000,0x49049049049049049049049,0xfb6000000000000fb6000000,0xfb6049049049049fb6049049,0x1000001000000000000040,0,0x1000001000000000000040⟩
def w6 : W := ⟨8726282752,0xfff000000000000000fff,0x214214214214214214214214,0xdeb000000000000000deb,0x214deb214214214214214deb,0,0,0⟩
def w7 : W := ⟨0x410410400,0xfff000fff000000000,0x482482482482482482482482,0xb7d000b7d000000000,0x482482b7d482b7d482482482,0x40000040000000000001,0,0x40000040000000000001⟩
def w8 : W := ⟨0x820820800,0xfff000000fff000,0x920920920920920920920920,0x6df0000006df000,0x9209209206df9209206df920,0x1040001000000040000,0,0x1040001000000040000⟩
def s0 : St := ⟨0,0x228638a28638618218a0860,[w0,w1,w2,w3,w5,w6,w7]⟩
def s1 : St := ⟨0,0x218628a18628608218a1820,[w0,w1,w2,w4,w5,w6,w7]⟩
def s2 : St := ⟨0,0x218a28e18a28608618a0821,[w0,w1,w3,w4,w5,w6,w7]⟩
def s3 : St := ⟨0,0x218628a28a28608228a0820,[w0,w2,w3,w4,w5,w6,w7]⟩
def s4 : St := ⟨0,0x228a38e18628a08218e0820,[w1,w2,w3,w4,w5,w6,w7]⟩
def s5 : St := ⟨0,0x218628a18628608218a0820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
def s6 : St := ⟨0,0x228a28628a2861821860861,[w0,w1,w2,w3,w5,w6,w8]⟩
def s7 : St := ⟨0,0x218a18618a1860821861821,[w0,w1,w2,w4,w5,w6,w8]⟩
def s8 : St := ⟨0,0x218e18a18e1860861860822,[w0,w1,w3,w4,w5,w6,w8]⟩
def s9 : St := ⟨0,0x218a18628e1860822860821,[w0,w2,w3,w4,w5,w6,w8]⟩
def s10 : St := ⟨0,0x228e28a18a18a08218a0821,[w1,w2,w3,w4,w5,w6,w8]⟩
def s11 : St := ⟨0,0x218a18618a1860821860821,[w0,w1,w2,w3,w4,w5,w6,w8]⟩
def s12 : St := ⟨0,0x22862862862861821860860,[w0,w1,w2,w3,w5,w7,w8]⟩
def s13 : St := ⟨0,0x21861861861860821861820,[w0,w1,w2,w4,w5,w7,w8]⟩
def s14 : St := ⟨0,0x218a18a18a1860861860821,[w0,w1,w3,w4,w5,w7,w8]⟩
def s15 : St := ⟨0,0x218618628a1860822860820,[w0,w2,w3,w4,w5,w7,w8]⟩
def s16 : St := ⟨0,0x228a28a18618a08218a0820,[w1,w2,w3,w4,w5,w7,w8]⟩
def s17 : St := ⟨0,0x21861861861860821860820,[w0,w1,w2,w3,w4,w5,w7,w8]⟩
def s18 : St := ⟨0,0x238628638628618218608a0,[w0,w1,w2,w3,w6,w7,w8]⟩
def s19 : St := ⟨0,0x22861862861860821861860,[w0,w1,w2,w4,w6,w7,w8]⟩
def s20 : St := ⟨0,0x228a18a28a1860861860861,[w0,w1,w3,w4,w6,w7,w8]⟩
def s21 : St := ⟨0,0x228618638a1860822860860,[w0,w2,w3,w4,w6,w7,w8]⟩
def s22 : St := ⟨0,0x238a28a28618a08218a0860,[w1,w2,w3,w4,w6,w7,w8]⟩
def s23 : St := ⟨0,0x22861862861860821860860,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
def s24 : St := ⟨0,0x22862862862861821860860,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
def s25 : St := ⟨0,0x21861861861860821861820,[w0,w1,w2,w4,w5,w6,w7,w8]⟩
def s26 : St := ⟨0,0x218a18a18a1860861860821,[w0,w1,w3,w4,w5,w6,w7,w8]⟩
def s27 : St := ⟨0,0x218618628a1860822860820,[w0,w2,w3,w4,w5,w6,w7,w8]⟩
def s28 : St := ⟨0,0x228a28a18618a08218a0820,[w1,w2,w3,w4,w5,w6,w7,w8]⟩
def s29 : St := ⟨0,0x21861861861860821860820,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29] := by rfl
def v0 : W := ⟨249600,0xfffffffffffffff,0x7007007007007007007007,0xff8ff8ff8ff8ff8,0x7007007ff8ff8ff8ff8ff8,0,0,0⟩
def v1 : W := ⟨0xf00f00,0xfff000000000ffffff,0x3b03b03b03b03b03b03b03b,0xfc4000000000fc4fc4,0x3b03bfc403b03b03bfc4fc4,0x40040000000000000000,0,0x40040000000000000000⟩
def v2 : W := ⟨0x3c000f00,0xfff000000000000ffffff,0x1c31c31c31c31c31c31c31c3,0xe3c000000000000e3ce3c,0x1c3e3c1c31c31c31c3e3ce3c,0,0,0⟩
def v3 : W := ⟨4363144960,0xfff000000000000fffffffff,0x4b04b04b04b04b04b04b04b,0xfb4000000000000fb4fb4fb4,0xfb404b04b04b04bfb4fb4fb4,0x1000000000000000000000,0,0x1000000000000000000000⟩
def v4 : W := ⟨8726286080,0xfff000000000000ffffff,0x217217217217217217217217,0xde8000000000000de8de8,0x217de8217217217217de8de8,0,0,0⟩
def v5 : W := ⟨0xf3c000,0xffffffffffff000000,0x3c03c03c03c03c03c03c03c,0xfc3fc3fc3fc3000000,0x3c03cfc3fc3fc3fc303c03c,0x40000000000000,0,0x40000000000000⟩
def v6 : W := ⟨0x3c03c000,0xfff000fffffffff000000,0x1c41c41c41c41c41c41c41c4,0xe3b000e3be3be3b000000,0x1c4e3b1c4e3be3be3b1c41c4,0,0,0⟩
def v7 : W := ⟨4363370752,0xfff000000fffffffff000000,0x4d04d04d04d04d04d04d04d,0xfb2000000fb2fb2fb2000000,0xfb204d04dfb2fb2fb204d04d,0x1000000000000000,0,0x1000000000000000⟩
def v8 : W := ⟨8726495744,0xfff000fffffffff000fff,0x214214214214214214214214,0xdeb000debdebdeb000deb,0x214deb214debdebdeb214deb,0,0,0⟩
def v9 : W := ⟨0x41043c400,0xffffffffffff000000,0x486486486486486486486486,0xb79b79b79b79000000,0x486486b79b79b79b79486486,0x40000000000000,0,0x40000000000000⟩
def v10 : W := ⟨8739914240,0xffffff000000000000fff,0x23c23c23c23c23c23c23c23c,0xdc3dc3000000000000dc3,0x23cdc3dc323c23c23c23cdc3,0,0,0⟩
def v11 : W := ⟨0x43c410400,0xffffff000fff000000000,0x5c25c25c25c25c25c25c25c2,0xa3da3d000a3d000000000,0x5c2a3da3d5c2a3d5c25c25c2,0,0,0⟩
def v12 : W := ⟨0x30c30c300,0xffffff000000000fff000fff,0x25d25d25d25d25d25d25d25d,0xda2da2000000000da2000da2,0xda2da225d25d25dda225dda2,0,0,0⟩
def v13 : W := ⟨0x514514500,0xfff000fff000ffffff000000,0x4cb4cb4cb4cb4cb4cb4cb4cb,0xb34000b34000b34b34000000,0xb344cbb344cbb34b344cb4cb,0,0,0⟩
def v14 : W := ⟨0x618618600,0xffffff000fff000000fff,0x696696696696696696696696,0x969969000969000000969,0x696969969696969696696969,0,0,0⟩
set_option maxRecDepth 100000 in
def B0 : List St := [⟨249600,0x21822862863821821860860,[v0,w0,w2,w3,w5,w6,w7]⟩,⟨249600,0x228638a18238618208a0860,[v0,w1,w2,w3,w5,w6,w7]⟩,⟨249600,0x21822861823821820860860,[v0,w0,w1,w2,w3,w5,w6,w7]⟩,⟨0xf00f00,0x21822862863821821860860,[v1,w0,w1,w3,w5,w6,w7]⟩,⟨0x3c000f00,0x21822862863821821860860,[v2,w0,w1,w2,w5,w6,w7]⟩,⟨4363144960,0x20822861863821821860820,[v3,w0,w5,w1,w2,w3,w6,w7]⟩,⟨8726286080,0x21822862863821821860860,[v4,w0,w1,w2,w3,w5,w7]⟩,⟨8726286080,0x21822862863821821860860,[v4,w0,w6,w1,w2,w3,w5,w7]⟩,⟨0xf3c000,0x228638a18238618208a0860,[v5,w1,w0,w3,w5,w6,w7]⟩,⟨0x3c03c000,0x228638a18238618208a0860,[v6,w1,w0,w2,w5,w6,w7]⟩,⟨4363370752,0x228638a28638618218a0860,[v7,w0,w2,w3,w6,w7]⟩,⟨4363370752,0x228638a18238618208a0860,[v7,w1,w0,w2,w3,w6,w7]⟩,⟨4363370752,0x218638a18638618218a0820,[v7,w5,w0,w2,w3,w6,w7]⟩,⟨4363370752,0x218638a08238618208a0820,[v7,w1,w5,w0,w2,w3,w6,w7]⟩,⟨8726495744,0x228638a28638618218a0860,[v8,w6,w0,w2,w3,w5,w7]⟩,⟨8726495744,0x228638a18238618208a0860,[v8,w1,w6,w0,w2,w3,w5,w7]⟩,⟨0x41043c400,0x228638a18238618208a0860,[v9,w1,w0,w2,w3,w5,w6]⟩,⟨8739914240,0x228638a28638618218a0860,[v10,w0,w1,w3,w5,w7]⟩,⟨8739914240,0x228638a28638618218a0860,[v10,w6,w0,w1,w3,w5,w7]⟩,⟨0x43c410400,0x228638a28638618218a0860,[v11,w0,w1,w2,w5,w6]⟩,⟨0x30c30c300,0x218638a18638618218a0820,[v12,w5,w0,w1,w2,w3,w7]⟩,⟨0x30c30c300,0x228638a28638618218a0860,[v12,w6,w0,w1,w2,w3,w7]⟩,⟨0x30c30c300,0x218638a18638618218a0820,[v12,w5,w6,w0,w1,w2,w3,w7]⟩,⟨0x514514500,0x218638a18638618218a0820,[v13,w5,w0,w1,w2,w3,w6]⟩,⟨0x618618600,0x228638a28638618218a0860,[v14,w6,w0,w1,w2,w3,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB0 : ([s0] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B0 := rfl
set_option maxRecDepth 100000 in
def fB0 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : (([s0] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 8).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a1 : (((B0.drop 8).take 10).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a2 : (((B0.drop 18).take 7).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 8 cB0a0
  apply all_next _ _ 8 10 cB0a1
  apply all_next _ _ 18 7 cB0a2
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 25 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s0] (by decide +kernel) (eqB0.symm ▸ hB0) hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v15 : W := ⟨0xf00000f00,0xfff000000000000000ffffff,0xe03e03e03e03e03e03e03e03,0x1fc0000000000000001fc1fc,0x1fce03e03e03e03e031fc1fc,0x1001000000000000000000,0,0x1001000000000000000000⟩
def v16 : W := ⟨0xf0003c000,0xfff000000fffffffff000000,0xe04e04e04e04e04e04e04e04,0x1fb0000001fb1fb1fb000000,0x1fbe04e041fb1fb1fbe04e04,0x1000000000000000,0,0x1000000000000000⟩
def v17 : W := ⟨4377821440,0xfff000fff000000fff000000,0x79079079079079079079079,0xf86000f86000000f86000000,0xf86079f86079079f86079079,0,0,0⟩
def v18 : W := ⟨0xf10410400,0xfff000fff000fff000000000,0xe82e82e82e82e82e82e82e82,0x17d00017d00017d000000000,0x17de8217de8217de82e82e82,0,0,0⟩
set_option maxRecDepth 100000 in
def B1 : List St := [⟨249600,0x20821861862820821861820,[v0,w0,w2,w4,w5,w6,w7]⟩,⟨249600,0x218628a08228608208a1820,[v0,w1,w2,w4,w5,w6,w7]⟩,⟨249600,0x20821860822820820861820,[v0,w0,w1,w2,w4,w5,w6,w7]⟩,⟨0xf00f00,0x20821861862820821861820,[v1,w0,w1,w4,w5,w6,w7]⟩,⟨0xf00000f00,0x20821861862820821861820,[v15,w0,w1,w2,w5,w6,w7]⟩,⟨8726286080,0x218628a18628608218a1820,[v4,w1,w2,w4,w5,w7]⟩,⟨8726286080,0x20821861862820821861820,[v4,w0,w1,w2,w4,w5,w7]⟩,⟨8726286080,0x218628a18628608218a1820,[v4,w6,w1,w2,w4,w5,w7]⟩,⟨8726286080,0x20821861862820821861820,[v4,w0,w6,w1,w2,w4,w5,w7]⟩,⟨0xf3c000,0x218628a08228608208a1820,[v5,w1,w0,w4,w5,w6,w7]⟩,⟨0xf0003c000,0x218628a08228608208a1820,[v16,w1,w0,w2,w5,w6,w7]⟩,⟨4363370752,0x218628a08228608208a1820,[v7,w1,w0,w2,w4,w6,w7]⟩,⟨8726495744,0x218628a08228608208a1820,[v8,w1,w6,w0,w2,w4,w5,w7]⟩,⟨0x41043c400,0x218628a08228608208a1820,[v9,w1,w0,w2,w4,w5,w6]⟩,⟨4377821440,0x218628a18628608218a1820,[v17,w0,w1,w4,w6,w7]⟩,⟨0xf10410400,0x218628a18628608218a1820,[v18,w0,w1,w2,w5,w6]⟩,⟨0x30c30c300,0x218628a18628608218a1820,[v12,w6,w0,w1,w2,w4,w7]⟩,⟨0x618618600,0x218628a18628608218a1820,[v14,w6,w0,w1,w2,w4,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB1 : ([s1] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B1 := rfl
set_option maxRecDepth 100000 in
def fB1 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : (([s1] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 14).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a1 : (((B1.drop 14).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 14 cB1a0
  apply all_next _ _ 14 4 cB1a1
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 18 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s1] (by decide +kernel) (eqB1.symm ▸ hB1) hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v19 : W := ⟨0x410410f00,0xfff000fff000ffffff,0x483483483483483483483483,0xb7c000b7c000b7cb7c,0x483483b7c483b7c483b7cb7c,0x40000000000000000000,0,0x40000000000000000000⟩
def v20 : W := ⟨5302665472,0xffffff000000000fff000000,0x1c91c91c91c91c91c91c91c9,0xe36e36000000000e36000000,0xe36e361c91c91c9e361c91c9,0,0,0⟩
def v21 : W := ⟨0xf08208200,0xffffff000000000000000fff,0xe14e14e14e14e14e14e14e14,0x1eb1eb0000000000000001eb,0x1eb1ebe14e14e14e14e141eb,0,0,0⟩
set_option maxRecDepth 100000 in
def B2 : List St := [⟨249600,0x208618a18a2820861860821,[v0,w0,w3,w4,w5,w6,w7]⟩,⟨249600,0x218a28e08628608608a0821,[v0,w1,w3,w4,w5,w6,w7]⟩,⟨249600,0x208618a0862820860860821,[v0,w0,w1,w3,w4,w5,w6,w7]⟩,⟨0x3c000f00,0x208618a18a2820861860821,[v2,w0,w1,w4,w5,w6,w7]⟩,⟨0xf00000f00,0x208618a18a2820861860821,[v15,w0,w1,w3,w5,w6,w7]⟩,⟨8726286080,0x208618a18a2820861860821,[v4,w0,w1,w3,w4,w5,w7]⟩,⟨8726286080,0x208618a18a2820861860821,[v4,w0,w6,w1,w3,w4,w5,w7]⟩,⟨0x410410f00,0x208218a1862820861860820,[v19,w0,w7,w1,w3,w4,w5,w6]⟩,⟨0x3c03c000,0x218a28e08628608608a0821,[v6,w1,w0,w4,w5,w6,w7]⟩,⟨0xf0003c000,0x218a28e08628608608a0821,[v16,w1,w0,w3,w5,w6,w7]⟩,⟨4363370752,0x218a28e08628608608a0821,[v7,w1,w0,w3,w4,w6,w7]⟩,⟨8726495744,0x218a28e18a28608618a0821,[v8,w6,w0,w3,w4,w5,w7]⟩,⟨8726495744,0x218a28e08628608608a0821,[v8,w1,w6,w0,w3,w4,w5,w7]⟩,⟨0x41043c400,0x218a28e18a28608618a0821,[v9,w0,w3,w4,w5,w6]⟩,⟨0x41043c400,0x218a28e08628608608a0821,[v9,w1,w0,w3,w4,w5,w6]⟩,⟨0x41043c400,0x218628e18628608618a0820,[v9,w7,w0,w3,w4,w5,w6]⟩,⟨0x41043c400,0x218628e08228608608a0820,[v9,w1,w7,w0,w3,w4,w5,w6]⟩,⟨5302665472,0x218a28e18a28608618a0821,[v20,w0,w1,w4,w6,w7]⟩,⟨0xf08208200,0x218a28e18a28608618a0821,[v21,w0,w1,w3,w5,w7]⟩,⟨0xf08208200,0x218a28e18a28608618a0821,[v21,w6,w0,w1,w3,w5,w7]⟩,⟨0x30c30c300,0x218a28e18a28608618a0821,[v12,w6,w0,w1,w3,w4,w7]⟩,⟨0x514514500,0x218628e18628608618a0820,[v13,w7,w0,w1,w3,w4,w6]⟩,⟨0x618618600,0x218a28e18a28608618a0821,[v14,w6,w0,w1,w3,w4,w5]⟩,⟨0x618618600,0x218628e18628608618a0820,[v14,w7,w0,w1,w3,w4,w5]⟩,⟨0x618618600,0x218628e18628608618a0820,[v14,w6,w7,w0,w1,w3,w4,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB2 : ([s2] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B2 := rfl
set_option maxRecDepth 100000 in
def fB2 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : (([s2] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 11).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a1 : (((B2.drop 11).take 11).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a2 : (((B2.drop 22).take 3).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 11 cB2a0
  apply all_next _ _ 11 11 cB2a1
  apply all_next _ _ 22 3 cB2a2
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 25 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s2] (by decide +kernel) (eqB2.symm ▸ hB2) hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by decide +kernel
def v22 : W := ⟨0x82083c800,0xffffffffffff000,0x924924924924924924924924,0x6db6db6db6db000,0x9249249246db6db6db6db924,0,0,0⟩
def v23 : W := ⟨0x820f20800,0xffffff000000fff000,0x938938938938938938938938,0x6c76c70000006c7000,0x9389386c76c79389386c7938,0x40000000000000000,0,0x40000000000000000⟩
def v24 : W := ⟨0x83c820800,0xfff000fff000000fff000,0x9e09e09e09e09e09e09e09e0,0x61f00061f00000061f000,0x9e061f9e061f9e09e061f9e0,0,0,0⟩
def v25 : W := ⟨0x924924900,0xfff000000fff000ffffff000,0x969969969969969969969969,0x696000000696000696696000,0x696969969696969696696969,0,0,0⟩
def v26 : W := ⟨0xa28a28a00,0xfff000fff000000ffffff,0xb34b34b34b34b34b34b34b34,0x4cb0004cb0000004cb4cb,0xb344cbb344cbb34b344cb4cb,0,0,0⟩
set_option maxRecDepth 100000 in
def B6 : List St := [⟨249600,0x218618228a2821821820861,[v0,w0,w2,w3,w5,w6,w8]⟩,⟨249600,0x228a2861862861820860861,[v0,w1,w2,w3,w5,w6,w8]⟩,⟨249600,0x21861821862821820820861,[v0,w0,w1,w2,w3,w5,w6,w8]⟩,⟨0xf00f00,0x218618228a2821821820861,[v1,w0,w1,w3,w5,w6,w8]⟩,⟨0x3c000f00,0x218618228a2821821820861,[v2,w0,w1,w2,w5,w6,w8]⟩,⟨4363144960,0x218618228a2821821820861,[v3,w0,w1,w2,w3,w6,w8]⟩,⟨4363144960,0x208618218a2821821820821,[v3,w0,w5,w1,w2,w3,w6,w8]⟩,⟨8726286080,0x218618228a2821821820861,[v4,w0,w6,w1,w2,w3,w5,w8]⟩,⟨0xf3c000,0x228a2861862861820860861,[v5,w1,w0,w3,w5,w6,w8]⟩,⟨0x3c03c000,0x228a2861862861820860861,[v6,w1,w0,w2,w5,w6,w8]⟩,⟨4363370752,0x228a28628a2861821860861,[v7,w0,w2,w3,w6,w8]⟩,⟨4363370752,0x228a2861862861820860861,[v7,w1,w0,w2,w3,w6,w8]⟩,⟨4363370752,0x218a28618a2861821860821,[v7,w5,w0,w2,w3,w6,w8]⟩,⟨4363370752,0x218a2860862861820860821,[v7,w1,w5,w0,w2,w3,w6,w8]⟩,⟨8726495744,0x228a28628a2861821860861,[v8,w6,w0,w2,w3,w5,w8]⟩,⟨8726495744,0x228a2861862861820860861,[v8,w1,w6,w0,w2,w3,w5,w8]⟩,⟨0x82083c800,0x228a2861862861820860861,[v22,w1,w0,w2,w3,w5,w6]⟩,⟨0x82083c800,0x228a1821861861820820861,[v22,w1,w8,w0,w2,w3,w5,w6]⟩,⟨8739914240,0x228a28628a2861821860861,[v10,w6,w0,w1,w3,w5,w8]⟩,⟨0x820f20800,0x228a18228a1861821820861,[v23,w8,w0,w1,w3,w5,w6]⟩,⟨0x83c820800,0x228a28628a2861821860861,[v24,w0,w1,w2,w5,w6]⟩,⟨0x83c820800,0x228a18228a1861821820861,[v24,w8,w0,w1,w2,w5,w6]⟩,⟨0x30c30c300,0x218a28618a2861821860821,[v12,w5,w0,w1,w2,w3,w8]⟩,⟨0x30c30c300,0x228a28628a2861821860861,[v12,w6,w0,w1,w2,w3,w8]⟩,⟨0x30c30c300,0x218a28618a2861821860821,[v12,w5,w6,w0,w1,w2,w3,w8]⟩,⟨0x924924900,0x218a28618a2861821860821,[v25,w5,w0,w1,w2,w3,w6]⟩,⟨0x924924900,0x228a18228a1861821820861,[v25,w8,w0,w1,w2,w3,w6]⟩,⟨0x924924900,0x218a18218a1861821820821,[v25,w5,w8,w0,w1,w2,w3,w6]⟩,⟨0xa28a28a00,0x228a28628a2861821860861,[v26,w6,w0,w1,w2,w3,w5]⟩,⟨0xa28a28a00,0x228a18228a1861821820861,[v26,w8,w0,w1,w2,w3,w5]⟩,⟨0xa28a28a00,0x228a18228a1861821820861,[v26,w6,w8,w0,w1,w2,w3,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB6 : ([s6] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B6 := rfl
set_option maxRecDepth 100000 in
def fB6 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU6 : (([s6] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB6a0 : (((B6.drop 0).take 8).all fB6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB6a1 : (((B6.drop 8).take 13).all fB6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB6a2 : (((B6.drop 21).take 10).all fB6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB6 : B6.all fB6 = true := by
  change (B6.drop 0).all fB6 = true
  apply all_next _ _ 0 8 cB6a0
  apply all_next _ _ 8 13 cB6a1
  apply all_next _ _ 21 10 cB6a2
  rw [List.drop_eq_nil_of_le (show B6.length ≤ 31 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : job.reject s6 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s6] (by decide +kernel) (eqB6.symm ▸ hB6) hU6
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v27 : W := ⟨0xf20820800,0xfff000000fff000000fff000,0xf20f20f20f20f20f20f20f20,0xdf0000000df0000000df000,0xdff20f200dff20f200dff20,0x1000001000000000000,0,0x1000001000000000000⟩
set_option maxRecDepth 100000 in
def B7 : List St := [⟨249600,0x208608218a1820821821821,[v0,w0,w2,w4,w5,w6,w8]⟩,⟨249600,0x218a1860861860820861821,[v0,w1,w2,w4,w5,w6,w8]⟩,⟨249600,0x20860820861820820821821,[v0,w0,w1,w2,w4,w5,w6,w8]⟩,⟨0xf00f00,0x208608218a1820821821821,[v1,w0,w1,w4,w5,w6,w8]⟩,⟨0xf00000f00,0x208608218a1820821821821,[v15,w0,w1,w2,w5,w6,w8]⟩,⟨4363144960,0x218a18618a1860821861821,[v3,w1,w2,w4,w6,w8]⟩,⟨4363144960,0x208608218a1820821821821,[v3,w0,w1,w2,w4,w6,w8]⟩,⟨8726286080,0x218a18618a1860821861821,[v4,w6,w1,w2,w4,w5,w8]⟩,⟨8726286080,0x208608218a1820821821821,[v4,w0,w6,w1,w2,w4,w5,w8]⟩,⟨0xf3c000,0x218a1860861860820861821,[v5,w1,w0,w4,w5,w6,w8]⟩,⟨0xf0003c000,0x218a1860861860820861821,[v16,w1,w0,w2,w5,w6,w8]⟩,⟨4363370752,0x218a1860861860820861821,[v7,w1,w0,w2,w4,w6,w8]⟩,⟨8726495744,0x218a1860861860820861821,[v8,w1,w6,w0,w2,w4,w5,w8]⟩,⟨0x82083c800,0x218a1860861860820861821,[v22,w1,w0,w2,w4,w5,w6]⟩,⟨0x82083c800,0x218a0820860860820821821,[v22,w1,w8,w0,w2,w4,w5,w6]⟩,⟨0x820f20800,0x218a08218a0860821821821,[v23,w8,w0,w1,w4,w5,w6]⟩,⟨0xf20820800,0x218a18618a1860821861821,[v27,w0,w1,w2,w5,w6]⟩,⟨0xf20820800,0x218a08218a0860821821821,[v27,w8,w0,w1,w2,w5,w6]⟩,⟨0x30c30c300,0x218a18618a1860821861821,[v12,w6,w0,w1,w2,w4,w8]⟩,⟨0x924924900,0x218a08218a0860821821821,[v25,w8,w0,w1,w2,w4,w6]⟩,⟨0xa28a28a00,0x218a18618a1860821861821,[v26,w6,w0,w1,w2,w4,w5]⟩,⟨0xa28a28a00,0x218a08218a0860821821821,[v26,w8,w0,w1,w2,w4,w5]⟩,⟨0xa28a28a00,0x218a08218a0860821821821,[v26,w6,w8,w0,w1,w2,w4,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB7 : ([s7] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B7 := rfl
set_option maxRecDepth 100000 in
def fB7 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU7 : (([s7] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB7a0 : (((B7.drop 0).take 7).all fB7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB7a1 : (((B7.drop 7).take 16).all fB7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB7 : B7.all fB7 = true := by
  change (B7.drop 0).all fB7 = true
  apply all_next _ _ 0 7 cB7a0
  apply all_next _ _ 7 16 cB7a1
  rw [List.drop_eq_nil_of_le (show B7.length ≤ 23 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : job.reject s7 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s7] (by decide +kernel) (eqB7.symm ▸ hB7) hU7
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : job.reject s8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : job.reject s9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : job.reject s10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : job.reject s11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : job.reject s12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : job.reject s13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : job.reject s14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : job.reject s15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : job.reject s16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : job.reject s17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : job.reject s18 = true := by decide +kernel
def v28 : W := ⟨0xc30c30c00,0xfffffffff000fff000,0xda2da2da2da2da2da2da2da2,0x25d25d25d00025d000,0xda2da225d25d25dda225dda2,0,0,0⟩
set_option maxRecDepth 100000 in
def B19 : List St := [⟨249600,0x21820822861820821821860,[v0,w0,w2,w4,w6,w7,w8]⟩,⟨249600,0x22861861821860820861860,[v0,w1,w2,w4,w6,w7,w8]⟩,⟨249600,0x21820821821820820821860,[v0,w0,w1,w2,w4,w6,w7,w8]⟩,⟨0xf00f00,0x21820822861820821821860,[v1,w0,w1,w4,w6,w7,w8]⟩,⟨0xf00000f00,0x21820822861820821821860,[v15,w0,w1,w2,w6,w7,w8]⟩,⟨8726286080,0x22861862861860821861860,[v4,w6,w1,w2,w4,w7,w8]⟩,⟨8726286080,0x21820822861820821821860,[v4,w0,w6,w1,w2,w4,w7,w8]⟩,⟨0x410410f00,0x22861862861860821861860,[v19,w1,w2,w4,w6,w8]⟩,⟨0x410410f00,0x21820822861820821821860,[v19,w0,w1,w2,w4,w6,w8]⟩,⟨0xf3c000,0x22861861821860820861860,[v5,w1,w0,w4,w6,w7,w8]⟩,⟨0xf0003c000,0x22861861821860820861860,[v16,w1,w0,w2,w6,w7,w8]⟩,⟨8726495744,0x22861861821860820861860,[v8,w1,w6,w0,w2,w4,w7,w8]⟩,⟨0x41043c400,0x22861861821860820861860,[v9,w1,w0,w2,w4,w6,w8]⟩,⟨0x82083c800,0x22861861821860820861860,[v22,w1,w0,w2,w4,w6,w7]⟩,⟨0x82083c800,0x22860821820860820821860,[v22,w1,w8,w0,w2,w4,w6,w7]⟩,⟨0x820f20800,0x22861862861860821861860,[v23,w0,w1,w4,w6,w7]⟩,⟨0x820f20800,0x22860822860860821821860,[v23,w8,w0,w1,w4,w6,w7]⟩,⟨0xf20820800,0x22860822860860821821860,[v27,w8,w0,w1,w2,w6,w7]⟩,⟨0x618618600,0x22861862861860821861860,[v14,w6,w0,w1,w2,w4,w8]⟩,⟨0xa28a28a00,0x22861862861860821861860,[v26,w6,w0,w1,w2,w4,w7]⟩,⟨0xa28a28a00,0x22860822860860821821860,[v26,w8,w0,w1,w2,w4,w7]⟩,⟨0xa28a28a00,0x22860822860860821821860,[v26,w6,w8,w0,w1,w2,w4,w7]⟩,⟨0xc30c30c00,0x22860822860860821821860,[v28,w8,w0,w1,w2,w4,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB19 : ([s19] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B19 := rfl
set_option maxRecDepth 100000 in
def fB19 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU19 : (([s19] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB19a0 : (((B19.drop 0).take 8).all fB19) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB19a1 : (((B19.drop 8).take 15).all fB19) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB19 : B19.all fB19 = true := by
  change (B19.drop 0).all fB19 = true
  apply all_next _ _ 0 8 cB19a0
  apply all_next _ _ 8 15 cB19a1
  rw [List.drop_eq_nil_of_le (show B19.length ≤ 23 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : job.reject s19 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s19] (by decide +kernel) (eqB19.symm ▸ hB19) hU19
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
def B20 : List St := [⟨249600,0x218608628a1820861820861,[v0,w0,w3,w4,w6,w7,w8]⟩,⟨249600,0x228a18a1861860860860861,[v0,w1,w3,w4,w6,w7,w8]⟩,⟨249600,0x21860861861820860820861,[v0,w0,w1,w3,w4,w6,w7,w8]⟩,⟨0x3c000f00,0x218608628a1820861820861,[v2,w0,w1,w4,w6,w7,w8]⟩,⟨0xf00000f00,0x218608628a1820861820861,[v15,w0,w1,w3,w6,w7,w8]⟩,⟨8726286080,0x218608628a1820861820861,[v4,w0,w6,w1,w3,w4,w7,w8]⟩,⟨0x410410f00,0x218608628a1820861820861,[v19,w0,w1,w3,w4,w6,w8]⟩,⟨0x410410f00,0x21820862861820861820860,[v19,w0,w7,w1,w3,w4,w6,w8]⟩,⟨0x3c03c000,0x228a18a1861860860860861,[v6,w1,w0,w4,w6,w7,w8]⟩,⟨0xf0003c000,0x228a18a1861860860860861,[v16,w1,w0,w3,w6,w7,w8]⟩,⟨8726495744,0x228a18a28a1860861860861,[v8,w6,w0,w3,w4,w7,w8]⟩,⟨8726495744,0x228a18a1861860860860861,[v8,w1,w6,w0,w3,w4,w7,w8]⟩,⟨0x41043c400,0x228a18a28a1860861860861,[v9,w0,w3,w4,w6,w8]⟩,⟨0x41043c400,0x228a18a1861860860860861,[v9,w1,w0,w3,w4,w6,w8]⟩,⟨0x41043c400,0x228618a2861860861860860,[v9,w7,w0,w3,w4,w6,w8]⟩,⟨0x41043c400,0x228618a1821860860860860,[v9,w1,w7,w0,w3,w4,w6,w8]⟩,⟨0x82083c800,0x228a18a1861860860860861,[v22,w1,w0,w3,w4,w6,w7]⟩,⟨0x82083c800,0x228a0861860860860820861,[v22,w1,w8,w0,w3,w4,w6,w7]⟩,⟨0x83c820800,0x228a18a28a1860861860861,[v24,w0,w1,w4,w6,w7]⟩,⟨0x83c820800,0x228a08628a0860861820861,[v24,w8,w0,w1,w4,w6,w7]⟩,⟨0xf08208200,0x228a18a28a1860861860861,[v21,w6,w0,w1,w3,w7,w8]⟩,⟨0xf20820800,0x228a08628a0860861820861,[v27,w8,w0,w1,w3,w6,w7]⟩,⟨0x618618600,0x228a18a28a1860861860861,[v14,w6,w0,w1,w3,w4,w8]⟩,⟨0x618618600,0x228618a2861860861860860,[v14,w7,w0,w1,w3,w4,w8]⟩,⟨0x618618600,0x228618a2861860861860860,[v14,w6,w7,w0,w1,w3,w4,w8]⟩,⟨0xa28a28a00,0x228a18a28a1860861860861,[v26,w6,w0,w1,w3,w4,w7]⟩,⟨0xa28a28a00,0x228a08628a0860861820861,[v26,w8,w0,w1,w3,w4,w7]⟩,⟨0xa28a28a00,0x228a08628a0860861820861,[v26,w6,w8,w0,w1,w3,w4,w7]⟩,⟨0xc30c30c00,0x228618a2861860861860860,[v28,w7,w0,w1,w3,w4,w6]⟩,⟨0xc30c30c00,0x228a08628a0860861820861,[v28,w8,w0,w1,w3,w4,w6]⟩,⟨0xc30c30c00,0x22860862860860861820860,[v28,w7,w8,w0,w1,w3,w4,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB20 : ([s20] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B20 := rfl
set_option maxRecDepth 100000 in
def fB20 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU20 : (([s20] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB20a0 : (((B20.drop 0).take 10).all fB20) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB20a1 : (((B20.drop 10).take 15).all fB20) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB20a2 : (((B20.drop 25).take 6).all fB20) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB20 : B20.all fB20 = true := by
  change (B20.drop 0).all fB20 = true
  apply all_next _ _ 0 10 cB20a0
  apply all_next _ _ 10 15 cB20a1
  apply all_next _ _ 25 6 cB20a2
  rw [List.drop_eq_nil_of_le (show B20.length ≤ 31 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : job.reject s20 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s20] (by decide +kernel) (eqB20.symm ▸ hB20) hU20
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : job.reject s21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : job.reject s22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : job.reject s23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : job.reject s24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h25 : job.reject s25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26 : job.reject s26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h27 : job.reject s27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h28 : job.reject s28 = true := by decide +kernel
def v29 : W := ⟨512,4095,0,4095,4095,0x1041040000040000040000,0,0x1041040000040000040000⟩
def v30 : W := ⟨2048,0xfff000,0,0xfff000,0xfff000,0x1041040001040000040000,0,0x1041040001040000040000⟩
def v31 : W := ⟨0x820820f00,0xfff000000ffffff,0x923923923923923923923923,0x6dc0000006dc6dc,0x9239239236dc9239236dc6dc,0x1040000000000040000,0,0x1040000000000040000⟩
def v32 : W := ⟨32768,0,0x4004004004004004004004,0,0x4004004004004004004004,0x1040000001000000,0,0x1040000001000000⟩
def v33 : W := ⟨131072,0xfff000000000000,0,0xfff000000000000,0xfff000000000000,0x1041041000001040000,0,0x1041041000001040000⟩
def v34 : W := ⟨0x410f10400,0xfff000fff000000000,0x4ba4ba4ba4ba4ba4ba4ba4ba,0xb45000b45000000000,0x4ba4bab454bab454ba4ba4ba,0x40000040000000000001,0,0x40000040000000000001⟩
def v35 : W := ⟨9598697984,0xfff000000000000000fff,0x3d43d43d43d43d43d43d43d4,0xc2b000000000000000c2b,0x3d4c2b3d43d43d43d43d4c2b,0,0,0⟩
def v36 : W := ⟨0xf04104100,0xfff000000000000fff000000,0xe49e49e49e49e49e49e49e49,0x1b60000000000001b6000000,0x1b6e49e49e49e491b6e49e49,0x1000001000000000000040,0,0x1000001000000000000040⟩
set_option maxRecDepth 100000 in
def B29 : List St := [⟨249600,0x20820820821820820820820,[v0,w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩,⟨0x3c000f00,0x20820821861820821820820,[v2,w0,w1,w2,w4,w5,w6,w7,w8]⟩,⟨4363144960,0x21861861861860821860820,[v3,w1,w2,w3,w4,w6,w7,w8]⟩,⟨4363144960,0x20820821861820821820820,[v3,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨512,0x20820821861820821820820,[v29,w1,w2,w3,w4,w5,w7,w8]⟩,⟨8726286080,0x21861861861860821860820,[v4,w1,w2,w3,w4,w5,w7,w8]⟩,⟨8726286080,0x20820821861820821820820,[v4,w0,w1,w2,w3,w4,w5,w7,w8]⟩,⟨8726286080,0x21861861861860821860820,[v4,w6,w1,w2,w3,w4,w5,w7,w8]⟩,⟨8726286080,0x20820821861820821820820,[v4,w0,w6,w1,w2,w3,w4,w5,w7,w8]⟩,⟨0x410410f00,0x21861861861860821860820,[v19,w1,w2,w3,w4,w5,w6,w8]⟩,⟨0x410410f00,0x20820821861820821820820,[v19,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨2048,0x20821861860820821860820,[v30,w1,w2,w3,w4,w5,w6,w7]⟩,⟨0x820820f00,0x21861861861860821860820,[v31,w1,w2,w3,w4,w5,w6,w7]⟩,⟨0x820820f00,0x20820821861820821820820,[v31,w0,w1,w2,w3,w4,w5,w6,w7]⟩,⟨0x820820f00,0x21860821860860821820820,[v31,w8,w1,w2,w3,w4,w5,w6,w7]⟩,⟨0xf3c000,0x21861860821860820860820,[v5,w1,w0,w3,w4,w5,w6,w7,w8]⟩,⟨0xf0003c000,0x21861860821860820860820,[v16,w1,w0,w2,w3,w5,w6,w7,w8]⟩,⟨4363370752,0x21861861861860821860820,[v7,w0,w2,w3,w4,w6,w7,w8]⟩,⟨4363370752,0x21861860821860820860820,[v7,w1,w0,w2,w3,w4,w6,w7,w8]⟩,⟨32768,0x21861860821860820860820,[v32,w0,w2,w3,w4,w5,w7,w8]⟩,⟨32768,0x21861860821860820860820,[v32,w6,w0,w2,w3,w4,w5,w7,w8]⟩,⟨8726495744,0x21861861861860821860820,[v8,w0,w2,w3,w4,w5,w7,w8]⟩,⟨8726495744,0x21861860821860820860820,[v8,w1,w0,w2,w3,w4,w5,w7,w8]⟩,⟨8726495744,0x21861861861860821860820,[v8,w6,w0,w2,w3,w4,w5,w7,w8]⟩,⟨8726495744,0x21861860821860820860820,[v8,w1,w6,w0,w2,w3,w4,w5,w7,w8]⟩,⟨0x41043c400,0x21861861861860821860820,[v9,w0,w2,w3,w4,w5,w6,w8]⟩,⟨0x41043c400,0x21861860821860820860820,[v9,w1,w0,w2,w3,w4,w5,w6,w8]⟩,⟨131072,0x21860820820860820820820,[v33,w0,w2,w3,w4,w5,w6,w7]⟩,⟨0x82083c800,0x21861861861860821860820,[v22,w0,w2,w3,w4,w5,w6,w7]⟩,⟨0x82083c800,0x21861860821860820860820,[v22,w1,w0,w2,w3,w4,w5,w6,w7]⟩,⟨0x82083c800,0x21860821860860821820820,[v22,w8,w0,w2,w3,w4,w5,w6,w7]⟩,⟨0x82083c800,0x21860820820860820820820,[v22,w1,w8,w0,w2,w3,w4,w5,w6,w7]⟩,⟨4377821440,0x21861861861860821860820,[v17,w0,w1,w3,w4,w6,w7,w8]⟩,⟨8739914240,0x21861861861860821860820,[v10,w0,w1,w3,w4,w5,w7,w8]⟩,⟨8739914240,0x21861861861860821860820,[v10,w6,w0,w1,w3,w4,w5,w7,w8]⟩,⟨0x410f10400,0x21861861861860821860820,[v34,w0,w1,w3,w4,w5,w6,w8]⟩,⟨0x820f20800,0x21861861861860821860820,[v23,w0,w1,w3,w4,w5,w6,w7]⟩,⟨0x820f20800,0x21860821860860821820820,[v23,w8,w0,w1,w3,w4,w5,w6,w7]⟩,⟨5302665472,0x21861861861860821860820,[v20,w0,w1,w2,w4,w6,w7,w8]⟩,⟨9598697984,0x21861861861860821860820,[v35,w0,w1,w2,w4,w5,w7,w8]⟩,⟨9598697984,0x21861861861860821860820,[v35,w6,w0,w1,w2,w4,w5,w7,w8]⟩,⟨0x43c410400,0x21861861861860821860820,[v11,w0,w1,w2,w4,w5,w6,w8]⟩,⟨0x83c820800,0x21861861861860821860820,[v24,w0,w1,w2,w4,w5,w6,w7]⟩,⟨0x83c820800,0x21860821860860821820820,[v24,w8,w0,w1,w2,w4,w5,w6,w7]⟩,⟨0xf04104100,0x21861861861860821860820,[v36,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0xf08208200,0x21861861861860821860820,[v21,w0,w1,w2,w3,w5,w7,w8]⟩,⟨0xf08208200,0x21861861861860821860820,[v21,w6,w0,w1,w2,w3,w5,w7,w8]⟩,⟨0xf10410400,0x21861861861860821860820,[v18,w0,w1,w2,w3,w5,w6,w8]⟩,⟨0xf20820800,0x21861861861860821860820,[v27,w0,w1,w2,w3,w5,w6,w7]⟩,⟨0xf20820800,0x21860821860860821820820,[v27,w8,w0,w1,w2,w3,w5,w6,w7]⟩,⟨0xa28a28a00,0x21860821860860821820820,[v26,w6,w8,w0,w1,w2,w3,w4,w5,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB29 : ([s29] : List St).flatMap (kidsLB 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9) = B29 := rfl
set_option maxRecDepth 100000 in
def fB29 (s : St) := !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU29 : (([s29] : List St).flatMap (kidsLU 0xf3cf3cf00 0xffffffffffffffffffffffff 0x20820820820820820820820 9)).all (fun s => !noptF 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB29a0 : (((B29.drop 0).take 3).all fB29) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB29a1 : (((B29.drop 3).take 12).all fB29) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB29a2 : (((B29.drop 15).take 7).all fB29) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB29a3 : (((B29.drop 22).take 16).all fB29) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB29a4 : (((B29.drop 38).take 13).all fB29) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB29 : B29.all fB29 = true := by
  change (B29.drop 0).all fB29 = true
  apply all_next _ _ 0 3 cB29a0
  apply all_next _ _ 3 12 cB29a1
  apply all_next _ _ 15 7 cB29a2
  apply all_next _ _ 22 16 cB29a3
  apply all_next _ _ 38 13 cB29a4
  rw [List.drop_eq_nil_of_le (show B29.length ≤ 51 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h29 : job.reject s29 = true := by
  have e := expand_refute 0xf3cf3cf00 4433594880 0xe34b08500 0xffffffffffffffffffffffff 0x20820820820820820820820 7 1 [s29] (by decide +kernel) (eqB29.symm ▸ hB29) hU29
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 (cell h25 (cell h26 (cell h27 (cell h28 (cell h29 rfl))))))))))))))))))))))))))))))
end N1
theorem g24 : SubRefute 65447120640 10 1 := N1.job.cert N1.valid (bc g1 (bc g2 (bc g4 (bc g5 (bc g9 (bc g15 (bc g16 (bc g17 (bc g18 (bc g6 (bc g19 (bc g20 (bc g21 (bc g22 (bc g23 ball_nil))))))))))))))) N1.result
set_option maxRecDepth 100000 in
theorem g25 : SubRefute 988524160 8 1 := Sym605.transfer [(8,10),(14,16),(19,20),(20,24),(21,26),(22,30),(23,31),(24,32),(26,28),(28,33),(30,34),(31,32),(32,34),(34,35)] (B := 50164067200) (by decide +kernel) (by decide +kernel) (by decide +kernel) g14
def j8 : Job := ⟨0xf00f3c000,4299374592,0xe00b08000,0x7ffffffff,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g26 : SubRefute 0xf00f3c000 5 1 := j8.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g27 : SubRefute 57996435456 5 1 := Sym605.transfer [(13,15),(19,21),(31,33)] (B := 64440483840) (by decide +kernel) (by decide +kernel) (by decide +kernel) g26
def j9 : Job := ⟨0xf80fbe000,4299374592,0xe80b8a000,0x3ffffffffffff,2080,2080,6,[(0xf00f3c000,6),(0xd80db6000,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g28 : SubRefute 0xf80fbe000 6 1 := j9.cert (by decide +kernel) (bc g26 (bc g27 ball_nil)) (by decide +kernel)
def j10 : Job := ⟨0xfbefbe000,4433592320,0xeb6b8a000,0xfffffffffffffffffffff,2080,2144,8,[(0xf3cf3c000,8),(0xf80fbe000,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g29 : SubRefute 0xfbefbe000 8 1 := j10.cert (by decide +kernel) (bc g17 (bc g28 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g30 : SubRefute 32212379520 6 1 := Sym605.transfer [(7,32),(9,14),(10,11),(11,12),(12,17),(13,31),(14,32),(15,31),(16,18),(17,19),(18,20),(19,21),(20,22),(21,23),(22,24),(23,25),(24,26),(25,34),(26,34),(27,34),(28,34),(29,34),(30,34),(31,33)] (B := 15267324800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g12
set_option maxRecDepth 100000 in
theorem g31 : SubRefute 7989120 6 1 := Sym605.transfer [(7,22),(8,10),(9,16),(10,11),(11,12),(12,17),(13,19),(14,22),(15,19),(16,18),(17,23),(18,24),(19,25),(20,26),(21,27),(22,28),(23,29),(24,30),(25,26),(26,29),(27,28),(28,31),(29,32),(30,33),(32,33)] (B := 15267324800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g12
set_option maxRecDepth 100000 in
theorem g32 : SubRefute 30072227584 6 1 := Sym605.transfer [(8,11),(9,12),(10,13),(11,17),(12,18),(13,19),(17,23),(18,24),(19,25),(23,26),(24,27),(25,28)] (B := 30541987840) (by decide +kernel) (by decide +kernel) (by decide +kernel) g5
def j11 : Job := ⟨0x78079e780,4299244160,0x68038a500,0xfffffffffffffff,133152,133152,7,[(0x78001e780,7),(7989120,7),(0x70071c700,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g33 : SubRefute 0x78079e780 7 1 := j11.cert (by decide +kernel) (bc g30 (bc g31 (bc g32 ball_nil))) (by decide +kernel)
namespace N2
def job : Job := ⟨0xf80fbef80,4299377280,0xe80b8a500,0xffffffffffffffffffffffff,8521760,9054240,9,[(0xf00f3cf00,9),(0xd80db6d80,9),(0x78001e780,7),(7989120,7)]⟩
def w0 : W := ⟨3968,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩
def w1 : W := ⟨253952,0xfffffffff000000000,0xc00c00c00c00c00c00c00c,0xff3ff3ff3000000000,0xc00cff3ff3ff300c00c00c,0,0,0⟩
def w2 : W := ⟨0xf80000,0xfff000000000000000000,0xf00f00f00f00f00f00f00f0,0xf0f000000000000000000,0xf0f0f0f00f00f00f00f00f0,4096,0,4096⟩
def w3 : W := ⟨0xf80000000,0xfff000000000000000000000,0xf00f00f00f00f00f00f00f00,0xff000000000000000000000,0xfff00f00f00f00f00f00f00,262144,0,262144⟩
def w4 : W := ⟨0x80082080,4095,0x114114114114114114114114,3819,0x114114114114114114114eeb,1,0,1⟩
def w5 : W := ⟨4296032512,0xfff000000000fff000000000,0x21021021021021021021021,0xfde000000000fde000000000,0xfde021021021fde021021021,0,0,0⟩
def w6 : W := ⟨8592065024,0xfff000,0x248248248248248248248248,0xdb7000,0x248248248248248248db7248,64,0,64⟩
def w7 : W := ⟨0x400410400,0xfff000fff000000000000,0x402402402402402402402402,0xbfd000bfd000000000000,0x402bfd402bfd402402402402,0,0,0⟩
def w8 : W := ⟨0x800820800,0xfff000000fff000000,0x880880880880880880880880,0x77f00000077f000000,0x88088077f88088077f880880,266240,0,266240⟩
def s0 : St := ⟨0,8783904,[w0,w1,w2,w5,w7,w8]⟩
def s1 : St := ⟨0,8525856,[w0,w1,w3,w5,w7,w8]⟩
def s2 : St := ⟨0,8521760,[w0,w2,w3,w5,w7,w8]⟩
def s3 : St := ⟨0,8521760,[w1,w2,w3,w5,w7,w8]⟩
def s4 : St := ⟨0,8521760,[w0,w1,w2,w3,w5,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end N2
theorem g34 : SubRefute 66588503936 9 1 := N2.job.cert N2.valid (bc g4 (bc g3 (bc g30 (bc g31 ball_nil)))) N2.result
set_option maxRecDepth 100000 in
theorem g35 : SubRefute 443131520 6 1 := Sym605.transfer [(8,10),(14,16),(19,20),(20,23),(21,24),(22,26),(23,29),(24,30),(26,28),(28,31),(29,32),(30,33),(31,32)] (B := 15267324800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g12
namespace N3
def job : Job := ⟨0xfbefbef80,4433595008,0xeb6b8a500,0xffffffffffffffffffffffffffffffffffff,0x820820820820820,0x9248638a38a28a0,11,[(0xf3cf3cf00,11),(0xd80db6d80,9),(0xbae02eb80,9),(988524160,9),(0x79e780780,8),(0xfbefbe000,9),(0x78079e780,8),(0xf80fbef80,10),(0x38e00e380,7),(443131520,7)]⟩
def w0 : W := ⟨3968,0xffffffffffff,0x300030003000300030003000300030003,0xfffcfffcfffc,0x300030003000300030003fffcfffcfffc,0x40000000,0,0x40000000⟩
def w1 : W := ⟨253952,0xffffffffffff000000000000,0xc000c000c000c000c000c000c000c000c,0xfff3fff3fff3000000000000,0xc000c000cfff3fff3fff3000c000c000c,16777216,0,16777216⟩
def w2 : W := ⟨0xf80000,0xffff000000000000000000000000,0xf000f000f000f000f000f000f000f000f0,0xff0f000000000000000000000000,0xf000f0ff0f00f000f000f000f000f000f0,0x1000000001000,0,0x1000000001000⟩
def w3 : W := ⟨0x3e000000,0xffff0000000000000000000000000000,0xf000f000f000f000f000f000f000f000f00,0xf0ff0000000000000000000000000000,0xf00f0ff0f000f000f000f000f000f000f00,0x41000000040,0,0x41000000040⟩
def w4 : W := ⟨0xf80000000,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,0x40000000040000,0,0x40000000040000⟩
def w5 : W := ⟨0x82082080,65535,0x111411141114111411141114111411141114,61163,0x11141114111411141114111411141114eeeb,1,0,1⟩
def w6 : W := ⟨4363141376,0xffff0000000000000000ffff000000000000,0x22102210221022102210221022102210221,0xfdde0000000000000000fdde000000000000,0xfdde0221022102210221fdde022102210221,0x40000000040000,0,0x40000000040000⟩
def w7 : W := ⟨8726282752,0xffff00000000000000000000ffff0000,0x204820482048204820482048204820482048,0xdfb700000000000000000000dfb70000,0x2048dfb720482048204820482048dfb72048,64,0,64⟩
def w8 : W := ⟨0x410410400,0xffff0000ffff0000000000000000,0x440244024402440244024402440244024402,0xbbfd0000bbfd0000000000000000,0x44024402bbfd4402bbfd4402440244024402,0x1000000001000,0,0x1000000001000⟩
def w9 : W := ⟨0x820820800,0xffff00000000ffff00000000,0x888088808880888088808880888088808880,0x777f00000000777f00000000,0x888088808880777f88808880777f88808880,0x41001001000000,0,0x41001001000000⟩
def s0 : St := ⟨0,0x8a1821861860820,[w0,w1,w2,w3,w6,w7,w8,w9]⟩
def s1 : St := ⟨0,0x861862861820860,[w0,w1,w2,w4,w6,w7,w8,w9]⟩
def s2 : St := ⟨0,0x862821861821820,[w0,w1,w3,w4,w6,w7,w8,w9]⟩
def s3 : St := ⟨0,0x861821862820820,[w0,w2,w3,w4,w6,w7,w8,w9]⟩
def s4 : St := ⟨0,0x8618218a1820820,[w1,w2,w3,w4,w6,w7,w8,w9]⟩
def s5 : St := ⟨0,0x861821861820820,[w0,w1,w2,w3,w4,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
def v0 : W := ⟨257920,0xffffffffffffffffffffffff,0xf000f000f000f000f000f000f000f000f,0xfff0fff0fff0fff0fff0fff0,0xf000f000ffff0fff0fff0fff0fff0fff0,0,0,0⟩
def v1 : W := ⟨0xf80f80,0xffff000000000000ffffffffffff,0xf300f300f300f300f300f300f300f300f3,0xff0c000000000000ff0cff0cff0c,0xf300f3ff0c00f300f300f3ff0cff0cff0c,0,0,0⟩
def v2 : W := ⟨0x3e000f80,0xffff0000000000000000ffffffffffff,0xf030f030f030f030f030f030f030f030f03,0xf0fc0000000000000000f0fcf0fcf0fc,0xf03f0fc0f030f030f030f03f0fcf0fcf0fc,0,0,0⟩
def v3 : W := ⟨4363145088,0xffff0000000000000000ffffffffffffffff,0x22302230223022302230223022302230223,0xfddc0000000000000000fddcfddcfddcfddc,0xfddc0223022302230223fddcfddcfddcfddc,0,0,0⟩
def v4 : W := ⟨8726286208,0xffff0000000000000000ffffffffffff,0x204b204b204b204b204b204b204b204b204b,0xdfb40000000000000000dfb4dfb4dfb4,0x204bdfb4204b204b204b204bdfb4dfb4dfb4,0,0,0⟩
def v5 : W := ⟨0x820820f80,0xffff00000000ffffffffffff,0x888388838883888388838883888388838883,0x777c00000000777c777c777c,0x888388838883777c88838883777c777c777c,0,0,0⟩
def v6 : W := ⟨0xfbe000,0xffffffffffffffff000000000000,0xfc00fc00fc00fc00fc00fc00fc00fc00fc,0xff03ff03ff03ff03000000000000,0xfc00fcff03ff03ff03ff0300fc00fc00fc,0,0,0⟩
def v7 : W := ⟨0x3e03e000,0xffff0000ffffffffffff000000000000,0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c,0xf0f30000f0f3f0f3f0f3000000000000,0xf0cf0f30f0cf0f3f0f3f0f30f0c0f0c0f0c,0,0,0⟩
def v8 : W := ⟨4363378944,0xffff00000000ffffffffffff000000000000,0x22d022d022d022d022d022d022d022d022d,0xfdd200000000fdd2fdd2fdd2000000000000,0xfdd2022d022dfdd2fdd2fdd2022d022d022d,0,0,0⟩
def v9 : W := ⟨8726503936,0xffff0000ffffffffffff0000ffff0000,0x204c204c204c204c204c204c204c204c204c,0xdfb30000dfb3dfb3dfb30000dfb30000,0x204cdfb3204cdfb3dfb3dfb3204cdfb3204c,0,0,0⟩
def v10 : W := ⟨131072,0xffff00000000000000000000,0,0xffff00000000000000000000,0xffff00000000000000000000,0x41001001000000,0,0x41001001000000⟩
def v11 : W := ⟨8740438528,0xffffffff0000000000000000ffff0000,0x20f820f820f820f820f820f820f820f820f8,0xdf07df070000000000000000df070000,0x20f8df07df0720f820f820f820f8df0720f8,0,0,0⟩
def v12 : W := ⟨0x820fa0800,0xffffffff00000000ffff00000000,0x88f088f088f088f088f088f088f088f088f0,0x770f770f00000000770f00000000,0x88f088f0770f770f88f088f0770f88f088f0,0x1000000000000,0,0x1000000000000⟩
def v13 : W := ⟨0x43e410400,0xffffffff0000ffff0000000000000000,0x4f024f024f024f024f024f024f024f024f02,0xb0fdb0fd0000b0fd0000000000000000,0x4f02b0fdb0fd4f02b0fd4f024f024f024f02,0,0,0⟩
def v14 : W := ⟨0x83e820800,0xffff0000ffff00000000ffff00000000,0x8f808f808f808f808f808f808f808f808f80,0x707f0000707f00000000707f00000000,0x8f80707f8f80707f8f808f80707f8f808f80,68719476736,0,68719476736⟩
def v15 : W := ⟨0x30c30c300,0xffffffff000000000000ffff0000ffff0000,0x226922692269226922692269226922692269,0xdd96dd96000000000000dd960000dd960000,0xdd96dd96226922692269dd962269dd962269,0,0,0⟩
def v16 : W := ⟨0x514514500,0xffff0000ffff0000ffffffff000000000000,0x462346234623462346234623462346234623,0xb9dc0000b9dc0000b9dcb9dc000000000000,0xb9dc4623b9dc4623b9dcb9dc462346234623,0,0,0⟩
def v17 : W := ⟨0x924924900,0xffff00000000ffff0000ffffffff00000000,0x8aa18aa18aa18aa18aa18aa18aa18aa18aa1,0x755e00000000755e0000755e755e00000000,0x755e8aa18aa1755e8aa1755e755e8aa18aa1,0x40000000000000,0,0x40000000000000⟩
def v18 : W := ⟨0xa28a28a00,0xffff0000ffff00000000ffffffff0000,0xa8c8a8c8a8c8a8c8a8c8a8c8a8c8a8c8a8c8,0x57370000573700000000573757370000,0xa8c85737a8c85737a8c8a8c857375737a8c8,0,0,0⟩
def v19 : W := ⟨0xc30c30c00,0xffffffffffff0000ffff00000000,0xcc82cc82cc82cc82cc82cc82cc82cc82cc82,0x337d337d337d0000337d00000000,0xcc82cc82337d337d337dcc82337dcc82cc82,0x1000000000000,0,0x1000000000000⟩
set_option maxRecDepth 100000 in
def B0 : List St := [⟨257920,0x8a1821821860820,[v0,w0,w2,w3,w6,w7,w8,w9]⟩,⟨257920,0x8a1821860860820,[v0,w1,w2,w3,w6,w7,w8,w9]⟩,⟨257920,0x8a1821820860820,[v0,w0,w1,w2,w3,w6,w7,w8,w9]⟩,⟨0xf80f80,0x8a1821821860820,[v1,w0,w1,w3,w6,w7,w8,w9]⟩,⟨0x3e000f80,0x8a1821821860820,[v2,w0,w1,w2,w6,w7,w8,w9]⟩,⟨4363145088,0x861821821820820,[v3,w0,w6,w1,w2,w3,w7,w8,w9]⟩,⟨8726286208,0x8a1821821860820,[v4,w0,w1,w2,w3,w6,w8,w9]⟩,⟨0x820820f80,0x8a1821821860820,[v5,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0x820820f80,0x860820820860820,[v5,w0,w9,w1,w2,w3,w6,w7,w8]⟩,⟨0xfbe000,0x8a1821860860820,[v6,w1,w0,w3,w6,w7,w8,w9]⟩,⟨0x3e03e000,0x8a1821860860820,[v7,w1,w0,w2,w6,w7,w8,w9]⟩,⟨4363378944,0x861821861820820,[v8,w6,w0,w2,w3,w7,w8,w9]⟩,⟨4363378944,0x861821860820820,[v8,w1,w6,w0,w2,w3,w7,w8,w9]⟩,⟨8726503936,0x8a1821861860820,[v9,w0,w2,w3,w6,w8,w9]⟩,⟨8726503936,0x8a1821860860820,[v9,w1,w0,w2,w3,w6,w8,w9]⟩,⟨131072,0x860820860860820,[v10,w1,w0,w2,w3,w6,w7,w8]⟩,⟨8740438528,0x8a1821861860820,[v11,w0,w1,w3,w6,w8,w9]⟩,⟨0x820fa0800,0x8a1821861860820,[v12,w0,w1,w3,w6,w7,w8]⟩,⟨0x820fa0800,0x860820860860820,[v12,w9,w0,w1,w3,w6,w7,w8]⟩,⟨0x43e410400,0x8a1821861860820,[v13,w0,w1,w2,w6,w7,w9]⟩,⟨0x83e820800,0x8a1821861860820,[v14,w0,w1,w2,w6,w7,w8]⟩,⟨0x83e820800,0x860820860860820,[v14,w9,w0,w1,w2,w6,w7,w8]⟩,⟨0x30c30c300,0x861821861820820,[v15,w6,w0,w1,w2,w3,w8,w9]⟩,⟨0x514514500,0x861821861820820,[v16,w6,w0,w1,w2,w3,w7,w9]⟩,⟨0x924924900,0x861821861820820,[v17,w6,w0,w1,w2,w3,w7,w8]⟩,⟨0x924924900,0x860820860860820,[v17,w9,w0,w1,w2,w3,w7,w8]⟩,⟨0x924924900,0x820820860820820,[v17,w6,w9,w0,w1,w2,w3,w7,w8]⟩,⟨0xa28a28a00,0x860820860860820,[v18,w9,w0,w1,w2,w3,w6,w8]⟩,⟨0xc30c30c00,0x860820860860820,[v19,w9,w0,w1,w2,w3,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB0 : ([s0] : List St).flatMap (kidsLB 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10) = B0 := rfl
set_option maxRecDepth 100000 in
def fB0 (s : St) := !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : (([s0] : List St).flatMap (kidsLU 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10)).all (fun s => !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a1 : (((B0.drop 1).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a2 : (((B0.drop 3).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a3 : (((B0.drop 4).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a4 : (((B0.drop 6).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a5 : (((B0.drop 11).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a6 : (((B0.drop 13).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a7 : (((B0.drop 14).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a8 : (((B0.drop 15).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a9 : (((B0.drop 16).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a10 : (((B0.drop 19).take 6).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a11 : (((B0.drop 25).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 1 cB0a0
  apply all_next _ _ 1 2 cB0a1
  apply all_next _ _ 3 1 cB0a2
  apply all_next _ _ 4 2 cB0a3
  apply all_next _ _ 6 5 cB0a4
  apply all_next _ _ 11 2 cB0a5
  apply all_next _ _ 13 1 cB0a6
  apply all_next _ _ 14 1 cB0a7
  apply all_next _ _ 15 1 cB0a8
  apply all_next _ _ 16 3 cB0a9
  apply all_next _ _ 19 6 cB0a10
  apply all_next _ _ 25 4 cB0a11
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 29 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 8 1 [s0] (by decide +kernel) (eqB0.symm ▸ hB0) hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v20 : W := ⟨0xf80000f80,0xffff00000000000000000000ffffffffffff,0xf003f003f003f003f003f003f003f003f003,0xffc000000000000000000000ffc0ffc0ffc,0xffcf003f003f003f003f0030ffc0ffc0ffc,0,0,0⟩
def v21 : W := ⟨0xf8003e000,0xffff00000000ffffffffffff000000000000,0xf00cf00cf00cf00cf00cf00cf00cf00cf00c,0xff3000000000ff30ff30ff3000000000000,0xff3f00cf00c0ff30ff30ff3f00cf00cf00c,0,0,0⟩
def v22 : W := ⟨4378345728,0xffff0000ffff00000000ffff000000000000,0x2f102f102f102f102f102f102f102f102f1,0xfd0e0000fd0e00000000fd0e000000000000,0xfd0e02f1fd0e02f102f1fd0e02f102f102f1,0,0,0⟩
def v23 : W := ⟨0xf90410400,0xffff0000ffff0000ffff0000000000000000,0xf402f402f402f402f402f402f402f402f402,0xbfd00000bfd00000bfd0000000000000000,0xbfdf4020bfdf4020bfdf402f402f402f402,0,0,0⟩
def v24 : W := ⟨0xfa0820800,0xffff00000000ffff00000000ffff00000000,0xf880f880f880f880f880f880f880f880f880,0x77f00000000077f00000000077f00000000,0x77ff880f880077ff880f880077ff880f880,0x40000000000000,0,0x40000000000000⟩
def v25 : W := ⟨0x618618600,0xffffffff0000ffff00000000ffff0000,0x644a644a644a644a644a644a644a644a644a,0x9bb59bb500009bb5000000009bb50000,0x644a9bb59bb5644a9bb5644a644a9bb5644a,0,0,0⟩
set_option maxRecDepth 100000 in
def B1 : List St := [⟨257920,0x861862821820860,[v0,w0,w2,w4,w6,w7,w8,w9]⟩,⟨257920,0x861862860820860,[v0,w1,w2,w4,w6,w7,w8,w9]⟩,⟨257920,0x861862820820860,[v0,w0,w1,w2,w4,w6,w7,w8,w9]⟩,⟨0xf80f80,0x861862821820860,[v1,w0,w1,w4,w6,w7,w8,w9]⟩,⟨0xf80000f80,0x861862821820860,[v20,w0,w1,w2,w6,w7,w8,w9]⟩,⟨8726286208,0x861862861820860,[v4,w1,w2,w4,w6,w8,w9]⟩,⟨8726286208,0x861862821820860,[v4,w0,w1,w2,w4,w6,w8,w9]⟩,⟨8726286208,0x861862861820820,[v4,w7,w1,w2,w4,w6,w8,w9]⟩,⟨8726286208,0x861862821820820,[v4,w0,w7,w1,w2,w4,w6,w8,w9]⟩,⟨0x820820f80,0x861862821820860,[v5,w0,w1,w2,w4,w6,w7,w8]⟩,⟨0x820820f80,0x820861820820860,[v5,w0,w9,w1,w2,w4,w6,w7,w8]⟩,⟨0xfbe000,0x861862860820860,[v6,w1,w0,w4,w6,w7,w8,w9]⟩,⟨0xf8003e000,0x861862860820860,[v21,w1,w0,w2,w6,w7,w8,w9]⟩,⟨8726503936,0x861862860820860,[v9,w1,w0,w2,w4,w6,w8,w9]⟩,⟨8726503936,0x861862860820820,[v9,w1,w7,w0,w2,w4,w6,w8,w9]⟩,⟨131072,0x820861860820860,[v10,w1,w0,w2,w4,w6,w7,w8]⟩,⟨4378345728,0x861862861820860,[v22,w0,w1,w4,w7,w8,w9]⟩,⟨0x820fa0800,0x861862861820860,[v12,w0,w1,w4,w6,w7,w8]⟩,⟨0x820fa0800,0x820861860820860,[v12,w9,w0,w1,w4,w6,w7,w8]⟩,⟨0xf90410400,0x861862861820860,[v23,w0,w1,w2,w6,w7,w9]⟩,⟨0xfa0820800,0x861862861820860,[v24,w0,w1,w2,w6,w7,w8]⟩,⟨0xfa0820800,0x820861860820860,[v24,w9,w0,w1,w2,w6,w7,w8]⟩,⟨0x30c30c300,0x861862861820820,[v15,w7,w0,w1,w2,w4,w8,w9]⟩,⟨0x924924900,0x820861860820860,[v17,w9,w0,w1,w2,w4,w7,w8]⟩,⟨0x618618600,0x861862861820820,[v25,w7,w0,w1,w2,w4,w6,w9]⟩,⟨0xa28a28a00,0x861862861820820,[v18,w7,w0,w1,w2,w4,w6,w8]⟩,⟨0xa28a28a00,0x820861860820860,[v18,w9,w0,w1,w2,w4,w6,w8]⟩,⟨0xa28a28a00,0x820861860820820,[v18,w7,w9,w0,w1,w2,w4,w6,w8]⟩,⟨0xc30c30c00,0x820861860820860,[v19,w9,w0,w1,w2,w4,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB1 : ([s1] : List St).flatMap (kidsLB 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10) = B1 := rfl
set_option maxRecDepth 100000 in
def fB1 (s : St) := !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : (([s1] : List St).flatMap (kidsLU 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10)).all (fun s => !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 3).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a1 : (((B1.drop 3).take 10).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a2 : (((B1.drop 13).take 3).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a3 : (((B1.drop 16).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a4 : (((B1.drop 17).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 3 cB1a0
  apply all_next _ _ 3 10 cB1a1
  apply all_next _ _ 13 3 cB1a2
  apply all_next _ _ 16 1 cB1a3
  apply all_next _ _ 17 12 cB1a4
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 29 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 8 1 [s1] (by decide +kernel) (eqB1.symm ▸ hB1) hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v26 : W := ⟨0x410410f80,0xffff0000ffff0000ffffffffffff,0x440344034403440344034403440344034403,0xbbfc0000bbfc0000bbfcbbfcbbfc,0x44034403bbfc4403bbfc4403bbfcbbfcbbfc,0,0,0⟩
def v27 : W := ⟨0x41043e400,0xffffffffffffffff000000000000,0x440e440e440e440e440e440e440e440e440e,0xbbf1bbf1bbf1bbf1000000000000,0x440e440ebbf1bbf1bbf1bbf1440e440e440e,0,0,0⟩
def v28 : W := ⟨5336219904,0xffffffff000000000000ffff000000000000,0xf210f210f210f210f210f210f210f210f21,0xf0def0de000000000000f0de000000000000,0xf0def0de0f210f210f21f0de0f210f210f21,0,0,0⟩
def v29 : W := ⟨0xf88208200,0xffffffff00000000000000000000ffff0000,0xf048f048f048f048f048f048f048f048f048,0xfb70fb7000000000000000000000fb70000,0xfb70fb7f048f048f048f048f0480fb7f048,0,0,0⟩
set_option maxRecDepth 100000 in
def B2 : List St := [⟨257920,0x862821821821820,[v0,w0,w3,w4,w6,w7,w8,w9]⟩,⟨257920,0x862821860821820,[v0,w1,w3,w4,w6,w7,w8,w9]⟩,⟨257920,0x862821820821820,[v0,w0,w1,w3,w4,w6,w7,w8,w9]⟩,⟨0x3e000f80,0x862821821821820,[v2,w0,w1,w4,w6,w7,w8,w9]⟩,⟨0xf80000f80,0x862821821821820,[v20,w0,w1,w3,w6,w7,w8,w9]⟩,⟨8726286208,0x862821821821820,[v4,w0,w1,w3,w4,w6,w8,w9]⟩,⟨0x410410f80,0x861821821820820,[v26,w0,w8,w1,w3,w4,w6,w7,w9]⟩,⟨0x820820f80,0x862821821821820,[v5,w0,w1,w3,w4,w6,w7,w8]⟩,⟨0x820820f80,0x821820820821820,[v5,w0,w9,w1,w3,w4,w6,w7,w8]⟩,⟨0x3e03e000,0x862821860821820,[v7,w1,w0,w4,w6,w7,w8,w9]⟩,⟨0xf8003e000,0x862821860821820,[v21,w1,w0,w3,w6,w7,w8,w9]⟩,⟨8726503936,0x862821861821820,[v9,w0,w3,w4,w6,w8,w9]⟩,⟨8726503936,0x862821860821820,[v9,w1,w0,w3,w4,w6,w8,w9]⟩,⟨0x41043e400,0x861821861820820,[v27,w8,w0,w3,w4,w6,w7,w9]⟩,⟨0x41043e400,0x861821860820820,[v27,w1,w8,w0,w3,w4,w6,w7,w9]⟩,⟨131072,0x821820860821820,[v10,w1,w0,w3,w4,w6,w7,w8]⟩,⟨5336219904,0x862821861821820,[v28,w0,w1,w4,w7,w8,w9]⟩,⟨0x83e820800,0x862821861821820,[v14,w0,w1,w4,w6,w7,w8]⟩,⟨0x83e820800,0x821820860821820,[v14,w9,w0,w1,w4,w6,w7,w8]⟩,⟨0xf88208200,0x862821861821820,[v29,w0,w1,w3,w6,w8,w9]⟩,⟨0xfa0820800,0x862821861821820,[v24,w0,w1,w3,w6,w7,w8]⟩,⟨0xfa0820800,0x821820860821820,[v24,w9,w0,w1,w3,w6,w7,w8]⟩,⟨0x514514500,0x861821861820820,[v16,w8,w0,w1,w3,w4,w7,w9]⟩,⟨0x924924900,0x821820860821820,[v17,w9,w0,w1,w3,w4,w7,w8]⟩,⟨0x618618600,0x861821861820820,[v25,w8,w0,w1,w3,w4,w6,w9]⟩,⟨0xa28a28a00,0x821820860821820,[v18,w9,w0,w1,w3,w4,w6,w8]⟩,⟨0xc30c30c00,0x861821861820820,[v19,w8,w0,w1,w3,w4,w6,w7]⟩,⟨0xc30c30c00,0x821820860821820,[v19,w9,w0,w1,w3,w4,w6,w7]⟩,⟨0xc30c30c00,0x820820860820820,[v19,w8,w9,w0,w1,w3,w4,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB2 : ([s2] : List St).flatMap (kidsLB 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10) = B2 := rfl
set_option maxRecDepth 100000 in
def fB2 (s : St) := !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : (([s2] : List St).flatMap (kidsLU 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10)).all (fun s => !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a1 : (((B2.drop 1).take 2).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a2 : (((B2.drop 3).take 2).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a3 : (((B2.drop 5).take 6).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a4 : (((B2.drop 11).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a5 : (((B2.drop 12).take 3).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a6 : (((B2.drop 15).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a7 : (((B2.drop 16).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a8 : (((B2.drop 17).take 9).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a9 : (((B2.drop 26).take 3).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 1 cB2a0
  apply all_next _ _ 1 2 cB2a1
  apply all_next _ _ 3 2 cB2a2
  apply all_next _ _ 5 6 cB2a3
  apply all_next _ _ 11 1 cB2a4
  apply all_next _ _ 12 3 cB2a5
  apply all_next _ _ 15 1 cB2a6
  apply all_next _ _ 16 1 cB2a7
  apply all_next _ _ 17 9 cB2a8
  apply all_next _ _ 26 3 cB2a9
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 29 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 8 1 [s2] (by decide +kernel) (eqB2.symm ▸ hB2) hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
def v30 : W := ⟨0x82083e800,0xffffffffffffffff00000000,0x888c888c888c888c888c888c888c888c888c,0x777377737773777300000000,0x888c888c888c7773777377737773888c888c,16777216,0,16777216⟩
set_option maxRecDepth 100000 in
def B5 : List St := [⟨257920,0x861821821820820,[v0,w0,w2,w3,w4,w6,w7,w8,w9]⟩,⟨257920,0x861821860820820,[v0,w1,w2,w3,w4,w6,w7,w8,w9]⟩,⟨0xf80f80,0x861821821820820,[v1,w0,w1,w3,w4,w6,w7,w8,w9]⟩,⟨0x3e000f80,0x861821821820820,[v2,w0,w1,w2,w4,w6,w7,w8,w9]⟩,⟨0xf80000f80,0x861821821820820,[v20,w0,w1,w2,w3,w6,w7,w8,w9]⟩,⟨8726286208,0x861821861820820,[v4,w1,w2,w3,w4,w6,w8,w9]⟩,⟨8726286208,0x861821821820820,[v4,w0,w1,w2,w3,w4,w6,w8,w9]⟩,⟨0x820820f80,0x861821861820820,[v5,w1,w2,w3,w4,w6,w7,w8]⟩,⟨0x820820f80,0x861821821820820,[v5,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨0x820820f80,0x820820860820820,[v5,w9,w1,w2,w3,w4,w6,w7,w8]⟩,⟨0xfbe000,0x861821860820820,[v6,w1,w0,w3,w4,w6,w7,w8,w9]⟩,⟨0x3e03e000,0x861821860820820,[v7,w1,w0,w2,w4,w6,w7,w8,w9]⟩,⟨0xf8003e000,0x861821860820820,[v21,w1,w0,w2,w3,w6,w7,w8,w9]⟩,⟨8726503936,0x861821861820820,[v9,w0,w2,w3,w4,w6,w8,w9]⟩,⟨8726503936,0x861821860820820,[v9,w1,w0,w2,w3,w4,w6,w8,w9]⟩,⟨131072,0x820820861820820,[v10,w0,w2,w3,w4,w6,w7,w8]⟩,⟨131072,0x820820860820820,[v10,w1,w0,w2,w3,w4,w6,w7,w8]⟩,⟨0x82083e800,0x820820860820820,[v30,w9,w0,w2,w3,w4,w6,w7,w8]⟩,⟨4378345728,0x861821861820820,[v22,w0,w1,w3,w4,w7,w8,w9]⟩,⟨8740438528,0x861821861820820,[v11,w0,w1,w3,w4,w6,w8,w9]⟩,⟨0x820fa0800,0x861821861820820,[v12,w0,w1,w3,w4,w6,w7,w8]⟩,⟨0x820fa0800,0x820820860820820,[v12,w9,w0,w1,w3,w4,w6,w7,w8]⟩,⟨5336219904,0x861821861820820,[v28,w0,w1,w2,w4,w7,w8,w9]⟩,⟨0x43e410400,0x861821861820820,[v13,w0,w1,w2,w4,w6,w7,w9]⟩,⟨0x83e820800,0x861821861820820,[v14,w0,w1,w2,w4,w6,w7,w8]⟩,⟨0x83e820800,0x820820860820820,[v14,w9,w0,w1,w2,w4,w6,w7,w8]⟩,⟨0xf88208200,0x861821861820820,[v29,w0,w1,w2,w3,w6,w8,w9]⟩,⟨0xf90410400,0x861821861820820,[v23,w0,w1,w2,w3,w6,w7,w9]⟩,⟨0xfa0820800,0x861821861820820,[v24,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0xfa0820800,0x820820860820820,[v24,w9,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0x924924900,0x820820860820820,[v17,w9,w0,w1,w2,w3,w4,w7,w8]⟩,⟨0xa28a28a00,0x820820860820820,[v18,w9,w0,w1,w2,w3,w4,w6,w8]⟩,⟨0xc30c30c00,0x820820860820820,[v19,w9,w0,w1,w2,w3,w4,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB5 : ([s5] : List St).flatMap (kidsLB 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10) = B5 := rfl
set_option maxRecDepth 100000 in
def fB5 (s : St) := !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : (([s5] : List St).flatMap (kidsLU 0xfbefbef80 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10)).all (fun s => !noptF 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 13).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a1 : (((B5.drop 13).take 5).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a2 : (((B5.drop 18).take 4).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a3 : (((B5.drop 22).take 11).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 13 cB5a0
  apply all_next _ _ 13 5 cB5a1
  apply all_next _ _ 18 4 cB5a2
  apply all_next _ _ 22 11 cB5a3
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 33 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 0xfbefbef80 4433595008 0xeb6b8a500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820 8 1 [s5] (by decide +kernel) (eqB5.symm ▸ hB5) hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end N3
theorem g36 : SubRefute 67628691328 11 1 := N3.job.cert N3.valid (bc g24 (bc g3 (bc g14 (bc g25 (bc g8 (bc g29 (bc g33 (bc g34 (bc g12 (bc g35 ball_nil)))))))))) N3.result
def j12 : Job := ⟨954207800,0x8400a38,815793152,0x7ffffffff,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g37 : SubRefute 954207800 6 1 := j12.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g38 : SubRefute 14176800781 6 1 := Sym605.transfer [(0,1),(1,4),(2,5),(3,5),(4,5),(9,14),(10,15),(11,12),(12,14),(13,15),(21,26),(22,27),(23,24),(24,26),(25,27),(27,32),(28,33),(29,30),(30,32),(31,33)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
set_option maxRecDepth 100000 in
theorem g39 : SubRefute 14176748365 6 1 := Sym605.transfer [(0,1),(1,4),(2,5),(4,5),(6,7),(7,10),(8,11),(10,11),(21,33),(22,32),(23,30),(24,33),(25,32),(26,30),(28,30),(29,33),(30,32),(31,32),(32,33)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j13 : Job := ⟨0x9800269a6,4295116966,0x880002100,0xffffffff,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g40 : SubRefute 0x9800269a6 6 1 := j13.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g41 : SubRefute 13958697805 6 1 := Sym605.transfer [(0,1),(1,3),(3,4),(4,5),(6,7),(7,9),(9,10),(10,11),(12,13),(13,15),(15,16),(16,17),(30,31),(31,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
set_option maxRecDepth 100000 in
theorem g42 : SubRefute 218157901 6 1 := Sym605.transfer [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7),(7,14),(8,15),(9,10),(10,11),(11,12),(12,13),(13,15),(14,15),(15,16),(16,17),(24,25),(25,28),(26,29),(27,30),(28,31),(29,32),(30,33),(31,32),(32,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
def j14 : Job := ⟨0x34d00d34d,4429206093,9747595520,0x3fffffffffffff,545392672,562436192,8,[(0x34d00d340,8),(0x34d00d00d,7),(0x34d00034d,7),(0x34000d34d,7),(0xd00d34d,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g43 : SubRefute 0x34d00d34d 8 1 := j14.cert (by decide +kernel) (bc g0 (bc g38 (bc g39 (bc g41 (bc g42 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g44 : SubRefute 47983020844 8 1 := Sym605.transfer [(0,5),(1,5),(4,5),(6,11),(7,11),(10,11),(12,17),(13,17),(16,17),(24,29),(25,29),(28,29),(30,35),(31,35),(34,35)] (B := 14176801613) (by decide +kernel) (by decide +kernel) (by decide +kernel) g43
set_option maxRecDepth 100000 in
theorem g45 : SubRefute 954437176 8 1 := Sym605.transfer [(0,5),(1,5),(2,4),(4,5),(6,11),(7,11),(8,10),(10,11),(12,17),(13,17),(14,16),(16,17),(21,24),(22,25),(23,26),(24,29),(25,30),(26,28),(28,31),(29,32),(30,31),(31,33),(32,33)] (B := 14176801613) (by decide +kernel) (by decide +kernel) (by decide +kernel) g43
set_option maxRecDepth 100000 in
theorem g46 : SubRefute 13315250 6 1 := Sym605.transfer [(2,4),(3,4),(8,10),(9,10),(14,16),(15,16),(19,20),(20,21),(21,24),(22,25),(23,26),(24,27),(25,28),(26,29),(27,30),(28,31),(29,32),(30,33),(31,33),(32,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
def j15 : Job := ⟨0xd00d34d34,4299376692,0xc00900500,0x3fffffffffffff,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g47 : SubRefute 0xd00d34d34 6 1 := j15.cert (by decide +kernel) ball_nil (by decide +kernel)
def j16 : Job := ⟨0xd80db6db6,4299376822,0xc80982500,0x7ffffffffffffffffffffffff,8521760,9054368,9,[(0xd80db6d80,9),(0x9800269a6,7),(0xcb2cb2,7),(0xd00d34d34,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g48 : SubRefute 0xd80db6db6 9 1 := j16.cert (by decide +kernel) (bc g3 (bc g40 (bc g46 (bc g47 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g49 : SubRefute 64440487740 9 1 := Sym605.transfer [(1,3),(7,9),(13,15),(19,21),(31,33)] (B := 57996438966) (by decide +kernel) (by decide +kernel) (by decide +kernel) g48
def j17 : Job := ⟨0xf3cf00f3c,4433381948,0xe34b00500,0x7ffffffffffffffffffffffff,32,32,8,[(0xf3cf00f00,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g50 : SubRefute 0xf3cf00f3c 8 1 := j17.cert (by decide +kernel) (bc g9 ball_nil) (by decide +kernel)
def j18 : Job := ⟨0x34d34d00d,4429467661,9750740992,0xffffffffffffff,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g51 : SubRefute 0x34d34d00d 7 1 := j18.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g52 : SubRefute 30541987868 7 1 := Sym605.transfer [(0,4),(1,4),(12,16),(13,16),(18,22),(19,22),(24,28),(25,28),(30,34),(31,34)] (B := 14180208653) (by decide +kernel) (by decide +kernel) (by decide +kernel) g51
set_option maxRecDepth 100000 in
theorem g53 : SubRefute 15267267470 6 1 := Sym605.transfer [(1,4),(2,5),(4,5),(7,10),(8,11),(10,11),(21,33),(22,32),(23,31),(24,33),(25,32),(26,31),(28,31),(29,32),(30,33)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j19 : Job := ⟨0xbae02ebae,4429335214,0xaa600a100,0x7ffffffffffffffffffffffff,8521760,9054240,9,[(0xb2c02cb2c,9),(0xbae02eb80,9),(0x38e00038e,7),(0x9800269a6,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g54 : SubRefute 0xbae02ebae 9 1 := j19.cert (by decide +kernel) (bc g44 (bc g14 (bc g53 (bc g40 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g55 : SubRefute 65431392060 9 1 := Sym605.transfer [(1,4),(2,3),(7,16),(8,15),(9,14),(10,16),(11,17),(13,16),(25,34),(26,33),(27,32),(28,34),(29,35),(31,34)] (B := 50164067246) (by decide +kernel) (by decide +kernel) (by decide +kernel) g54
set_option maxRecDepth 100000 in
theorem g56 : SubRefute 1022611260 9 1 := Sym605.transfer [(1,2),(2,3),(3,4),(7,14),(8,15),(9,16),(10,14),(11,17),(13,15),(14,16),(15,16),(20,24),(21,25),(22,30),(23,31),(24,32),(25,32),(26,32),(27,30),(28,33),(29,31),(30,34),(31,32),(32,34),(34,35)] (B := 50164067246) (by decide +kernel) (by decide +kernel) (by decide +kernel) g54
set_option maxRecDepth 100000 in
theorem g57 : SubRefute 47982840620 6 1 := Sym605.transfer [(2,4),(8,10),(21,33),(22,32),(23,35),(24,33),(25,32),(26,35),(28,35),(30,33),(31,32),(32,35),(34,35)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
set_option maxRecDepth 100000 in
theorem g58 : SubRefute 954433592 6 1 := Sym605.transfer [(3,4),(9,16),(10,15),(11,17),(12,16),(13,15),(14,17),(15,16),(21,28),(22,27),(23,29)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
namespace N4
def job : Job := ⟨0xf3cf3cf3c,4433594940,0xe34b08500,0xffffffffffffffffffffffffffffffffffff,0x820820820820820820,0x9249248618e28628a0,11,[(0xf3cf3cf00,11),(0xb2c02cb2c,9),(954437176,9),(0xf00f3cf3c,10),(0xf3cf00f3c,9),(0x71c71c01c,8),(0xf3c03cf3c,10),(0x3cf3cf3c,10),(0xd00d34d34,7),(954207800,7),(0xb2c000b2c,7),(954433592,7)]⟩
def w0 : W := ⟨60,0xffffffffffff,0,0xffffffffffff,0xffffffffffff,1,0,1⟩
def w1 : W := ⟨3840,0xffffff000000000000,0x3003003003003003003003003003003003,0xffcffc000000000000,0x3003003003003003ffcffc003003003003,0x40000000040000000,0,0x40000000040000000⟩
def w2 : W := ⟨245760,0xfffffffff000000000000000000,0x4004004004004004004004004004004004,0xffbffbffb000000000000000000,0x4004004ffbffbffb004004004004004004,0x1040000001000000,0,0x1040000001000000⟩
def w3 : W := ⟨0xf00000,0xfff000000000000000000000000000,0x38038038038038038038038038038038038,0xfc7000000000000000000000000000,0x38038fc7038038038038038038038038038,0x1000001000000040,0,0x1000001000000040⟩
def w4 : W := ⟨0x3c000000,0xfff000000000000000000000000000000,0x1c01c01c01c01c01c01c01c01c01c01c01c0,0xe3f000000000000000000000000000000,0x1c0e3f1c01c01c01c01c01c01c01c01c01c0,0x1000000040000,0,0x1000000040000⟩
def w5 : W := ⟨0xf00000000,0xfff000000000000000000000000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e00,0x1ff000000000000000000000000000000000,0x1ffe00e00e00e00e00e00e00e00e00e00e00,0x40040040000001000,0,0x40040040000001000⟩
def w6 : W := ⟨4363141380,0xfff000000000000fff000000000000000fff,0x49049049049049049049049049049049049,0xfb6000000000000fb6000000000000000fb6,0xfb6049049049049fb6049049049049049fb6,0x40040000000001000,0,0x40040000000001000⟩
def w7 : W := ⟨8726282760,0xfff000000000000000fff000000fff000,0x214214214214214214214214214214214214,0xdeb000000000000000deb000000deb000,0x214deb214214214214214deb214214deb214,0x1000000000000,0,0x1000000000000⟩
def w8 : W := ⟨0x410410410,0xfff000fff000000000000fff000000,0x482482482482482482482482482482482482,0xb7d000b7d000000000000b7d000000,0x482482b7d482b7d482482482482b7d482482,0x1000000000000040,0,0x1000000000000040⟩
def w9 : W := ⟨0x820820820,0xfff000000fff000fff000000000,0x920920920920920920920920920920920920,0x6df0000006df0006df000000000,0x9209209206df9209206df9206df920920920,0x40000000,0,0x40000000⟩
def s0 : St := ⟨0,0x8618628208a1820820,[w1,w2,w3,w4,w5,w6,w7,w8]⟩
def s1 : St := ⟨0,0x862862820861820860,[w1,w2,w3,w4,w5,w6,w7,w9]⟩
def s2 : St := ⟨0,0x861863820861820820,[w1,w2,w3,w4,w5,w6,w8,w9]⟩
def s3 : St := ⟨0,0x8a18a2820861821820,[w1,w2,w3,w4,w5,w7,w8,w9]⟩
def s4 : St := ⟨0,0x861862820861820820,[w1,w2,w3,w4,w5,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
def v0 : W := ⟨249600,0xfffffffffffffff000000000000,0x7007007007007007007007007007007007,0xff8ff8ff8ff8ff8000000000000,0x7007007ff8ff8ff8ff8ff8007007007007,0,0,0⟩
def v1 : W := ⟨0xf00f00,0xfff000000000ffffff000000000000,0x3b03b03b03b03b03b03b03b03b03b03b03b,0xfc4000000000fc4fc4000000000000,0x3b03bfc403b03b03bfc4fc403b03b03b03b,0,0,0⟩
def v2 : W := ⟨0x3c000f00,0xfff000000000000ffffff000000000000,0x1c31c31c31c31c31c31c31c31c31c31c31c3,0xe3c000000000000e3ce3c000000000000,0x1c3e3c1c31c31c31c3e3ce3c1c31c31c31c3,0,0,0⟩
def v3 : W := ⟨0xf00000f00,0xfff000000000000000ffffff000000000000,0xe03e03e03e03e03e03e03e03e03e03e03e03,0x1fc0000000000000001fc1fc000000000000,0x1fce03e03e03e03e031fc1fce03e03e03e03,0x40000000000000000,0,0x40000000000000000⟩
def v4 : W := ⟨4363144964,0xfff000000000000fffffffff000000000fff,0x4b04b04b04b04b04b04b04b04b04b04b04b,0xfb4000000000000fb4fb4fb4000000000fb4,0xfb404b04b04b04bfb4fb4fb404b04b04bfb4,0x40000000000000000,0,0x40000000000000000⟩
def v5 : W := ⟨8726286088,0xfff000000000000ffffff000000fff000,0x217217217217217217217217217217217217,0xde8000000000000de8de8000000de8000,0x217de8217217217217de8de8217217de8217,0,0,0⟩
def v6 : W := ⟨0x410410f10,0xfff000fff000ffffff000fff000000,0x483483483483483483483483483483483483,0xb7c000b7c000b7cb7c000b7c000000,0x483483b7c483b7c483b7cb7c483b7c483483,0,0,0⟩
def v7 : W := ⟨0x820820f20,0xfff000000fffffffff000000000,0x923923923923923923923923923923923923,0x6dc0000006dc6dc6dc000000000,0x9239239236dc9239236dc6dc6dc923923923,0x40000000,0,0x40000000⟩
def v8 : W := ⟨0xf3c000,0xffffffffffff000000000000000000,0x3c03c03c03c03c03c03c03c03c03c03c03c,0xfc3fc3fc3fc3000000000000000000,0x3c03cfc3fc3fc3fc303c03c03c03c03c03c,0x1000000000000000,0,0x1000000000000000⟩
def v9 : W := ⟨0x3c03c000,0xfff000fffffffff000000000000000000,0x1c41c41c41c41c41c41c41c41c41c41c41c4,0xe3b000e3be3be3b000000000000000000,0x1c4e3b1c4e3be3be3b1c41c41c41c41c41c4,0,0,0⟩
def v10 : W := ⟨0xf0003c000,0xfff000000fffffffff000000000000000000,0xe04e04e04e04e04e04e04e04e04e04e04e04,0x1fb0000001fb1fb1fb000000000000000000,0x1fbe04e041fb1fb1fbe04e04e04e04e04e04,0x40000000000000,0,0x40000000000000⟩
def v11 : W := ⟨4363370756,0xfff000000fffffffff000000000000000fff,0x4d04d04d04d04d04d04d04d04d04d04d04d,0xfb2000000fb2fb2fb2000000000000000fb2,0xfb204d04dfb2fb2fb204d04d04d04d04dfb2,0x40000000000000,0,0x40000000000000⟩
def v12 : W := ⟨32768,0,0x4004004004004004004004004004004004,0,0x4004004004004004004004004004004004,0x1041000001000000,0,0x1041000001000000⟩
def v13 : W := ⟨8726495752,0xfff000fffffffff000fff000000fff000,0x214214214214214214214214214214214214,0xdeb000debdebdeb000deb000000deb000,0x214deb214debdebdeb214deb214214deb214,0,0,0⟩
def v14 : W := ⟨0x41043c410,0xffffffffffff000000000fff000000,0x486486486486486486486486486486486486,0xb79b79b79b79000000000b79000000,0x486486b79b79b79b79486486486b79486486,0x1000000000000000,0,0x1000000000000000⟩
def v15 : W := ⟨0x82083c820,0xffffffffffff000fff000000000,0x924924924924924924924924924924924924,0x6db6db6db6db0006db000000000,0x9249249246db6db6db6db9246db924924924,0,0,0⟩
def v16 : W := ⟨0x410f10410,0xfff000fff000000000000fff000000,0x4ba4ba4ba4ba4ba4ba4ba4ba4ba4ba4ba4ba,0xb45000b45000000000000b45000000,0x4ba4bab454bab454ba4ba4ba4bab454ba4ba,0x1000000000000040,0,0x1000000000000040⟩
def v17 : W := ⟨9598697992,0xfff000000000000000fff000000fff000,0x3d43d43d43d43d43d43d43d43d43d43d43d4,0xc2b000000000000000c2b000000c2b000,0x3d4c2b3d43d43d43d43d4c2b3d43d4c2b3d4,0x1000000000000,0,0x1000000000000⟩
def v18 : W := ⟨0xf04104104,0xfff000000000000fff000000000000000fff,0xe49e49e49e49e49e49e49e49e49e49e49e49,0x1b60000000000001b60000000000000001b6,0x1b6e49e49e49e491b6e49e49e49e49e491b6,0x40040000000001000,0,0x40040000000001000⟩
def v19 : W := ⟨0x30c30c30c,0xffffff000000000fff000fff000000ffffff,0x25d25d25d25d25d25d25d25d25d25d25d25d,0xda2da2000000000da2000da2000000da2da2,0xda2da225d25d25dda225dda225d25dda2da2,0,0,0⟩
def v20 : W := ⟨0x924924924,0xfff000000fff000ffffff000fff000000fff,0x969969969969969969969969969969969969,0x696000000696000696696000696000000696,0x696969969696969696696969696969969696,0,0,0⟩
def v21 : W := ⟨0x618618618,0xffffff000fff000000fff000ffffff000,0x696696696696696696696696696696696696,0x969969000969000000969000969969000,0x696969969696969696696969696969969696,0,0,0⟩
def v22 : W := ⟨0xa28a28a28,0xfff000fff000000fffffffff000fff000,0xb34b34b34b34b34b34b34b34b34b34b34b34,0x4cb0004cb0000004cb4cb4cb0004cb000,0xb344cbb344cbb34b344cb4cb4cbb344cbb34,0,0,0⟩
def v23 : W := ⟨0xc30c30c30,0xfffffffff000fff000ffffff000000,0xda2da2da2da2da2da2da2da2da2da2da2da2,0x25d25d25d00025d00025d25d000000,0xda2da225d25d25dda225dda225d25dda2da2,0,0,0⟩
set_option maxRecDepth 100000 in
def B4 : List St := [⟨249600,0x821862820821820820,[v0,w1,w3,w4,w5,w6,w7,w8,w9]⟩,⟨249600,0x860822820860820820,[v0,w2,w3,w4,w5,w6,w7,w8,w9]⟩,⟨249600,0x820822820820820820,[v0,w1,w2,w3,w4,w5,w6,w7,w8,w9]⟩,⟨0xf00f00,0x821862820821820820,[v1,w1,w2,w4,w5,w6,w7,w8,w9]⟩,⟨0x3c000f00,0x821862820821820820,[v2,w1,w2,w3,w5,w6,w7,w8,w9]⟩,⟨0xf00000f00,0x821862820821820820,[v3,w1,w2,w3,w4,w6,w7,w8,w9]⟩,⟨4363144964,0x821862820821820820,[v4,w1,w2,w3,w4,w5,w7,w8,w9]⟩,⟨8726286088,0x861862820861820820,[v5,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726286088,0x821862820821820820,[v5,w1,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726286088,0x861861820861820820,[v5,w7,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726286088,0x821861820821820820,[v5,w1,w7,w2,w3,w4,w5,w6,w8,w9]⟩,⟨0x410410f10,0x821862820821820820,[v6,w1,w2,w3,w4,w5,w6,w7,w9]⟩,⟨0x820820f20,0x861862820861820820,[v7,w2,w3,w4,w5,w6,w7,w8]⟩,⟨0x820820f20,0x821862820821820820,[v7,w1,w2,w3,w4,w5,w6,w7,w8]⟩,⟨0x820820f20,0x861862820821820820,[v7,w9,w2,w3,w4,w5,w6,w7,w8]⟩,⟨0xf3c000,0x860822820860820820,[v8,w2,w1,w4,w5,w6,w7,w8,w9]⟩,⟨0x3c03c000,0x860822820860820820,[v9,w2,w1,w3,w5,w6,w7,w8,w9]⟩,⟨0xf0003c000,0x860822820860820820,[v10,w2,w1,w3,w4,w6,w7,w8,w9]⟩,⟨4363370756,0x861862820861820820,[v11,w1,w3,w4,w5,w7,w8,w9]⟩,⟨4363370756,0x860822820860820820,[v11,w2,w1,w3,w4,w5,w7,w8,w9]⟩,⟨32768,0x860821820860820820,[v12,w1,w3,w4,w5,w6,w8,w9]⟩,⟨32768,0x860820820860820820,[v12,w7,w1,w3,w4,w5,w6,w8,w9]⟩,⟨8726495752,0x860822820860820820,[v13,w2,w1,w3,w4,w5,w6,w8,w9]⟩,⟨8726495752,0x860821820860820820,[v13,w2,w7,w1,w3,w4,w5,w6,w8,w9]⟩,⟨0x41043c410,0x861862820861820820,[v14,w1,w3,w4,w5,w6,w7,w9]⟩,⟨0x41043c410,0x860822820860820820,[v14,w2,w1,w3,w4,w5,w6,w7,w9]⟩,⟨0x82083c820,0x861862820861820820,[v15,w1,w3,w4,w5,w6,w7,w8]⟩,⟨0x82083c820,0x860822820860820820,[v15,w2,w1,w3,w4,w5,w6,w7,w8]⟩,⟨0x82083c820,0x861862820821820820,[v15,w9,w1,w3,w4,w5,w6,w7,w8]⟩,⟨0x82083c820,0x860822820820820820,[v15,w2,w9,w1,w3,w4,w5,w6,w7,w8]⟩,⟨0x410f10410,0x861862820861820820,[v16,w1,w2,w4,w5,w6,w7,w9]⟩,⟨9598697992,0x861862820861820820,[v17,w1,w2,w3,w5,w6,w8,w9]⟩,⟨9598697992,0x861861820861820820,[v17,w7,w1,w2,w3,w5,w6,w8,w9]⟩,⟨0xf04104104,0x861862820861820820,[v18,w1,w2,w3,w4,w7,w8,w9]⟩,⟨0x30c30c30c,0x861861820861820820,[v19,w7,w1,w2,w3,w4,w5,w8,w9]⟩,⟨0x924924924,0x861862820821820820,[v20,w9,w1,w2,w3,w4,w5,w7,w8]⟩,⟨0x618618618,0x861861820861820820,[v21,w7,w1,w2,w3,w4,w5,w6,w9]⟩,⟨0xa28a28a28,0x861861820861820820,[v22,w7,w1,w2,w3,w4,w5,w6,w8]⟩,⟨0xa28a28a28,0x861862820821820820,[v22,w9,w1,w2,w3,w4,w5,w6,w8]⟩,⟨0xa28a28a28,0x861861820821820820,[v22,w7,w9,w1,w2,w3,w4,w5,w6,w8]⟩,⟨0xc30c30c30,0x861862820821820820,[v23,w9,w1,w2,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB4 : ([s4] : List St).flatMap (kidsLB 0xf3cf3cf3c 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 10) = B4 := rfl
set_option maxRecDepth 100000 in
def fB4 (s : St) := !noptF 0xf3cf3cf3c 4433594940 0xe34b08500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : (([s4] : List St).flatMap (kidsLU 0xf3cf3cf3c 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 10)).all (fun s => !noptF 0xf3cf3cf3c 4433594940 0xe34b08500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 7).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a1 : (((B4.drop 7).take 2).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a2 : (((B4.drop 9).take 6).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a3 : (((B4.drop 15).take 6).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a4 : (((B4.drop 21).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a5 : (((B4.drop 22).take 9).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a6 : (((B4.drop 31).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a7 : (((B4.drop 32).take 9).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 7 cB4a0
  apply all_next _ _ 7 2 cB4a1
  apply all_next _ _ 9 6 cB4a2
  apply all_next _ _ 15 6 cB4a3
  apply all_next _ _ 21 1 cB4a4
  apply all_next _ _ 22 9 cB4a5
  apply all_next _ _ 31 1 cB4a6
  apply all_next _ _ 32 9 cB4a7
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 41 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 0xf3cf3cf3c 4433594940 0xe34b08500 0xffffffffffffffffffffffffffffffffffff 0x820820820820820820 8 1 [s4] (by decide +kernel) (eqB4.symm ▸ hB4) hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end N4
theorem g59 : SubRefute 65447120700 11 1 := N4.job.cert N4.valid (bc g24 (bc g44 (bc g45 (bc g49 (bc g50 (bc g52 (bc g55 (bc g56 (bc g47 (bc g37 (bc g57 (bc g58 ball_nil)))))))))))) N4.result
set_option maxRecDepth 100000 in
theorem g60 : SubRefute 988524218 9 1 := Sym605.transfer [(2,4),(8,10),(14,16),(19,20),(20,24),(21,26),(22,30),(23,31),(24,32),(26,28),(28,33),(30,34),(31,32),(32,34),(34,35)] (B := 50164067246) (by decide +kernel) (by decide +kernel) (by decide +kernel) g54
def j20 : Job := ⟨0x79e01e780,4429267584,0x69600a500,0xfffffffffffffff,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g61 : SubRefute 0x79e01e780 7 1 := j20.cert (by decide +kernel) ball_nil (by decide +kernel)
def j21 : Job := ⟨0x79e79e780,4433461888,0x69638a500,0x7ffffffffffffffffffffff,133152,133152,8,[(0x79e780780,8),(0x78079e780,8),(0x79e01e780,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g62 : SubRefute 0x79e79e780 8 1 := j21.cert (by decide +kernel) (bc g8 (bc g33 (bc g61 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g63 : SubRefute 32723437470 8 1 := Sym605.transfer [(1,5),(7,11),(19,23),(25,29),(31,35)] (B := 65446874940) (by decide +kernel) (by decide +kernel) (by decide +kernel) g50
set_option maxRecDepth 100000 in
theorem g64 : SubRefute 30072227612 7 1 := Sym605.transfer [(0,4),(1,4),(8,11),(9,12),(10,13),(11,17),(12,16),(13,18),(16,19),(17,23),(18,22),(19,24),(22,25),(23,26),(24,25),(25,27),(30,34),(31,34)] (B := 14180208653) (by decide +kernel) (by decide +kernel) (by decide +kernel) g51
set_option maxRecDepth 100000 in
theorem g65 : SubRefute 30534649600 6 1 := Sym605.transfer [(7,16),(8,15),(9,14),(10,16),(13,16),(25,34),(26,33),(27,32),(28,34),(31,34)] (B := 15267324800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g12
def j22 : Job := ⟨0x71c71c700,4433461760,0x614308500,0x3fffffffffffff,133152,133152,7,[(0x71c71c000,7),(0x71c01c700,7),(0x70071c700,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g66 : SubRefute 0x71c71c700 7 1 := j22.cert (by decide +kernel) (bc g5 (bc g65 (bc g32 ball_nil))) (by decide +kernel)
def j23 : Job := ⟨0x71c71c71c,4433461788,0x614308500,0x1ffffffffffffffffffff,133152,133152,8,[(0x71c71c01c,8),(0x70071c71c,8),(0x71c71c700,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g67 : SubRefute 0x71c71c71c 8 1 := j23.cert (by decide +kernel) (bc g52 (bc g64 (bc g66 ball_nil))) (by decide +kernel)
def j24 : Job := ⟨0x79e79e79e,4433461918,0x69638a500,0x7fffffffffffffffffffffffffffffffffff,133152,133152,9,[(0x79e79e780,9),(0x79e78079e,9),(0x71c71c71c,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g68 : SubRefute 0x79e79e79e 9 1 := j24.cert (by decide +kernel) (bc g62 (bc g63 (bc g67 ball_nil))) (by decide +kernel)
def j25 : Job := ⟨0xfbefbefbe,4433595070,0xeb6b8a500,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820,0x8a28a2820,12,[(0xfbefbef80,12),(0xf3cf3cf3c,12),(0xbae02ebae,10),(0xd80db6db6,10),(988524218,10),(0x79e79e79e,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g69 : SubRefute 0xfbefbefbe 12 1 := j25.cert (by decide +kernel) (bc g36 (bc g59 (bc g54 (bc g48 (bc g60 (bc g68 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g70 : SubRefute 425985600 5 1 := Sym605.transfer [(6,7),(7,22),(8,21),(9,21),(10,11),(11,18),(13,18),(14,21),(15,18),(16,21),(17,22),(19,21),(20,22),(24,25),(25,26),(26,29),(27,30),(28,31),(29,32),(30,33),(32,33),(33,34),(34,35)] (B := 40802347392) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
set_option maxRecDepth 100000 in
theorem g71 : SubRefute 419534400 5 1 := Sym605.transfer [(6,7),(7,16),(8,15),(9,15),(10,11),(11,12),(12,13),(14,15),(16,17),(24,25),(25,26),(26,29),(27,30),(28,31),(29,32),(30,33),(32,33),(33,34),(34,35)] (B := 40802347392) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
def j26 : Job := ⟨426088000,0x8451240,287343616,0x7ffffffff,2080,2080,6,[(425985600,6),(419534400,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g72 : SubRefute 426088000 6 1 := j26.cert (by decide +kernel) (bc g70 (bc g71 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g73 : SubRefute 698781696 5 1 := Sym605.transfer [(8,15),(9,12),(10,15),(11,17),(13,15),(14,17),(16,17),(18,19),(19,20),(20,22),(21,25),(22,26),(23,28),(24,30),(25,31),(26,31),(27,31),(28,32),(29,32),(30,33),(31,34),(32,34),(34,35)] (B := 47982840576) (by decide +kernel) (by decide +kernel) (by decide +kernel) g6
set_option maxRecDepth 100000 in
theorem g74 : SubRefute 15179328 6 1 := Sym605.transfer [(1,18),(2,6),(3,18),(4,6),(5,12),(6,18),(7,22),(8,10),(9,18),(10,12),(11,16),(12,22),(13,23),(14,16),(15,22),(16,23),(18,23),(21,24),(22,25),(23,26),(24,27),(25,28),(26,29),(27,30),(28,31),(29,32),(30,33),(31,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
def j27 : Job := ⟨971480640,0x8471a40,832603136,0x7fffffffffffffff,8521760,8792160,8,[(954437120,8),(426088000,7),(698781696,6),(0xe79e40,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g75 : SubRefute 971480640 8 1 := j27.cert (by decide +kernel) (bc g2 (bc g72 (bc g73 (bc g74 ball_nil)))) (by decide +kernel)
namespace N5
def job : Job := ⟨0x75d740740,4433642048,0x655300500,0xfffffffffffffff,32,34,8,[(425985600,6)]⟩
def w0 : W := ⟨1856,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩
def w1 : W := ⟨7602176,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩
def w2 : W := ⟨486539264,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩
def w3 : W := ⟨0x740000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩
def w4 : W := ⟨0x41040040,0x3ff003ff,0x240902409024090,921699183,0x240902436f2436f,0,0,0⟩
def w5 : W := ⟨4363124992,0xffc000000000000,0x94250942509425,0xf68000000000000,0xf68250942509425,1,0,1⟩
def w6 : W := ⟨8726249984,0x3ff00000ffc00,0x421084210842108,0x2f700000bdc00,0x422f742108bdd08,0,0,0⟩
def w7 : W := ⟨0x410400400,0xffc0000000,0x90a4290a4290a42,0x6f40000000,0x90a426f64290a42,0,0,0⟩
def s0 : St := ⟨0,33,[w0,w1,w2,w4,w5,w6]⟩
def s1 : St := ⟨0,32,[w0,w1,w3,w4,w5,w6]⟩
def s2 : St := ⟨0,32,[w0,w2,w3,w4,w5,w6]⟩
def s3 : St := ⟨0,32,[w1,w2,w3,w4,w5,w6]⟩
def s4 : St := ⟨0,32,[w0,w1,w2,w3,w4,w5,w6]⟩
def s5 : St := ⟨0,33,[w0,w1,w2,w4,w5,w7]⟩
def s6 : St := ⟨0,32,[w0,w1,w3,w4,w5,w7]⟩
def s7 : St := ⟨0,32,[w0,w2,w3,w4,w5,w7]⟩
def s8 : St := ⟨0,32,[w1,w2,w3,w4,w5,w7]⟩
def s9 : St := ⟨0,32,[w0,w1,w2,w3,w4,w5,w7]⟩
def s10 : St := ⟨0,34,[w0,w1,w2,w4,w6,w7]⟩
def s11 : St := ⟨0,33,[w0,w1,w3,w4,w6,w7]⟩
def s12 : St := ⟨0,33,[w0,w2,w3,w4,w6,w7]⟩
def s13 : St := ⟨0,33,[w1,w2,w3,w4,w6,w7]⟩
def s14 : St := ⟨0,33,[w0,w1,w2,w3,w4,w6,w7]⟩
def s15 : St := ⟨0,33,[w0,w1,w2,w5,w6,w7]⟩
def s16 : St := ⟨0,32,[w0,w1,w3,w5,w6,w7]⟩
def s17 : St := ⟨0,32,[w0,w2,w3,w5,w6,w7]⟩
def s18 : St := ⟨0,32,[w1,w2,w3,w5,w6,w7]⟩
def s19 : St := ⟨0,32,[w0,w1,w2,w3,w5,w6,w7]⟩
def s20 : St := ⟨0,33,[w0,w1,w2,w4,w5,w6,w7]⟩
def s21 : St := ⟨0,32,[w0,w1,w3,w4,w5,w6,w7]⟩
def s22 : St := ⟨0,32,[w0,w2,w3,w4,w5,w6,w7]⟩
def s23 : St := ⟨0,32,[w1,w2,w3,w4,w5,w6,w7]⟩
def s24 : St := ⟨0,32,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : job.reject s6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : job.reject s7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : job.reject s8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : job.reject s9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : job.reject s10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : job.reject s11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : job.reject s12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : job.reject s13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : job.reject s14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : job.reject s15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : job.reject s16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : job.reject s17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : job.reject s18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : job.reject s19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : job.reject s20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : job.reject s21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : job.reject s22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : job.reject s23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : job.reject s24 = true := by decide +kernel
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 rfl)))))))))))))))))))))))))
end N5
theorem g76 : SubRefute 31632656192 8 1 := N5.job.cert N5.valid (bc g70 ball_nil) N5.result
set_option maxRecDepth 100000 in
theorem g77 : SubRefute 22554170688 6 1 := Sym605.transfer [(3,12),(4,14),(5,16),(6,12),(7,14),(8,16),(9,18),(10,20),(11,22),(12,14),(13,18),(14,22),(15,18),(16,18),(18,19),(19,21),(20,23),(21,30),(22,32),(23,34),(27,32),(28,30),(29,34),(30,32),(31,32),(32,34),(33,34)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j28 : Job := ⟨0xb40b6db40,4295383616,0xa40b08100,0xffffffffffffffff,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g78 : SubRefute 0xb40b6db40 7 1 := j28.cert (by decide +kernel) ball_nil (by decide +kernel)
def j29 : Job := ⟨0xf40f7df40,4299643456,0xe40b08500,0xfffffffffffffffffffffffff,8521760,8792224,9,[(0xf00f3cf00,9),(0x540555540,7),(0xe79e40,7),(0xb40b6db40,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g79 : SubRefute 0xf40f7df40 9 1 := j29.cert (by decide +kernel) (bc g4 (bc g77 (bc g74 (bc g78 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g80 : SubRefute 39738300736 6 1 := Sym605.transfer [(3,12),(4,14),(5,17),(6,12),(7,14),(8,17),(9,12),(10,17),(12,14),(13,14),(14,17),(15,17),(16,17),(18,19),(19,21),(20,22),(21,30),(22,32),(23,35),(27,30),(28,32),(29,35),(31,32),(32,35),(33,35),(34,35)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
set_option maxRecDepth 100000 in
theorem g81 : SubRefute 698784320 6 1 := Sym605.transfer [(3,6),(4,9),(5,11),(7,9),(8,11),(9,12),(10,15),(11,17),(13,17),(14,15),(15,17),(16,17),(18,19),(19,20),(20,22),(21,24),(22,27),(23,29),(24,25),(25,26),(26,28)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
set_option maxRecDepth 100000 in
theorem g82 : SubRefute 49085156160 7 1 := Sym605.transfer [(6,7),(7,10),(8,12),(9,13),(10,14),(11,15),(12,16),(13,17),(14,17),(15,16),(16,17),(18,19),(19,22),(20,21),(24,25),(25,28),(26,33),(27,32),(28,30),(29,35),(30,31),(31,34)] (B := 65447116800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g17
set_option maxRecDepth 100000 in
theorem g83 : SubRefute 49085337600 7 1 := Sym605.transfer [(12,13),(13,16),(18,19),(19,22),(24,25),(25,28),(30,31),(31,34)] (B := 65447116800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g17
def j30 : Job := ⟨0xb6db6db40,4429601344,0xa65b08100,0x7ffffffffffffffffffffffff,0x820820820,0x8618a2861,9,[(0xb2c02cb00,8),(0x34d00d340,8),(0x940965940,7),(698784320,7),(0xb6db40b40,8),(0xb6db6d000,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g84 : SubRefute 0xb6db6db40 9 1 := j30.cert (by decide +kernel) (bc g1 (bc g0 (bc g80 (bc g81 (bc g82 (bc g83 ball_nil)))))) (by decide +kernel)
def j31 : Job := ⟨0x74075d000,4299509760,0x640308000,0xfffffffff,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g85 : SubRefute 0x74075d000 5 1 := j31.cert (by decide +kernel) ball_nil (by decide +kernel)
def j32 : Job := ⟨0x75d740000,4433641472,0x655300000,0xffffffff,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g86 : SubRefute 0x75d740000 5 1 := j32.cert (by decide +kernel) ball_nil (by decide +kernel)
def j33 : Job := ⟨0xf7df7d000,4433858560,0xe75b08000,0xffffffffffffffffffffffff,545392672,579479584,8,[(0xf3cf3c000,8),(0xb6db6d000,8),(0x74075d000,6),(698781696,6),(0x75d740000,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g87 : SubRefute 0xf7df7d000 8 1 := j33.cert (by decide +kernel) (bc g17 (bc g83 (bc g85 (bc g73 (bc g86 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g88 : SubRefute 14913024 5 1 := Sym605.transfer [(7,9),(8,10),(13,15),(14,16),(21,24),(22,25),(23,26),(24,27),(25,28),(26,29),(27,30),(28,31),(29,32),(30,33),(31,33),(32,33),(33,34),(34,35)] (B := 40802347392) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
def j34 : Job := ⟨0xe00038e00,199168,0xe00008400,0xfffff,0,0,4,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g89 : SubRefute 0xe00038e00 4 1 := j34.cert (by decide +kernel) ball_nil (by decide +kernel)
def j35 : Job := ⟨0xe00e38e00,4393472,0xe00a08400,0x7ffffffff,2080,2144,6,[(0xe38e00,6),(0xe00038e00,5)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g90 : SubRefute 0xe00e38e00 6 1 := j35.cert (by decide +kernel) (bc g88 (bc g89 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g91 : SubRefute 27269531200 6 1 := Sym605.transfer [(6,7),(7,8),(8,11),(9,22),(10,21),(11,18),(15,21),(16,22),(17,18),(18,21),(19,22),(20,21),(21,28),(22,27),(23,24),(24,27),(25,28),(26,27),(27,28),(30,31),(31,32),(32,35),(33,34)] (B := 60144455168) (by decide +kernel) (by decide +kernel) (by decide +kernel) g90
namespace N6
def job : Job := ⟨0xe79e79e40,0x8471a40,0xe71a08400,0x7ffffffffffffffffffffffff,133152,141472,9,[(971480640,9),(0xe00e38e00,7),(0x659640640,7)]⟩
def w0 : W := ⟨3648,8589934591,0x10020040080100200400801,8585738238,0x100200400801003ffbff7fe,0,0,0⟩
def w1 : W := ⟨233472,0x3fffffffe00000000,0x20040080100200400801002,0x3feffdffa00000000,0x200400bfeffdffa00801002,4096,0,4096⟩
def w2 : W := ⟨0xe40000,0xfffffc0000000000000000,0xc0180300600c0180300600c,0xfe7fcc0000000000000000,0xcfe7fcc0600c0180300600c,0,0,0⟩
def w3 : W := ⟨956301312,0x7ff0000000000000000000000,0x700e01c0380700e01c038070,0x78f0000000000000000000000,0x78f0e01c0380700e01c038070,64,0,64⟩
def w4 : W := ⟨0xe40000000,0,0x780f01e03c0780f01e03c0780,0,0x780f01e03c0780f01e03c0780,1,0,1⟩
def w5 : W := ⟨0x41041040,0x1ffc00000ffe000007ff,0x901202404809012024048090,0x1dbc00000ede0000076f,0x90121dbc48090ede2404876f,64,0,64⟩
def w6 : W := ⟨8726282752,0x7ff00000000000000003ff800,0x10620c4188310620c41883106,0x6f9000000000000000037c800,0x6f920c4188310620c41b7c906,0,0,0⟩
def w7 : W := ⟨0x410410400,0xffe000007ff00000000000,0x22144288510a2144288510a21,0xbbc000005de00000000000,0x221bbc88510dde44288510a21,0,0,0⟩
def w8 : W := ⟨0x820820800,0x3ff800001ffc00000,0x4488911222444889112224448,0x1db800000edc00000,0x448891121dbc48890ede24448,4096,0,4096⟩
def s0 : St := ⟨0,137248,[w0,w1,w2,w3,w5,w6,w7]⟩
def s1 : St := ⟨0,133152,[w0,w1,w2,w3,w5,w6,w8]⟩
def s2 : St := ⟨0,133152,[w0,w1,w2,w3,w5,w7,w8]⟩
def s3 : St := ⟨0,133216,[w0,w1,w2,w3,w6,w7,w8]⟩
def s4 : St := ⟨0,133152,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end N6
theorem g92 : SubRefute 62174764608 9 1 := N6.job.cert N6.valid (bc g75 (bc g90 (bc g91 ball_nil))) N6.result
namespace N7
def job : Job := ⟨494262080,0x8455240,355501312,0xffffffffffffffff,2080,2210,8,[(425985600,6),(477216768,6)]⟩
def w0 : W := ⟨1856,65535,0x303030303030303,64764,0x30303030303fcfc,64,0,64⟩
def w1 : W := ⟨118784,0xffffff0000,0x404040404040404,0xfbfbfb0000,0x40404fbfbfb0404,1,0,1⟩
def w2 : W := ⟨7602176,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩
def w3 : W := ⟨486539264,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩
def w4 : W := ⟨17043520,0xff0000ff00ff,0x2020202020202020,0xdf0000df00df,0x2020df2020df20df,64,0,64⟩
def w5 : W := ⟨68174080,0xff000000,0x4949494949494949,0xb6000000,0x49494949b6494949,1,0,1⟩
def w6 : W := ⟨0x8208200,0xff0000000000ff00,0x1414141414141414,0xeb0000000000eb00,0xeb1414141414eb14,0,0,0⟩
def w7 : W := ⟨272696320,0xff00ff00000000,0x8282828282828282,0x7d007d00000000,0x827d827d82828282,0,0,0⟩
def s0 : St := ⟨0,2080,[w0,w1,w2,w4,w5,w6]⟩
def s1 : St := ⟨0,2080,[w0,w1,w3,w4,w5,w6]⟩
def s2 : St := ⟨0,2081,[w0,w2,w3,w4,w5,w6]⟩
def s3 : St := ⟨0,2144,[w1,w2,w3,w4,w5,w6]⟩
def s4 : St := ⟨0,2080,[w0,w1,w2,w3,w4,w5,w6]⟩
def s5 : St := ⟨0,2080,[w0,w1,w2,w4,w5,w7]⟩
def s6 : St := ⟨0,2080,[w0,w1,w3,w4,w5,w7]⟩
def s7 : St := ⟨0,2081,[w0,w2,w3,w4,w5,w7]⟩
def s8 : St := ⟨0,2144,[w1,w2,w3,w4,w5,w7]⟩
def s9 : St := ⟨0,2080,[w0,w1,w2,w3,w4,w5,w7]⟩
def s10 : St := ⟨0,2081,[w0,w1,w2,w4,w6,w7]⟩
def s11 : St := ⟨0,2081,[w0,w1,w3,w4,w6,w7]⟩
def s12 : St := ⟨0,2082,[w0,w2,w3,w4,w6,w7]⟩
def s13 : St := ⟨0,2145,[w1,w2,w3,w4,w6,w7]⟩
def s14 : St := ⟨0,2081,[w0,w1,w2,w3,w4,w6,w7]⟩
def s15 : St := ⟨0,2144,[w0,w1,w2,w5,w6,w7]⟩
def s16 : St := ⟨0,2144,[w0,w1,w3,w5,w6,w7]⟩
def s17 : St := ⟨0,2145,[w0,w2,w3,w5,w6,w7]⟩
def s18 : St := ⟨0,2208,[w1,w2,w3,w5,w6,w7]⟩
def s19 : St := ⟨0,2144,[w0,w1,w2,w3,w5,w6,w7]⟩
def s20 : St := ⟨0,2080,[w0,w1,w2,w4,w5,w6,w7]⟩
def s21 : St := ⟨0,2080,[w0,w1,w3,w4,w5,w6,w7]⟩
def s22 : St := ⟨0,2081,[w0,w2,w3,w4,w5,w6,w7]⟩
def s23 : St := ⟨0,2144,[w1,w2,w3,w4,w5,w6,w7]⟩
def s24 : St := ⟨0,2080,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : job.reject s6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : job.reject s7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : job.reject s8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : job.reject s9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : job.reject s10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : job.reject s11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : job.reject s12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : job.reject s13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : job.reject s14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : job.reject s15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : job.reject s16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : job.reject s17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : job.reject s18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : job.reject s19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : job.reject s20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : job.reject s21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : job.reject s22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : job.reject s23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : job.reject s24 = true := by decide +kernel
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 rfl)))))))))))))))))))))))))
end N7
theorem g93 : SubRefute 494262080 8 1 := N7.job.cert N7.valid (bc g70 (bc g21 ball_nil)) N7.result
namespace N8
def job : Job := ⟨0xf7df7df40,4433861184,0xe75b08500,0x3ffffffffffffffffffffffffffffffffffffff,0x20820820820820,0x228628618a28e0,11,[(0xf3cf3cf00,11),(0x34d00d340,8),(971480640,9),(0x75d740740,9),(0xf40f7df40,10),(0xb6db6db40,10),(0xf7df7d000,9),(0xe79e79e40,10),(494262080,9)]⟩
def w0 : W := ⟨3904,0x3ffffffffff,0x3000c003000c003000c003000c003000c003,0x3ffcfff3ffc,0x3000c003000c003000c003000fffcfff3ffc,68719476736,0,68719476736⟩
def w1 : W := ⟨249856,0x3fffffffffffffc0000000000,0x400100040010004001000400100040010004,0x3ffbffefffbffec0000000000,0x400100040013ffbffefffbffec0040010004,262144,0,262144⟩
def w2 : W := ⟨0xf40000,0x3ffffffc000000000000000000000000,0x3800e003800e003800e003800e003800e0038,0x3fc7ff1c000000000000000000000000,0x3800e3fc7ff1c03800e003800e003800e0038,64,0,64⟩
def w3 : W := ⟨0x3d000000,0xfffc0000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c0,0xf0fc0000000000000000000000000000000,0x3c0f0fc3c00f003c00f003c00f003c00f003c0,16777216,0,16777216⟩
def w4 : W := ⟨0xf40000000,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,0x1000000001000,0,0x1000000001000⟩
def w5 : W := ⟨0x41041040,0xfffc0000000000fffc0000003fff,0x44011004401100440110044011004401100440,0xeefc0000000000eefc0000003bbf,0x4401100440eefc4401100440eefc4401103bbf,1,0,1⟩
def w6 : W := ⟨4363141376,0x3fff000000000000000003fff00000000000000,0x8902240890224089022408902240890224089,0x3f76000000000000000003f7600000000000000,0x3f76022408902240890227f7602240890224089,0x40000001000,0,0x40000001000⟩
def w7 : W := ⟨8726282752,0xfffc000000000000000000000000fffc000,0x81420508142050814205081420508142050814,0xdfac000000000000000000000000dfac000,0x814dfac814205081420508142050814dfac814,0,0,0⟩
def w8 : W := ⟨0x410410400,0x3fff0000000fffc00000000000000000,0x110244091024409102440910244091024409102,0x2efd0000000bbf400000000000000000,0x1102440aefd4409102bbf510244091024409102,0x40000040,0,0x40000040⟩
def w9 : W := ⟨0x820820800,0x3fff00000000003fff0000000,0x222088822208882220888222088822208882220,0x1ddf00000000001ddf0000000,0x222088822208881ddf88822208881ddf8882220,0x1000000040040,0,0x1000000040040⟩
def s0 : St := ⟨0,0x21821820821820,[w0,w1,w2,w3,w6,w7,w8,w9]⟩
def s1 : St := ⟨0,0x20821821820820,[w0,w1,w2,w4,w6,w7,w8,w9]⟩
def s2 : St := ⟨0,0x20821820820860,[w0,w1,w3,w4,w6,w7,w8,w9]⟩
def s3 : St := ⟨0,0x20821820860820,[w0,w2,w3,w4,w6,w7,w8,w9]⟩
def s4 : St := ⟨0,0x20822820820820,[w1,w2,w3,w4,w6,w7,w8,w9]⟩
def s5 : St := ⟨0,0x20821820820820,[w0,w1,w2,w3,w4,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
def v0 : W := ⟨253760,0x3ffffffffffffffffffffffff,0x7001c007001c007001c007001c007001c007,0x3ff8ffe3ff8ffe3ff8ffe3ff8,0x7001c007001fff8ffe3ff8ffe3ff8ffe3ff8,0,0,0⟩
def v1 : W := ⟨0xf40f40,0x3ffffffc00000000000003ffffffffff,0x3b00ec03b00ec03b00ec03b00ec03b00ec03b,0x3fc4ff1000000000000003fc4ff13fc4,0x3b00effc4ff1003b00ec03b00effc4ff13fc4,0,0,0⟩
def v2 : W := ⟨0x3d000f40,0xfffc000000000000000000003ffffffffff,0x3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c3,0xf0f0000000000000000000003c3cf0f3c3c,0x3c3f0f03c30f0c3c30f0c3c30f0fc3cf0f3c3c,0,0,0⟩
def v3 : W := ⟨8726286144,0xfffc000000000000000000003ffffffffff,0x817205c817205c817205c817205c817205c817,0xdfa00000000000000000000037e8dfa37e8,0x817dfa0817205c817205c817205f7e8dfa37e8,0,0,0⟩
def v4 : W := ⟨0x820820f40,0x3fff00000000003ffffffffff,0x2223888e223888e223888e223888e223888e223,0x1ddc00000000001ddc7771ddc,0x2223888e223888dddc888e223888dddc7771ddc,0,0,0⟩
def v5 : W := ⟨4363374848,0x3fff00000000003fffffffffffffc0000000000,0x8d023408d023408d023408d023408d023408d,0x3f7200000000003f72fdcbf72fdc80000000000,0x3f72023408d0237f72fdcbf72fdc808d023408d,0,0,0⟩
def v6 : W := ⟨8726499840,0xfffc0000003fffffffffffffc000fffc000,0x81420508142050814205081420508142050814,0xdfac00000037ebdfaf7ebdfac000dfac000,0x814dfac81420537ebdfaf7ebdfac814dfac814,0,0,0⟩
def v7 : W := ⟨8740176384,0xffffffffffc00000000000000000fffc000,0x83c20f083c20f083c20f083c20f083c20f083c,0xdf0f7c3df0c00000000000000000df0c000,0x83cdf0f7c3df0c83c20f083c20f083cdf0c83c,0,0,0⟩
def v8 : W := ⟨0x43d410400,0xfffffff0000000fffc00000000000000000,0x13c24f093c24f093c24f093c24f093c24f093c2,0xb0f6c3d0000000b0f400000000000000000,0x13c2b0f6c3d4f093c2b0f53c24f093c24f093c2,0,0,0⟩
def v9 : W := ⟨0x83d820800,0xfffc0000003fff00000000003fff0000000,0x23e08f823e08f823e08f823e08f823e08f823e0,0x707c0000001c1f00000000001c1f0000000,0x23e0707e3e08f81c1f8f823e08f81c1f8f823e0,0,0,0⟩
def v10 : W := ⟨0x30c30c300,0x3ffffffc00000000000003fff0000000fffc000,0x89d227489d227489d227489d227489d227489d,0x3762dd88000000000000037620000000dd88000,0x3762dd8889d227489d2277762227489ddd8889d,0,0,0⟩
def v11 : W := ⟨0x618618600,0xfffffff0000000fffc0000000000fffc000,0x191664599166459916645991664599166459916,0x9ba66e900000009ba400000000009ba4000,0x19169ba66e964599169ba591664599169ba5916,0,0,0⟩
def v12 : W := ⟨0xa28a28a00,0xfffc0000003fff00000000003ffffffc000,0x2a34a8d2a34a8d2a34a8d2a34a8d2a34a8d2a34,0x572c00000015cb000000000015cb572c000,0x2a34572ea34a8d15cba8d2a34a8d15cb572ea34,0,0,0⟩
set_option maxRecDepth 100000 in
def B0 : List St := [⟨253760,0x21820820821820,[v0,w0,w2,w3,w6,w7,w8,w9]⟩,⟨0xf40f40,0x21820820821820,[v1,w0,w1,w3,w6,w7,w8,w9]⟩,⟨0x3d000f40,0x21820820821820,[v2,w0,w1,w2,w6,w7,w8,w9]⟩,⟨8726286144,0x21820820821820,[v3,w0,w1,w2,w3,w6,w8,w9]⟩,⟨8726286144,0x21820820821820,[v3,w0,w7,w1,w2,w3,w6,w8,w9]⟩,⟨0x820820f40,0x21820820821820,[v4,w0,w1,w2,w3,w6,w7,w8]⟩,⟨4363374848,0x21821820821820,[v5,w0,w2,w3,w7,w8,w9]⟩,⟨8726499840,0x21821820821820,[v6,w7,w0,w2,w3,w6,w8,w9]⟩,⟨8740176384,0x21821820821820,[v7,w7,w0,w1,w3,w6,w8,w9]⟩,⟨0x43d410400,0x21821820821820,[v8,w0,w1,w2,w6,w7,w9]⟩,⟨0x83d820800,0x21821820821820,[v9,w0,w1,w2,w6,w7,w8]⟩,⟨0x30c30c300,0x21821820821820,[v10,w7,w0,w1,w2,w3,w8,w9]⟩,⟨0x618618600,0x21821820821820,[v11,w7,w0,w1,w2,w3,w6,w9]⟩,⟨0xa28a28a00,0x21821820821820,[v12,w7,w0,w1,w2,w3,w6,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB0 : ([s0] : List St).flatMap (kidsLB 0xf7df7df40 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10) = B0 := rfl
set_option maxRecDepth 100000 in
def fB0 (s : St) := !noptF 0xf7df7df40 4433861184 0xe75b08500 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : (([s0] : List St).flatMap (kidsLU 0xf7df7df40 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10)).all (fun s => !noptF 0xf7df7df40 4433861184 0xe75b08500 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 7).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a1 : (((B0.drop 7).take 7).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 7 cB0a0
  apply all_next _ _ 7 7 cB0a1
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 14 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 0xf7df7df40 4433861184 0xe75b08500 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 8 1 [s0] (by decide +kernel) (eqB0.symm ▸ hB0) hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
def v13 : W := ⟨0xf40000f40,0x3fff0000000000000000000000003ffffffffff,0x3c03f00fc03f00fc03f00fc03f00fc03f00fc03,0x3fc00000000000000000000000003fc0ff03fc,0x3fcf00fc03f00fc03f00fc03f00c3fc0ff03fc,0,0,0⟩
def v14 : W := ⟨512,0xfffc000,0,0xfffc000,0xfffc000,68719476736,0,68719476736⟩
def v15 : W := ⟨0x41043d400,0x3fff0003fffffffffffffc0000000000,0x110644191064419106441910644191064419106,0x2ef90002ef9bbe6ef9bbe40000000000,0x1106441aef9441aef9bbe6ef9bbe51064419106,0,0,0⟩
def v16 : W := ⟨0x82083d800,0x3fffffffffffffffff0000000,0x222488922248892224889222488922248892224,0x1ddb776dddb776dddb0000000,0x222488922248891ddb776dddb776dddb8892224,262144,0,262144⟩
def v17 : W := ⟨0x410f50400,0x3ffffffc000fffc00000000000000000,0x113a44e913a44e913a44e913a44e913a44e913a,0x2ec5bb14000bb1400000000000000000,0x113a44eaec5bb1513abb1513a44e913a44e913a,64,0,64⟩
def v18 : W := ⟨5319442688,0x3ffffffc00000000000003fff00000000000000,0x3c90f243c90f243c90f243c90f243c90f243c9,0x3c36f0d800000000000003c3600000000000000,0x3c36f0d83c90f243c90f27c360f243c90f243c9,0,0,0⟩
def v19 : W := ⟨9615475200,0xfffc000000000000000000000000fffc000,0xbd42f50bd42f50bd42f50bd42f50bd42f50bd4,0xd0ac000000000000000000000000d0ac000,0xbd4d0acbd42f50bd42f50bd42f50bd4d0acbd4,0,0,0⟩
def v20 : W := ⟨0xf48208200,0x3ffffffc000000000000000000000000fffc000,0x3c14f053c14f053c14f053c14f053c14f053c14,0x3eb0fac0000000000000000000000000fac000,0x3eb0fafc14f053c14f053c14f053c140fafc14,0,0,0⟩
def v21 : W := ⟨0xf50410400,0x3fff0003fff0000000fffc00000000000000000,0x3d02f40bd02f40bd02f40bd02f40bd02f40bd02,0x2fd00002fd00000000bf400000000000000000,0x2fdf4082fdf40bd020bf7d02f40bd02f40bd02,0,0,0⟩
def v22 : W := ⟨0xf60820800,0x3fff00000000003fff00000000003fff0000000,0x3e20f883e20f883e20f883e20f883e20f883e20,0x1df000000000001df000000000001df0000000,0x1dff883e20f8801dff883e20f8801dff883e20,0x1000000000000,0,0x1000000000000⟩
set_option maxRecDepth 100000 in
def B5 : List St := [⟨253760,0x20820820820820,[v0,w0,w2,w3,w4,w6,w7,w8,w9]⟩,⟨0xf40f40,0x20820820820820,[v1,w0,w1,w3,w4,w6,w7,w8,w9]⟩,⟨0x3d000f40,0x20820820820820,[v2,w0,w1,w2,w4,w6,w7,w8,w9]⟩,⟨0xf40000f40,0x20820820820820,[v13,w0,w1,w2,w3,w6,w7,w8,w9]⟩,⟨512,0x20820820820820,[v14,w7,w1,w2,w3,w4,w6,w8,w9]⟩,⟨8726286144,0x20821820820820,[v3,w1,w2,w3,w4,w6,w8,w9]⟩,⟨8726286144,0x20820820820820,[v3,w0,w1,w2,w3,w4,w6,w8,w9]⟩,⟨8726286144,0x20821820820820,[v3,w7,w1,w2,w3,w4,w6,w8,w9]⟩,⟨0x820820f40,0x20821820820820,[v4,w1,w2,w3,w4,w6,w7,w8]⟩,⟨0x820820f40,0x20820820820820,[v4,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨4363374848,0x20821820820820,[v5,w0,w2,w3,w4,w7,w8,w9]⟩,⟨8726499840,0x20821820820820,[v6,w7,w0,w2,w3,w4,w6,w8,w9]⟩,⟨0x41043d400,0x20821820820820,[v15,w0,w2,w3,w4,w6,w7,w9]⟩,⟨0x82083d800,0x20821820820820,[v16,w0,w2,w3,w4,w6,w7,w8]⟩,⟨8740176384,0x20821820820820,[v7,w7,w0,w1,w3,w4,w6,w8,w9]⟩,⟨0x410f50400,0x20821820820820,[v17,w0,w1,w3,w4,w6,w7,w9]⟩,⟨5319442688,0x20821820820820,[v18,w0,w1,w2,w4,w7,w8,w9]⟩,⟨9615475200,0x20821820820820,[v19,w7,w0,w1,w2,w4,w6,w8,w9]⟩,⟨0x43d410400,0x20821820820820,[v8,w0,w1,w2,w4,w6,w7,w9]⟩,⟨0x83d820800,0x20821820820820,[v9,w0,w1,w2,w4,w6,w7,w8]⟩,⟨0xf48208200,0x20821820820820,[v20,w0,w1,w2,w3,w6,w8,w9]⟩,⟨0xf48208200,0x20821820820820,[v20,w7,w0,w1,w2,w3,w6,w8,w9]⟩,⟨0xf50410400,0x20821820820820,[v21,w0,w1,w2,w3,w6,w7,w9]⟩,⟨0xf60820800,0x20821820820820,[v22,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0x30c30c300,0x20821820820820,[v10,w7,w0,w1,w2,w3,w4,w8,w9]⟩,⟨0x618618600,0x20821820820820,[v11,w7,w0,w1,w2,w3,w4,w6,w9]⟩,⟨0xa28a28a00,0x20821820820820,[v12,w7,w0,w1,w2,w3,w4,w6,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB5 : ([s5] : List St).flatMap (kidsLB 0xf7df7df40 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10) = B5 := rfl
set_option maxRecDepth 100000 in
def fB5 (s : St) := !noptF 0xf7df7df40 4433861184 0xe75b08500 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : (([s5] : List St).flatMap (kidsLU 0xf7df7df40 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10)).all (fun s => !noptF 0xf7df7df40 4433861184 0xe75b08500 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 15).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a1 : (((B5.drop 15).take 12).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 15 cB5a0
  apply all_next _ _ 15 12 cB5a1
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 27 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 0xf7df7df40 4433861184 0xe75b08500 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 8 1 [s5] (by decide +kernel) (eqB5.symm ▸ hB5) hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end N8
theorem g94 : SubRefute 66537905984 11 1 := N8.job.cert N8.valid (bc g24 (bc g0 (bc g75 (bc g76 (bc g79 (bc g84 (bc g87 (bc g92 (bc g93 ball_nil))))))))) N8.result
set_option maxRecDepth 100000 in
theorem g95 : SubRefute 425985625 6 1 := Sym605.transfer [(0,1),(1,4),(2,3),(4,5),(6,7),(7,22),(8,21),(9,21),(10,11),(11,18),(13,18),(14,21),(15,18),(16,21),(17,22),(19,21),(20,22),(24,25),(25,26),(26,29),(27,30),(28,31),(29,32),(30,33),(32,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
set_option maxRecDepth 100000 in
theorem g96 : SubRefute 22554084693 6 1 := Sym605.transfer [(0,1),(1,3),(2,5),(4,5),(6,7),(7,9),(8,11),(9,18),(10,20),(11,22),(18,19),(19,21),(20,23),(21,30),(22,32),(23,34),(27,30),(28,32),(29,34),(31,32),(32,34),(33,34)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j36 : Job := ⟨0x540555555,4299509845,0x440100500,0x3ffffffffffff,2080,2080,7,[(0x540555540,7),(0x540540555,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g97 : SubRefute 0x540555555 7 1 := j36.cert (by decide +kernel) (bc g77 (bc g96 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g98 : SubRefute 698784361 7 1 := Sym605.transfer [(2,3),(4,5),(6,18),(8,21),(9,21),(10,23),(11,23),(12,18),(14,21),(15,21),(16,23),(17,23),(20,21),(22,23),(24,25),(25,26),(26,28),(27,30),(28,31),(29,32),(30,31),(31,33),(32,33),(33,34)] (B := 22554170709) (by decide +kernel) (by decide +kernel) (by decide +kernel) g97
set_option maxRecDepth 100000 in
theorem g99 : SubRefute 419534425 6 1 := Sym605.transfer [(0,1),(1,4),(2,3),(4,5),(6,7),(7,16),(8,15),(9,15),(10,11),(11,12),(12,13),(14,15),(16,17),(24,25),(25,26),(26,29),(27,30),(28,31),(29,32),(30,33),(32,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
def j37 : Job := ⟨971480697,0x8471a79,832603136,0x7ffffffffffffffffffffff,545392672,579217440,9,[(954437176,9),(971480640,9),(425985625,7),(698784361,8),(419534425,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g100 : SubRefute 971480697 9 1 := j37.cert (by decide +kernel) (bc g45 (bc g75 (bc g95 (bc g98 (bc g99 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g101 : SubRefute 7722816 6 1 := Sym605.transfer [(3,12),(4,6),(5,18),(6,12),(7,12),(8,18),(9,16),(11,22),(13,22),(14,22),(15,17),(16,19),(17,23),(18,24),(19,25),(20,26),(21,23),(22,25),(24,27),(25,28),(26,29),(27,28)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
set_option maxRecDepth 100000 in
theorem g102 : SubRefute 7456540 6 1 := Sym605.transfer [(2,5),(3,4),(8,11),(9,16),(10,15),(11,14),(14,17),(15,18),(16,19),(17,23),(18,24),(19,25),(20,26),(21,24),(22,25),(24,27),(25,28),(26,29),(27,28)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j38 : Job := ⟨7722845,4543069,3179776,0x7fffffffffffff,2080,2080,7,[(7722816,7),(7456540,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g103 : SubRefute 7722845 7 1 := j38.cert (by decide +kernel) (bc g101 (bc g102 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g104 : SubRefute 39738300773 7 1 := Sym605.transfer [(4,5),(6,18),(8,20),(10,23),(11,23),(16,17),(22,23),(34,35)] (B := 22554170709) (by decide +kernel) (by decide +kernel) (by decide +kernel) g97
def j39 : Job := ⟨0x74074075d,4299424349,0x640300500,0x7fffffffffffffff,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g105 : SubRefute 0x74074075d 7 1 := j39.cert (by decide +kernel) ball_nil (by decide +kernel)
def j40 : Job := ⟨0xf40f7df7d,4299643517,0xe40b08500,0x3fffffffffffffffffffffffffffffffffffff,545392672,579479584,10,[(0xf40f7df40,10),(0xf00f3cf3c,10),(7722845,8),(0x940965965,8),(0x74074075d,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g106 : SubRefute 0xf40f7df7d 10 1 := j40.cert (by decide +kernel) (bc g79 (bc g49 (bc g103 (bc g104 (bc g105 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g107 : SubRefute 13962052429 6 1 := Sym605.transfer [(0,1),(1,4),(2,5),(3,4),(4,5),(6,7),(7,10),(8,11),(9,10),(10,11),(18,19),(19,22),(20,23),(21,30),(22,32),(23,33),(27,32),(28,33),(29,30),(30,32),(31,33)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j41 : Job := ⟨0x75d74075d,4433642077,0x655300500,0xfffffffffffffffffffffffff,133152,141472,9,[(0x75d740740,9),(0x34034034d,7),(425985625,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g108 : SubRefute 0x75d74075d 9 1 := j41.cert (by decide +kernel) (bc g76 (bc g107 (bc g95 ball_nil))) (by decide +kernel)
def j42 : Job := ⟨0xf7df7df7d,4433861245,0xe75b08500,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820820,0x9248a18a3820,12,[(0xf7df7df40,12),(0xf3cf3cf3c,12),(0x34d00d34d,9),(971480697,10),(0xf40f7df7d,11),(0x75d74075d,10),(0x540555555,8),(0x34d34d00d,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g109 : SubRefute 0xf7df7df7d 12 1 := j42.cert (by decide +kernel) (bc g94 (bc g59 (bc g43 (bc g100 (bc g106 (bc g108 (bc g97 (bc g51 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g110 : SubRefute 59070447040 9 1 := Sym605.transfer [(7,9),(13,15),(19,21),(31,33)] (B := 65514495808) (by decide +kernel) (by decide +kernel) (by decide +kernel) g79
def j43 : Job := ⟨0xfc0ffffc0,4299643584,0xec0b8a500,0x7fffffffffffffffffffffffffffffffffff,133152,133152,10,[(0xf80fbef80,10),(0xf40f7df40,10),(0xdc0df7dc0,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g111 : SubRefute 0xfc0ffffc0 10 1 := j43.cert (by decide +kernel) (bc g34 (bc g79 (bc g110 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g112 : SubRefute 59070447095 10 1 := Sym605.transfer [(1,3),(7,9),(13,15),(19,21),(31,33)] (B := 65514495869) (by decide +kernel) (by decide +kernel) (by decide +kernel) g106
set_option maxRecDepth 100000 in
theorem g113 : SubRefute 5858710 6 1 := Sym605.transfer [(1,3),(2,5),(3,4),(7,9),(8,11),(9,16),(10,13),(11,14),(13,15),(14,17),(15,18),(16,21),(17,23),(18,24),(19,25),(20,26),(21,24),(22,24),(24,27),(25,28),(26,29)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j44 : Job := ⟨7989150,4276894,3712256,0x7fffffffffffffff,133152,133152,7,[(7456540,7),(7989120,7),(5858710,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g114 : SubRefute 7989150 7 1 := j44.cert (by decide +kernel) (bc g102 (bc g31 (bc g113 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g115 : SubRefute 32212379550 7 1 := Sym605.transfer [(2,4),(8,10),(14,16),(19,31),(20,34),(21,33),(22,32),(23,31),(24,34),(25,33),(26,32),(27,31),(28,34),(29,33),(30,32),(32,34)] (B := 7989150) (by decide +kernel) (by decide +kernel) (by decide +kernel) g114
def j45 : Job := ⟨0xf00f3c0,0x80052c0,0x700a100,0xfffffffff,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g116 : SubRefute 0xf00f3c0 6 1 := j45.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g117 : SubRefute 15978240 6 1 := Sym605.transfer [(6,17),(7,14),(8,15),(9,16),(10,17),(11,14),(12,14),(13,15),(14,16),(15,17),(20,24),(21,25),(22,26),(23,27),(24,27),(25,27),(26,27)] (B := 251720640) (by decide +kernel) (by decide +kernel) (by decide +kernel) g116
set_option maxRecDepth 100000 in
theorem g118 : SubRefute 14380416 6 1 := Sym605.transfer [(6,17),(7,14),(8,13),(9,16),(10,17),(11,16),(12,16),(15,17),(19,21),(20,24),(21,25),(22,26),(23,27),(24,27),(25,27),(26,27)] (B := 251720640) (by decide +kernel) (by decide +kernel) (by decide +kernel) g116
def j46 : Job := ⟨0xfbef80,4409984,0xb8a500,0xffffffffffffff,133152,133152,7,[(0xf3cf00,7),(7989120,7),(0xdb6d80,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g119 : SubRefute 0xfbef80 7 1 := j46.cert (by decide +kernel) (bc g117 (bc g31 (bc g118 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g120 : SubRefute 14913080 6 1 := Sym605.transfer [(1,3),(2,4),(7,9),(8,10),(13,15),(14,16),(21,24),(22,25),(23,26),(24,27),(25,28),(26,29),(27,30),(28,31),(29,32),(30,33),(31,33),(32,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
def j47 : Job := ⟨0xf3cf3c,4409916,0xb08500,0xfffffffffffffff,133152,133152,7,[(0xf3cf00,7),(0xe38e38,7),(7456540,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g121 : SubRefute 0xf3cf3c 7 1 := j47.cert (by decide +kernel) (bc g117 (bc g120 (bc g102 ball_nil))) (by decide +kernel)
def j48 : Job := ⟨0xfbefbe,4410046,0xb8a500,0xffffffffffffffffffffffff,133152,133152,8,[(7989150,8),(0xfbef80,8),(0xf3cf3c,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g122 : SubRefute 0xfbefbe 8 1 := j48.cert (by decide +kernel) (bc g114 (bc g119 (bc g121 ball_nil))) (by decide +kernel)
def j49 : Job := ⟨0xf80fbefbe,4299377342,0xe80b8a500,0xfffffffffffffffffffffffffffffffffffffff,545392672,562694176,10,[(0xf80fbef80,10),(0xf00f3cf3c,10),(0xd80db6db6,10),(0x78001e79e,8),(0xfbefbe,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g123 : SubRefute 0xf80fbefbe 10 1 := j49.cert (by decide +kernel) (bc g34 (bc g49 (bc g48 (bc g115 (bc g122 ball_nil))))) (by decide +kernel)
def j50 : Job := ⟨0xfc0ffffff,4299643647,0xec0b8a500,0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff,133152,133152,11,[(0xfc0ffffc0,11),(0xdc0df7df7,11),(0xf80fbefbe,11)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g124 : SubRefute 0xfc0ffffff 11 1 := j50.cert (by decide +kernel) (bc g111 (bc g112 (bc g123 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g125 : SubRefute 31625172800 8 1 := Sym605.transfer [(6,7),(7,16),(8,15),(9,14),(10,11),(11,12),(12,13),(16,17),(24,25),(25,34),(26,33),(27,32),(28,29),(29,30),(30,31),(34,35)] (B := 50164067200) (by decide +kernel) (by decide +kernel) (by decide +kernel) g14
set_option maxRecDepth 100000 in
theorem g126 : SubRefute 16357848000 8 1 := Sym605.transfer [(6,10),(10,11),(12,16),(16,17),(24,28),(28,29),(30,34),(34,35)] (B := 50164067200) (by decide +kernel) (by decide +kernel) (by decide +kernel) g14
def j51 : Job := ⟨0x7df01f7c0,4429271744,0x6d700a500,0xffffffffffffffffffffffff,2080,2080,9,[(0x75d01d740,9),(0x3cf00f3c0,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g127 : SubRefute 0x7df01f7c0 9 1 := j51.cert (by decide +kernel) (bc g125 (bc g126 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g128 : SubRefute 1056698240 9 1 := Sym605.transfer [(6,11),(8,10),(12,17),(14,16),(19,24),(20,30),(21,31),(22,32),(23,33),(24,29),(26,28),(29,34),(30,33),(31,34),(33,34)] (B := 33806219200) (by decide +kernel) (by decide +kernel) (by decide +kernel) g127
set_option maxRecDepth 100000 in
theorem g129 : SubRefute 6124992 6 1 := Sym605.transfer [(3,12),(4,6),(5,18),(6,12),(7,12),(8,18),(9,16),(11,22),(12,16),(13,22),(14,15),(15,17),(16,21),(17,23),(18,24),(19,25),(20,26),(21,22),(23,25),(24,27),(25,28),(26,29),(27,28)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j52 : Job := ⟨528349120,0x84552c0,389588224,0x7ffffffffffffffffffffffff,8521760,9054368,9,[(494262080,9),(443131520,7),(6124992,7),(0xf00f3c0,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g130 : SubRefute 528349120 9 1 := j52.cert (by decide +kernel) (bc g93 (bc g35 (bc g129 (bc g116 ball_nil)))) (by decide +kernel)
def j53 : Job := ⟨0x3df7df40,0x8475a40,900760832,0xfffffffffffffffffffffffff,133152,133152,9,[(494262080,9),(0x3cf3cf00,9),(971480640,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g131 : SubRefute 0x3df7df40 9 1 := j53.cert (by decide +kernel) (bc g93 (bc g16 (bc g75 ball_nil))) (by decide +kernel)
def j54 : Job := ⟨0x3fffffc0,0x8475ac0,934847744,0x7fffffffffffffffffffffffffffffffffff,133152,133152,10,[(0x3efbef80,10),(528349120,10),(0x3df7df40,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g132 : SubRefute 0x3fffffc0 10 1 := j54.cert (by decide +kernel) (bc g128 (bc g130 (bc g131 ball_nil))) (by decide +kernel)
def j55 : Job := ⟨0x3befbec0,0x8471ac0,866690048,0xfffffffffffffffffffffffff,2080,2080,9,[(988524160,9),(971480640,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g133 : SubRefute 0x3befbec0 9 1 := j55.cert (by decide +kernel) (bc g25 (bc g75 ball_nil)) (by decide +kernel)
def j56 : Job := ⟨0x3befbefb,0x8471afb,866690048,0x3fffffffffffffffffffffffffffffffffffff,133152,133152,10,[(0x3befbec0,10),(988524218,10),(971480697,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g134 : SubRefute 0x3befbefb 10 1 := j56.cert (by decide +kernel) (bc g133 (bc g60 (bc g100 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g135 : SubRefute 16357848015 9 1 := Sym605.transfer [(0,4),(4,5),(6,10),(10,11),(12,16),(16,17),(24,28),(28,29),(30,34),(34,35)] (B := 50164067246) (by decide +kernel) (by decide +kernel) (by decide +kernel) g54
set_option maxRecDepth 100000 in
theorem g136 : SubRefute 31625172829 9 1 := Sym605.transfer [(0,1),(1,4),(2,3),(4,5),(6,7),(7,16),(8,15),(9,14),(10,11),(11,12),(12,13),(16,17),(24,25),(25,34),(26,33),(27,32),(28,29),(29,30),(30,31),(34,35)] (B := 50164067246) (by decide +kernel) (by decide +kernel) (by decide +kernel) g54
def j57 : Job := ⟨0x7df01f7df,4429271775,0x6d700a500,0xfffffffffffffffffffffffffffffffffffffff,133152,133152,10,[(0x3cf00f3cf,10),(0x75d01d75d,10),(0x7df01f7c0,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g137 : SubRefute 0x7df01f7df 10 1 := j57.cert (by decide +kernel) (bc g135 (bc g136 (bc g127 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g138 : SubRefute 1056698302 10 1 := Sym605.transfer [(0,5),(2,4),(6,11),(8,10),(12,17),(14,16),(19,24),(20,30),(21,31),(22,32),(23,33),(24,29),(26,28),(29,34),(30,33),(31,34),(33,34)] (B := 33806219231) (by decide +kernel) (by decide +kernel) (by decide +kernel) g137
def j58 : Job := ⟨0x3fffffff,0x8475aff,934847744,0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff,133152,133152,11,[(0x3fffffc0,11),(0x3befbefb,11),(0x3efbefbe,11)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g139 : SubRefute 0x3fffffff 11 1 := j58.cert (by decide +kernel) (bc g132 (bc g134 (bc g138 ball_nil))) (by decide +kernel)
def j59 : Job := ⟨392000960,4542656,387458304,0x7fffffffffffffff,32,32,7,[(6124992,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g140 : SubRefute 392000960 7 1 := j59.cert (by decide +kernel) (bc g129 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g141 : SubRefute 13581504 6 1 := Sym605.transfer [(1,18),(2,6),(3,18),(4,6),(5,12),(6,18),(7,22),(8,10),(9,18),(10,12),(11,16),(13,23),(14,16),(15,18),(19,20),(20,21),(21,24),(22,25),(23,26),(24,27),(25,28),(26,29),(27,30),(28,31),(29,32),(30,33),(31,33),(32,33),(33,34),(34,35)] (B := 40802347430) (by decide +kernel) (by decide +kernel) (by decide +kernel) g40
set_option maxRecDepth 100000 in
theorem g142 : SubRefute 852176000 6 1 := Sym605.transfer [(7,8),(8,9),(13,14),(14,15),(19,20),(20,21),(25,26),(26,27),(27,30),(28,31),(29,32),(30,33),(31,34),(32,35)] (B := 60144455168) (by decide +kernel) (by decide +kernel) (by decide +kernel) g90
def j60 : Job := ⟨869219520,4659392,864560128,0xffffffffffffffff,2080,2080,7,[(0xcf3cc0,7),(852176000,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g143 : SubRefute 869219520 7 1 := j60.cert (by decide +kernel) (bc g141 (bc g142 ball_nil)) (by decide +kernel)
namespace N9
def job : Job := ⟨0xdf7df7dc0,4299643072,0xcf7982500,0x3fffffffffffffffffffffffffffffffffffff,8521760,9050272,10,[(0xdc0df7dc0,10),(392000960,8),(0xd80db6d80,9),(869219520,8)]⟩
def w0 : W := ⟨3520,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,0,0,0⟩
def w1 : W := ⟨225280,0x1ffffffffffffffe00000000000,0x20004000800100020004000800100020004,0x1ffefffdfffbfff600000000000,0x200040009ffefffdfffbfff600100020004,0,0,0⟩
def w2 : W := ⟨0xdc0000,0x7ffffffe00000000000000000000000000,0x1c0038007000e001c0038007000e001c0038,0x7fc7ff8e00000000000000000000000000,0x1c7fc7ff8e00e001c0038007000e001c0038,0,0,0⟩
def w3 : W := ⟨922746880,0,0x3e007c00f801f003e007c00f801f003e007c0,0,0x3e007c00f801f003e007c00f801f003e007c0,4097,0,4097⟩
def w4 : W := ⟨0xdc0000000,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,262208,0,262208⟩
def w5 : W := ⟨0x41041040,0xfffe00000000000fffe00000007fff,0x4200840108021004200840108021004200840,0xef7e00000000000ef7e000000077bf,0x4200840ef7e21004200840ef7e210042077bf,4096,0,4096⟩
def w6 : W := ⟨0x82082080,0x3fff8000,0x846108c21184230846108c21184230846108c,934903808,0x846108c21184230846108c211842337b9908c,0,0,0⟩
def w7 : W := ⟨4363141376,0x3fff8000000000000007fff000000000000000,0x888111022204440888111022204440888111,0x3f770000000000000007eee000000000000000,0x3f77011102220444088feee022204440888111,262144,0,262144⟩
def w8 : W := ⟨0x410410400,0x7fff00000003fff8000000000000000000,0x11012202440488091012202440488091012202,0x5dfd00000002efe8000000000000000000,0x11015dfd4404880aefea202440488091012202,0,0,0⟩
def w9 : W := ⟨0x820820800,0x1fffc00000000001fffc0000000,0x22104420884110822104420884110822104420,0xef7c00000000000ef7c0000000,0x221044208840ef7e21044208840ef7e2104420,64,0,64⟩
def s0 : St := ⟨0,8521824,[w0,w1,w2,w4,w5,w6,w7,w8]⟩
def s1 : St := ⟨0,8521760,[w0,w1,w2,w4,w5,w6,w7,w9]⟩
def s2 : St := ⟨0,8783904,[w0,w1,w2,w4,w5,w6,w8,w9]⟩
def s3 : St := ⟨0,8521760,[w0,w1,w2,w4,w5,w7,w8,w9]⟩
def s4 : St := ⟨0,8525856,[w0,w1,w2,w4,w6,w7,w8,w9]⟩
def s5 : St := ⟨0,8521760,[w0,w1,w2,w4,w5,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
def v0 : W := ⟨228800,0x1ffffffffffffffffffffffffff,0x38007000e001c0038007000e001c0038007,0x1ffe3ffc7ff8fff1ffe3ffc7ff8,0x38007000fffe3ffc7ff8fff1ffe3ffc7ff8,0,0,0⟩
def v1 : W := ⟨0xdc0dc0,0x7ffffffe000000000000001fffffffffff,0x1d803b007600ec01d803b007600ec01d803b,0x7fc4ff88000000000000001ff13fe27fc4,0x1dffc4ff8800ec01d803b0077ff13fe27fc4,0,0,0⟩
def v2 : W := ⟨0x41041dc0,0xfffe00000000000fffffffffffffff,0x42188431086210c42188431086210c4218843,0xef7800000000000ef79def3bde77bc,0x4218843ef78210c4218843ef79def3bde77bc,0,0,0⟩
def v3 : W := ⟨128,0x3fff8000,0,0x3fff8000,0x3fff8000,0,0,0⟩
def v4 : W := ⟨0x82082dc0,0x1fffffffffff,0x847908f211e423c847908f211e423c847908f,0x1bdc37b86f70,0x847908f211e423c847908f211fbdc37b86f70,0,0,0⟩
def v5 : W := ⟨4363144640,0x3fff8000000000000007fff0001fffffffffff,0x8981130226044c08981130226044c0898113,0x3f760000000000000007eec0001fbb3f767eec,0x3f7601130226044c089feec0227fbb3f767eec,0,0,0⟩
def v6 : W := ⟨1024,0,0x10002000400080010002000400080010002,0,0x10002000400080010002000400080010002,0,0,0⟩
def v7 : W := ⟨0x410410dc0,0x7fff00000003fff80000001fffffffffff,0x1101a2034406880d101a2034406880d101a203,0x5dfc00000002efe0000000177f2efe5dfc,0x1101ddfc4406880eefe2203440777f2efe5dfc,0,0,0⟩
def v8 : W := ⟨0x820820dc0,0x1fffc00000000001fffffffffff,0x2211c4238847108e211c4238847108e211c423,0xef7000000000000ef71dee3bdc,0x2211c4238846ef72211c4238846ef71dee3bdc,0,0,0⟩
def v9 : W := ⟨0xdf7000,0x7fffffffffffffffffffffe00000000000,0x1e003c007800f001e003c007800f001e003c,0x7fc3ff87ff0ffe1ffc3ff8600000000000,0x1e7fc3ff87ff0ffe1ffc3ff8600f001e003c,0,0,0⟩
def v10 : W := ⟨0xdc0037000,0x3fff80000001ffffffffffffffe00000000000,0x3c027804f009e013c027804f009e013c027804,0x3fd800000001fec3fd87fb0ff600000000000,0x3fdf804f0081fec3fd87fb0ff7e013c027804,0,0,0⟩
def v11 : W := ⟨0x41077040,0xffffffffffffffffffe00000007fff,0x4220844108821104220844108821104220844,0xef77deefbddf7bbef76000000077bb,0x4220844ef77deefbddf7bbef76211042277bb,0,0,0⟩
def v12 : W := ⟨8192,0,0x20004000800100020004000800100020004,0,0x20004000800100020004000800100020004,0,0,0⟩
def v13 : W := ⟨0x820b7080,0x1ffffffffffffffe0003fff8000,0x846108c21184230846108c21184230846108c,0x1bdcf7b9ef73dee600037b98000,0x846108c2119bdcf7b9ef73dee642337b9908c,0,0,0⟩
def v14 : W := ⟨4363350272,0x3fff80000001ffffffffffffffe00000000000,0x8a8115022a045408a8115022a045408a8115,0x3f7500000001fbabf757eeafdd400000000000,0x3f750115022bfbabf757eeafdd4045408a8115,0,0,0⟩
def v15 : W := ⟨65536,0x3fff8000000000000000000,0,0x3fff8000000000000000000,0x3fff8000000000000000000,0,0,0⟩
def v16 : W := ⟨0x410437400,0x7fff0001ffffffffffffffe00000000000,0x11032206440c88191032206440c88191032206,0x5df9000177e6efcddf9bbf200000000000,0x11035df9440d77e6efcddf9bbf288191032206,0,0,0⟩
def v17 : W := ⟨0x820837800,0x1ffffffffffffffffffc0000000,0x22124424884910922124424884910922124424,0xef6ddedbbdb77b6ef6c0000000,0x221244248848ef6ddedbbdb77b6ef6e2124424,0,0,0⟩
def v18 : W := ⟨0x41dc1040,0x7ffffffe00000000000fffe00000007fff,0x43c087810f021e043c087810f021e043c0878,0x7787ef0e00000000000ef0e00000007787,0x43c7787ef0e21e043c0878ef0e21e043c7787,0,0,0⟩
def v19 : W := ⟨524288,0,0x40008001000200040008001000200040008,0,0x40008001000200040008001000200040008,0,0,0⟩
def v20 : W := ⟨0x82dc2080,0x7ffffffe0000000000000000003fff8000,0x85e10bc217842f085e10bc217842f085e10bc,0x6f43de8600000000000000000037a18000,0x85e6f43de8642f085e10bc217842f37a190bc,0,0,0⟩
def v21 : W := ⟨4376510720,0x3ffffffffffe00000007fff000000000000000,0x9c8139027204e409c8139027204e409c8139,0x3f637ec6fd8c00000007ec6000000000000000,0x3f637ec6fd8c04e409cfec6027204e409c8139,0,0,0⟩
def v22 : W := ⟨4194304,0x7fff000000000000000000000000000000,0,0x7fff000000000000000000000000000000,0x7fff000000000000000000000000000000,0,0,0⟩
def v23 : W := ⟨0x410dd0400,0x7ffffffe0003fff8000000000000000000,0x111d223a447488e911d223a447488e911d223a,0x5dc5bb8a0002ee28000000000000000000,0x111d5dc5bb8a88eaee2a23a447488e911d223a,0,0,0⟩
def v24 : W := ⟨0x820de0800,0x7ffffffffffc00000000001fffc0000000,0x221c4438887110e221c4438887110e221c4438,0x3bc7778eef1c00000000000ef1c0000000,0x221c3bc7778eef1e21c44388870ef1e21c4438,0,0,0⟩
def v25 : W := ⟨0xdc1041040,0x3fff8000fffe00000000000fffe00000007fff,0x3c207840f081e103c207840f081e103c207840,0x3df80000f7e000000000000f7e000000007bf,0x3dff8400f7fe103c2078400f7fe103c2007bf,0,0,0⟩
def v26 : W := ⟨0xdc2082080,0x3fff800000000000000000000000003fff8000,0x3c46788cf119e233c46788cf119e233c46788c,0x3b98000000000000000000000000003b98000,0x3b9f88cf119e233c46788cf119e2303b9f88c,0,0,0⟩
def v27 : W := ⟨0xdd0410400,0x3fffffff00000003fff8000000000000000000,0x3d017a02f405e80bd017a02f405e80bd017a02,0x2fe85fd000000002fe8000000000000000000,0x2fe85fdf405e8082fefa02f405e80bd017a02,0,0,0⟩
def v28 : W := ⟨0xde0820800,0x3fff80000001fffc00000000001fffc0000000,0x3e107c20f841f083e107c20f841f083e107c20,0x1ef800000000f7c000000000000f7c0000000,0x1effc20f8400f7fe107c20f8400f7fe107c20,64,0,64⟩
def v29 : W := ⟨0xc30c30c0,0xfffe00000000000fffe0003fffffff,0xc6618cc31986330c6618cc31986330c6618cc,0xce6600000000000ce660003399e733,0xc6618ccce666330c6618ccce666333399e733,0,0,0⟩
def v30 : W := ⟨0x451451440,0x7ffffffe0003fff8000fffe00000007fff,0x15212a425484a9095212a425484a9095212a42,0x55bdab7a0002ade8000ab7a000000055bd,0x152155bdab7aa90aadeaa42ab7aa90952155bd,0,0,0⟩
def v31 : W := ⟨0x492492480,0x7fff00000003fff800000000003fff8000,0x1947328e651cca39947328e651cca39947328e,0x4d71000000026b88000000000026b88000,0x19474d71651cca3a6b8b28e651cca3a6b8b28e,0,0,0⟩
def v32 : W := ⟨0x8a28a2880,0x1fffc00000000001fffffff8000,0x2a5654aca95952b2a5654aca95952b2a5654ac,0xad4c00000000000ad4d5a98000,0x2a5654aca958ad4ea5654aca958ad4d5a9d4ac,0,0,0⟩
set_option maxRecDepth 100000 in
def B5 : List St := [⟨228800,8521760,[v0,w0,w1,w2,w4,w5,w6,w7,w8,w9]⟩,⟨0xdc0dc0,8521760,[v1,w0,w2,w1,w4,w5,w6,w7,w8,w9]⟩,⟨0x41041dc0,8521760,[v2,w0,w1,w2,w4,w6,w7,w8,w9]⟩,⟨128,8521760,[v3,w0,w1,w2,w4,w5,w7,w8,w9]⟩,⟨128,8521760,[v3,w0,w6,w1,w2,w4,w5,w7,w8,w9]⟩,⟨0x82082dc0,8521760,[v4,w0,w1,w2,w4,w5,w7,w8,w9]⟩,⟨0x82082dc0,8521760,[v4,w0,w6,w1,w2,w4,w5,w7,w8,w9]⟩,⟨4363144640,8521760,[v5,w1,w2,w4,w5,w6,w8,w9]⟩,⟨4363144640,8521760,[v5,w0,w1,w2,w4,w5,w6,w8,w9]⟩,⟨1024,8521760,[v6,w0,w8,w1,w2,w4,w5,w6,w7,w9]⟩,⟨0x410410dc0,8521760,[v7,w1,w2,w4,w5,w6,w7,w9]⟩,⟨0x410410dc0,8521760,[v7,w0,w1,w2,w4,w5,w6,w7,w9]⟩,⟨0x410410dc0,8521760,[v7,w8,w1,w2,w4,w5,w6,w7,w9]⟩,⟨0x410410dc0,8521760,[v7,w0,w8,w1,w2,w4,w5,w6,w7,w9]⟩,⟨0x820820dc0,8521760,[v8,w0,w1,w2,w4,w5,w6,w7,w8]⟩,⟨0xdf7000,8521760,[v9,w1,w0,w4,w5,w6,w7,w8,w9]⟩,⟨0xdf7000,8521760,[v9,w2,w0,w4,w5,w6,w7,w8,w9]⟩,⟨0xdf7000,8521760,[v9,w1,w2,w0,w4,w5,w6,w7,w8,w9]⟩,⟨0xdc0037000,8521760,[v10,w1,w0,w2,w5,w6,w7,w8,w9]⟩,⟨0x41077040,8521760,[v11,w1,w0,w2,w4,w6,w7,w8,w9]⟩,⟨8192,8521760,[v12,w1,w6,w0,w2,w4,w5,w7,w8,w9]⟩,⟨0x820b7080,8521760,[v13,w0,w2,w4,w5,w7,w8,w9]⟩,⟨0x820b7080,8521760,[v13,w1,w0,w2,w4,w5,w7,w8,w9]⟩,⟨0x820b7080,8521760,[v13,w6,w0,w2,w4,w5,w7,w8,w9]⟩,⟨0x820b7080,8521760,[v13,w1,w6,w0,w2,w4,w5,w7,w8,w9]⟩,⟨4363350272,8521760,[v14,w1,w0,w2,w4,w5,w6,w8,w9]⟩,⟨65536,8521760,[v15,w1,w8,w0,w2,w4,w5,w6,w7,w9]⟩,⟨0x410437400,8521760,[v16,w1,w0,w2,w4,w5,w6,w7,w9]⟩,⟨0x410437400,8521760,[v16,w1,w8,w0,w2,w4,w5,w6,w7,w9]⟩,⟨0x820837800,8521760,[v17,w1,w0,w2,w4,w5,w6,w7,w8]⟩,⟨0x41dc1040,8521760,[v18,w2,w0,w1,w4,w6,w7,w8,w9]⟩,⟨524288,8521760,[v19,w2,w6,w0,w1,w4,w5,w7,w8,w9]⟩,⟨0x82dc2080,8521760,[v20,w0,w1,w4,w5,w7,w8,w9]⟩,⟨0x82dc2080,8521760,[v20,w2,w0,w1,w4,w5,w7,w8,w9]⟩,⟨0x82dc2080,8521760,[v20,w6,w0,w1,w4,w5,w7,w8,w9]⟩,⟨0x82dc2080,8521760,[v20,w2,w6,w0,w1,w4,w5,w7,w8,w9]⟩,⟨4376510720,8521760,[v21,w0,w1,w4,w5,w6,w8,w9]⟩,⟨4376510720,8521760,[v21,w2,w0,w1,w4,w5,w6,w8,w9]⟩,⟨4194304,8521760,[v22,w2,w8,w0,w1,w4,w5,w6,w7,w9]⟩,⟨0x410dd0400,8521760,[v23,w2,w0,w1,w4,w5,w6,w7,w9]⟩,⟨0x410dd0400,8521760,[v23,w2,w8,w0,w1,w4,w5,w6,w7,w9]⟩,⟨0x820de0800,8521760,[v24,w0,w1,w4,w5,w6,w7,w8]⟩,⟨0x820de0800,8521760,[v24,w2,w0,w1,w4,w5,w6,w7,w8]⟩,⟨0xdc1041040,8521760,[v25,w0,w1,w2,w6,w7,w8,w9]⟩,⟨0xdc2082080,8521760,[v26,w0,w1,w2,w5,w7,w8,w9]⟩,⟨0xdc2082080,8521760,[v26,w6,w0,w1,w2,w5,w7,w8,w9]⟩,⟨0xdd0410400,8521760,[v27,w0,w1,w2,w5,w6,w7,w9]⟩,⟨0xdd0410400,8521760,[v27,w8,w0,w1,w2,w5,w6,w7,w9]⟩,⟨0xde0820800,8521760,[v28,w0,w1,w2,w5,w6,w7,w8]⟩,⟨0xc30c30c0,8521760,[v29,w6,w0,w1,w2,w4,w7,w8,w9]⟩,⟨0x451451440,8521760,[v30,w8,w0,w1,w2,w4,w6,w7,w9]⟩,⟨0x492492480,8521760,[v31,w6,w8,w0,w1,w2,w4,w5,w7,w9]⟩,⟨0x8a28a2880,8521760,[v32,w6,w0,w1,w2,w4,w5,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB5 : ([s5] : List St).flatMap (kidsLB 0xdf7df7dc0 0x3fffffffffffffffffffffffffffffffffffff 8521760 9) = B5 := rfl
set_option maxRecDepth 100000 in
def fB5 (s : St) := !noptF 0xdf7df7dc0 4299643072 0xcf7982500 0x3fffffffffffffffffffffffffffffffffffff 8521760 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : (([s5] : List St).flatMap (kidsLU 0xdf7df7dc0 0x3fffffffffffffffffffffffffffffffffffff 8521760 9)).all (fun s => !noptF 0xdf7df7dc0 4299643072 0xcf7982500 0x3fffffffffffffffffffffffffffffffffffff 8521760 9 0 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 15).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a1 : (((B5.drop 15).take 22).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a2 : (((B5.drop 37).take 16).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 15 cB5a0
  apply all_next _ _ 15 22 cB5a1
  apply all_next _ _ 37 16 cB5a2
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 53 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 0xdf7df7dc0 4299643072 0xcf7982500 0x3fffffffffffffffffffffffffffffffffffff 8521760 7 1 [s5] (by decide +kernel) (eqB5.symm ▸ hB5) hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end N9
theorem g144 : SubRefute 59993193920 10 1 := N9.job.cert N9.valid (bc g110 (bc g140 (bc g3 (bc g143 ball_nil)))) N9.result
def j61 : Job := ⟨0xdf7df7df7,4299643127,0xcf7982500,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,2080,2080,11,[(0xdf7df7dc0,11),(0xdc0df7df7,11)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g145 : SubRefute 0xdf7df7df7 11 1 := j61.cert (by decide +kernel) (bc g144 (bc g112 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g146 : SubRefute 41886316992 7 1 := Sym605.transfer [(7,9),(13,15),(19,21),(31,33)] (B := 48330365760) (by decide +kernel) (by decide +kernel) (by decide +kernel) g78
set_option maxRecDepth 100000 in
theorem g147 : SubRefute 51266908160 8 1 := Sym605.transfer [(12,16),(18,22),(24,28),(30,34)] (B := 67628687360) (by decide +kernel) (by decide +kernel) (by decide +kernel) g29
def j62 : Job := ⟨0xbefbefbc0,4429601472,0xae7b8a100,0x3fffffffffffffffffffffffffffffffffffff,8521760,8792160,10,[(0xb6db6db40,10),(0x3cf00f3c0,9),(0x9c09e79c0,8),(0xbefbef000,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g148 : SubRefute 0xbefbefbc0 10 1 := j62.cert (by decide +kernel) (bc g84 (bc g126 (bc g146 (bc g147 ball_nil)))) (by decide +kernel)
def j63 : Job := ⟨0xb6db6db6d,4429601389,0xa65b08100,0x7fffffffffffffffffffffffffffffffffff,133152,137312,10,[(0xb6db6db40,10),(0x34d00d34d,9),(0xb2c02cb2c,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g149 : SubRefute 0xb6db6db6d 10 1 := j63.cert (by decide +kernel) (bc g84 (bc g43 (bc g44 ball_nil))) (by decide +kernel)
def j64 : Job := ⟨0xbefbefbef,4429601519,0xae7b8a100,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,133152,137248,11,[(0xbefbefbc0,11),(0xb6db6db6d,11),(0x3cf00f3cf,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g150 : SubRefute 0xbefbefbef 11 1 := j64.cert (by decide +kernel) (bc g148 (bc g149 (bc g135 ball_nil))) (by decide +kernel)
def j65 : Job := ⟨0x75d75d740,4433728064,0x655308500,0x7ffffffffffffffffffffffff,133152,133152,9,[(0x75d740740,9),(0x75d01d740,9),(494262080,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g151 : SubRefute 0x75d75d740 9 1 := j65.cert (by decide +kernel) (bc g76 (bc g125 (bc g93 ball_nil))) (by decide +kernel)
def j66 : Job := ⟨0x7df7df7c0,4433728192,0x6d738a500,0x3fffffffffffffffffffffffffffffffffffff,133152,133152,10,[(0x7df01f7c0,10),(528349120,10),(0x75d75d740,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g152 : SubRefute 0x7df7df7c0 10 1 := j66.cert (by decide +kernel) (bc g127 (bc g130 (bc g151 ball_nil))) (by decide +kernel)
def j67 : Job := ⟨0x75d75d75d,4433728093,0x655308500,0x7fffffffffffffffffffffffffffffffffff,133152,133152,10,[(0x75d74075d,10),(0x75d01d75d,10),(0x75d75d740,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g153 : SubRefute 0x75d75d75d 10 1 := j67.cert (by decide +kernel) (bc g108 (bc g136 (bc g151 ball_nil))) (by decide +kernel)
def j68 : Job := ⟨0x7df7df7df,4433728223,0x6d738a500,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,133152,133152,11,[(0x7df7df7c0,11),(0x7df01f7df,11),(0x75d75d75d,11)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g154 : SubRefute 0x7df7df7df 11 1 := j68.cert (by decide +kernel) (bc g152 (bc g137 (bc g153 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem g155 : SubRefute 477216796 6 1 := Sym605.transfer [(2,5),(3,4),(9,16),(10,15),(11,14),(12,16),(13,15),(15,16),(20,23),(21,28),(22,27),(23,26),(26,29)] (B := 954207800) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j69 : Job := ⟨494262109,0x845525d,355501312,0xffffffffffffffffffffffff,545392672,562702496,9,[(494262080,9),(477216796,7),(425985625,7),(0xd00d34d,7),(7722845,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g156 : SubRefute 494262109 9 1 := j69.cert (by decide +kernel) (bc g93 (bc g155 (bc g95 (bc g42 (bc g103 ball_nil))))) (by decide +kernel)
def j70 : Job := ⟨0x3df7df7d,0x8475a7d,900760832,0x3fffffffffffffffffffffffffffffffffffff,133152,133152,10,[(0x3df7df40,10),(494262109,10),(0x3cf3cf3c,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g157 : SubRefute 0x3df7df7d 10 1 := j70.cert (by decide +kernel) (bc g131 (bc g156 (bc g56 ball_nil))) (by decide +kernel)
def j71 : Job := ⟨528349151,0x84552df,389588224,0x3ffffffffffffffffffffffffffffffffffffff,133152,141344,10,[(528349120,10),(494262109,10),(7989150,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g158 : SubRefute 528349151 10 1 := j71.cert (by decide +kernel) (bc g130 (bc g156 (bc g114 ball_nil))) (by decide +kernel)
def j72 : Job := ⟨0xe79e79e79,0x8471a79,0xe71a08400,0x7fffffffffffffffffffffffffffffffffff,2080,2080,10,[(971480697,10),(0xe79e79e40,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g159 : SubRefute 0xe79e79e79 10 1 := j72.cert (by decide +kernel) (bc g100 (bc g92 ball_nil)) (by decide +kernel)
def j73 : Job := ⟨0xfffffffff,4433861375,0xef7b8a500,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820820820820,0x228a28a28a28a1861861820,13,[(0xfbefbefbe,13),(0xf7df7df7d,13),(0xfc0ffffff,12),(0x3fffffff,12),(0xdf7df7df7,12),(0xbefbefbef,12),(0x7df7df7df,12),(0x7df01f7df,11),(0xf40f7df7d,11),(0xdc0df7df7,11),(0x3df7df7d,11),(0x3befbefb,11),(528349151,11),(0xe79e79e79,11),(0xb6db6db6d,11)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g160 : SubRefute 0xfffffffff 13 1 := j73.cert (by decide +kernel) (bc g69 (bc g109 (bc g124 (bc g139 (bc g145 (bc g150 (bc g154 (bc g137 (bc g106 (bc g112 (bc g157 (bc g134 (bc g158 (bc g159 (bc g149 ball_nil))))))))))))))) (by decide +kernel)
end PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Grid605

open PEqualNP.Outside.V_meta_124748__k14.PorTransfer
open PEqualNP.Outside.V_meta_124748__k14.PorTransfer.Grid605
theorem PEqualNP.Outside.V_meta_124748__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C →
  14 ≤ C.size) := finish_from_certificate g160
