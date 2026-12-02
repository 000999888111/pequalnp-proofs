import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124947__k13
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or,[5,0]⟩,⟨.or,[11,2]⟩,⟨.or,[5,13]⟩,⟨.not,[14]⟩,⟨.or,[3,6]⟩,⟨.or,[12,4]⟩,⟨.or,[15,1]⟩,⟨.or,[9,13]⟩,⟨.or,[16,19]⟩,⟨.or,[7,18]⟩,⟨.and,[10,17]⟩,⟨.and,[20,21]⟩,⟨.or,[22,23]⟩],24⟩
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel
theorem upperNot : PEqualNP.NotBracket.notCount upperCircuit ≤ 1 := by
  decide +kernel
theorem upperSize : upperCircuit.size ≤ 13 := by
  decide +kernel
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel
theorem upperVerified : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C :=
  ⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩
end PEqualNP.Outside.V_meta_124947__k13
namespace PEqualNP.Outside.V_meta_124947__k13.F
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
namespace MatrixChain
def negCuts (ws : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (Nat.land w.hi w.s1) ih) ws
def cols (n f : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (f >>> (i*n)) ||| (cols n f i)
def badRow (n f rev c low : Nat) : Nat → Bool
  | 0 => false
  | i+1 => ((((f >>> (i*n)) &&& low) != 0) &&
      (((rev >>> (i*n)) &&& (c &&& low)) != 0)) || badRow n f rev c low i
def posCells (M t : Nat) := (List.range 36).filter fun b => M.testBit b && t.testBit b
def negCells (M t : Nat) := (List.range 36).filter fun b => M.testBit b && !t.testBit b
def detects (rows n allPairs : Nat) (ws : List W) : Bool :=
  let f := Nat.xor allPairs (ncuts false ws)
  if f == 0 then false else
    let rev := Nat.xor allPairs (negCuts ws)
    badRow n f rev (cols n f rows) (2^n-1) rows
def shape (m : Nat) : Nat × Nat := if Nat.beq m 55616683200 then (6,10) else if Nat.beq m 66588503998 then (10,15) else if Nat.beq m 63366479552 then (9,11) else if Nat.beq m 67628691328 then (10,15) else if Nat.beq m 16510910 then (9,11) else if Nat.beq m 62292471424 then (7,9) else if Nat.beq m 64440487740 then (8,12) else if Nat.beq m 62292471482 then (9,11) else if Nat.beq m 32220243870 then (9,11) else if Nat.beq m 66572251070 then (6,14) else (0,0)
def fit (m t : Nat) : Bool :=
  let d := shape m
  Nat.beq d.1 0 || (Nat.beq d.1 (posCells m t).length && Nat.beq d.2 (negCells m t).length)
def evalFast (rows n allPairs : Nat) (ws : List W) : Bool :=
  st (Nat.xor allPairs (ncuts false ws)) fun f =>
    if f == 0 then false else
      st (Nat.xor allPairs (negCuts ws)) fun r =>
        st (cols n f rows) fun c => st (2^n-1) fun low => badRow n f r c low rows
def block (cell nu k allPairs : Nat) (ws : List W) : Bool :=
  let d := shape cell
  (Nat.beq nu 1 && Nat.ble 6 k && !Nat.beq d.1 0) && evalFast d.1 d.2 allPairs ws
end MatrixChain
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
              if MatrixChain.block cell nu (k2 + 3) m60 ws then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)
theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if MatrixChain.block cell nu (k + 3) m60 ws then false else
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
  by_cases hcut : MatrixChain.block cell nu (k + 3) m60 s.ws = true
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
namespace MatrixChain
private theorem cols_spec (n f k j : Nat) (h : (cols n f k).testBit j = true) :
    ∃ i < k, f.testBit (i*n+j) = true := by
  induction k with
  | zero => simp [cols] at h
  | succ k ih =>
    rw [cols, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · exact ⟨k, by omega, h⟩
    · obtain ⟨i,hi,hf⟩ := ih h
      exact ⟨i,by omega,hf⟩
private theorem row_spec (n f rev c k : Nat) (h : badRow n f rev c (2^n-1) k = true) :
    ∃ i < k, ∃ j < n, ∃ l < n, f.testBit (i*n+l) = true ∧ rev.testBit (i*n+j) = true ∧ c.testBit j = true := by
  induction k with
  | zero => simp [badRow] at h
  | succ k ih =>
    simp only [badRow, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨a,b⟩ | h
    · obtain ⟨l,hl⟩ := Nat.exists_testBit_of_ne_zero a
      obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero b
      simp only [Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at hl hj
      exact ⟨k,by omega,j,hj.2.2,l,hl.2,hl.1,hj.1,hj.2.1⟩
    · obtain ⟨i,hi,tail⟩ := ih h
      exact ⟨i,by omega,tail⟩
private theorem negCuts_bit (ws : List W) (i : Nat) :
    (negCuts ws).testBit i = ws.any (fun w => (w.hi &&& w.s1).testBit i) := by
  induction ws with
  | nil => simp [negCuts]
  | cons w ws ih => change ((w.hi &&& w.s1) ||| negCuts ws).testBit i = _
                    simp [ih]
private theorem packFwd {M : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {ix : Nat} (hi : ix < pairs.length) (h : ((2^pairs.length-1) ^^^ ncuts false ws).testBit ix = true) :
    ∀ w ∈ ws, Chain.ordered pairs[ix].1 pairs[ix].2 w.tt := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi,testBit_ncuts] at h
  intro w hw hbad
  have hit : ws.any (fun v => (wsep false v).testBit ix) = true := by
    apply List.any_eq_true.mpr;refine ⟨w,hw,?_⟩
    change w.s0.testBit ix = true
    simp [WWF_testBit_s0 (hwf w hw),hi,hbad.1,hbad.2]
  rw [hit] at h; contradiction
private theorem packRev {M : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {ix : Nat} (hi : ix < pairs.length) (h : ((2^pairs.length-1) ^^^ negCuts ws).testBit ix = true) :
    ∀ w ∈ ws, Chain.ordered pairs[ix].2 pairs[ix].1 w.tt := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi,negCuts_bit] at h
  intro w hw hbad
  have hit : ws.any (fun v => (v.hi &&& v.s1).testBit ix) = true := by
    apply List.any_eq_true.mpr;refine ⟨w,hw,?_⟩
    simp [WWF_testBit_sA (hwf w hw),hi,hbad.1,hbad.2]
  rw [hit] at h; contradiction
private def cart (ps ns : List Nat) := ps.flatMap (fun p => ns.map (fun n => (p,n)))
private theorem cart_len (ps ns : List Nat) : (cart ps ns).length = ps.length*ns.length := by
  induction ps with
  | nil => simp [cart]
  | cons p ps ih => change ((ns.map (fun n => (p,n))) ++ cart ps ns).length = _
                    simp only [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]; omega
private theorem cart_idx (ps ns : List Nat) (i j : Nat) (hi : i < ps.length) (hj : j < ns.length) :
    (cart ps ns)[i*ns.length+j]? = some (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    change ((ns.map (fun n => (p,n))) ++ cart ps ns)[i*ns.length+j]? = _
    cases i with
    | zero => simp [List.getElem?_append_left, hj]
    | succ i =>
      have hle : (ns.map (fun n => (p,n))).length ≤ (i+1)*ns.length+j := by simp [Nat.succ_mul]; omega
      rw [List.getElem?_append_right hle,List.length_map]
      have hix : (i+1)*ns.length+j-ns.length = i*ns.length+j := by rw [Nat.succ_mul]; omega
      rw [hix]; exact ih i (by simpa using hi)
theorem sound {M t nu ls : Nat} {zs : List Nat} {ws : List W} {pairs lanes : List (Nat × Nat)}
    (he : pairs = mkPairs M t (List.range 36))
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ t.testBit pq.1 = true ∧ M.testBit pq.2 = true ∧ t.testBit pq.2 = false)
    (hnu : nu = 1) (hl : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ detects (posCells M t).length (negCells M t).length (2^pairs.length-1) ws = true := by
  intro bad
  subst nu
  let ps := posCells M t
  let ns := negCells M t
  let n := ns.length
  let f := (2^pairs.length-1) ^^^ ncuts false ws
  let r := (2^pairs.length-1) ^^^ negCuts ws
  change (if f == 0 then false else badRow n f r (cols n f ps.length) (2^n-1) ps.length) = true at bad
  split at bad
  · contradiction
  obtain ⟨i,hi,j,hj,k,hk,hf,hr,hc⟩ := row_spec _ _ _ _ _ bad
  obtain ⟨p,hp',hpbit⟩ := cols_spec _ _ _ _ hc
  have hc2 : pairs = cart ps ns := he
  have lookup (a b : Nat) (ha : a < ps.length) (hb : b < n) :
      ∃ ix : Fin pairs.length, ix.val = a*n+b ∧ pairs[ix.val] = (ps[a],ns[b]) := by
    have eqn := cart_idx ps ns a b ha hb
    rw [← hc2] at eqn
    obtain ⟨hidx,hval⟩ := List.getElem?_eq_some_iff.mp eqn
    exact ⟨⟨_,hidx⟩,rfl,hval⟩
  obtain ⟨u,hu,uv⟩ := lookup p j hp' hj
  obtain ⟨v,hv,vv⟩ := lookup i j hi hj
  obtain ⟨z,hz,zv⟩ := lookup i k hi hk
  rw [← hu] at hpbit
  rw [← hv] at hr
  rw [← hz] at hf
  have oa := packFwd hwf u.isLt hpbit
  have ob := packRev hwf v.isLt hr
  have oc := packFwd hwf z.isLt hf
  have e1 := hp _ (List.getElem_mem (n := u.val) u.isLt)
  have e2 := hp _ (List.getElem_mem (n := z.val) z.isLt)
  rw [uv] at e1 oa
  rw [vv] at ob
  rw [zv] at e2 oc
  have cut := Chain.two_falls_exclude_one_not e1.1 e1.2.2.1 e2.1 e2.2.2.1
    (fun h => h ⟨e1.2.1,e1.2.2.2⟩) (fun h => h ⟨e2.2.1,e2.2.2.2⟩)
    zs.length (ws.map W.tt).toFinset (fun w hw => by
       obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
       exact ⟨oa a ha, ob a ha, oc a ha⟩)
  exact cut (liveTrace_to_build (livePor_to_trace hl))
theorem block_sound {M t nu k ls : Nat} {zs : List Nat} {ws : List W} {pairs lanes : List (Nat × Nat)}
    (he : pairs = mkPairs M t (List.range 36)) (hf : fit M t = true)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ t.testBit pq.1 = true ∧ M.testBit pq.2 = true ∧ t.testBit pq.2 = false)
    (hl : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ block M nu k (2^pairs.length-1) ws = true := by
  intro h
  simp only [block, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨⟨⟨hn,_⟩,hs⟩,bad⟩ := h
  simp only [fit,hs,Bool.false_or,Bool.and_eq_true,Nat.beq_eq] at hf
  rw [hf.1,hf.2] at bad
  simp only [evalFast,st_eq] at bad
  exact sound he hwf hp hn hl bad
end MatrixChain
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hrect : pairs = mkPairs M target (List.range 36)) (hfit : MatrixChain.fit M target = true)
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
        rw [quad_step, if_neg (MatrixChain.block_sound hrect hfit hwf hp hpor)]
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
    exact ⟨Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < (64 : ℕ))), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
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
def TARGET_FULL : ℕ := 17607436889
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def avM (pool : List ℕ) (M : ℕ) : Finset ℕ := (pool.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (pool : List ℕ) (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM pool M)
lemma subRefute_cap_k (pool : List ℕ) {M k nu : ℕ} (h : SubRefute pool M k k) : SubRefute pool M k nu :=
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
def mkInpw (pool : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (pool.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (pool : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  MatrixChain.fit M target && (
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
  pool.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (pool.map (fun x => Nat.land x M)).contains w.tt))
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
theorem prove_submat (pool : List ℕ) {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode pool M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute pool p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true ∨
      ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List ℕ,
        liveTrace (bopM M) (uopM M) target nu zs (l.map W.tt).toFinset → zs.length ≤ K → False) :
    SubRefute pool M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hfit,hchk⟩ := hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM pool p.1) := by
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
  have hinv_l : LaneInv (avM pool) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM pool (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
  rcases hRoots with hRoots | hCut
  · have h1 := noptF_complete (pairs := pairs) rfl hfit ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
    change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
    rw [h1] at h2; exact Bool.noConfusion h2
  · exact hCut l hl_root zs htr' hzs_le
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
lemma hGOAL_eq : enc (allCells.map (fun p => (17607436889 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
def poolFrom (code : ℕ) : List ℕ :=
  (INP_ALL.zipIdx.filter (fun p => code.testBit p.2)).map Prod.fst
def blockedPool (xs : List ℕ) : Prop :=
  ∀ zs : List ℕ, liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 1 zs xs.toFinset →
    zs.length ≤ 12 → False
theorem blockByRestriction (xs : List ℕ) (m k : ℕ)
    (hsub : m &&& CELL_FULL = m) (h0 : TARGET_FULL &&& m ≠ 0) (h1 : TARGET_FULL &&& m ≠ m)
    (hbudget : 12 ≤ k + (xs.toFinset.filter (fun w => isFlatOn m w = true)).card)
    (h : SubRefute xs m k 1) : blockedPool xs := by
  intro zs htr hlen
  have hav : ∀ w ∈ xs.toFinset, inAvailM m (avM xs m) (w &&& m) := by
    intro w hw
    by_cases z : w &&& m = 0
    · exact Or.inl z
    by_cases o : w &&& m = m
    · exact Or.inr (Or.inl o)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩), z, o⟩))
  obtain ⟨j, u, hj, hu, hb⟩ := liveTrace_proj_submat hsub h0 h1 zs xs.toFinset (avM xs m) htr hav
  exact h (build_mono_u (build_mono hb (by omega)) hu)
end CircP
def fullInputs : List W := [⟨63,1152921504606846975,14259265433036616910345136917423040604838882918719757184397197391465119882187238728904212487,1152913808018112504,14259265433036616910345136917423040604838882918719757184397197391465119883340144840333590520,0,0,0⟩,⟨4032,1329227995784915871750885555673497600,114074123464292935282761095339384324838711063349758057475177579131720959057497909831233699896,1329157007283603180442378248527020032,114074123464292935282761095339384324838711063349758057476506665150503249546631780772614242360,0,0,0⟩,⟨258048,1393795245680168161430109488233462313779200,4041483231306378278589250234881044651428620530105714036263434232095256835179925948306565367744,1391158057336530888338268335025866110140416,4041483231306378278589250234881044651428620530105715424784303224988872081607107766576471869376,0,0,0⟩,⟨16515072,1766847064778384329583297500741524719252575732929272975729565678698496000,4171853658122713061769548629554626736958576031076866101949351465388652216959923559542261024768,1763396188313976794493307186952316848928536655990533113483856835258613760,4171853658122713061771308574866476306217979347950029210927955962967704010211161707534079756288,0,0,0⟩,⟨1056964608,2037035976334486084501598623630993831468170892923017734808656552478762341641730504890777600,58405951213717982864773680813764774317420064435076125427290920515441131037438929833591654346752,1981335720736686799743875203049015570365383399570716979505093335090715636485159256256937984,58407876849183121752288666965547241354729327030982343843515122045558833706370258421599277445120,0,0,0⟩,⟨67645734912,2135984998884933747908935437723863705224543470888259104010790971681770371399340786686255903539200,2069239414428865678637696120259094861531453711414125586566878326832771499612122085532961468284928,66747557836552105588758159872110094203173464855251733124594414103995012049345253851511381819392,66749531217036141906277002279451344713257170236369948805276183358991152311471806549728328384512,0,0,0⟩,⟨1090785345,1852671660949994348392806176842967282977338255176391888708021780192666688946175,66880028956779743771493076467547609876867171998201009696875540679511830853138774563911872053312,1794662538119190434083927353298530021136542919035485135743225012114765124698047,66880028956779745508146491755934129651915701752293768992623123574090213631567018600775432503231,0,0,0⟩,⟨2181570690,1532494079365645322701108991626906576823952928564838400,141861357717443291179049382866608281537369235048937515725515031934146059102200213188516894543881,1430713643840191343807631718865407017024609146862829568,141861357717443291179049382866608281537370563982145830462879946088592163009657438453882055364617,0,0,0⟩,⟨4363141380,1606936511763449409653103733994135452213019375043670651699200,283983456288519251924459362522563727245798381099817335582401898334878908967960421599505180401810,1393291308411335843909366574939110848924730954020054672343040,283983456288519251924459362522563728425444486159039613748031314218965154604402954595943873388690,0,0,0⟩,⟨8726282760,1942667039552301275545330189446629495812294087709019448210156173925761943838313676800,534518749946972611039223418161686550672817553981723469312260656502921065297990206066352193798400,1456525532098352960257349223172595135178914531058473036927849252591455924656878387200,534518749947942995063867822806655918929716114756269004286668583128566607629247355971827636896000,0,0,0⟩,⟨17452565520,2135987035918967413502797743944012434413513671760344417583566568867762467463452134484294290636800,1108148627938845657032536354725447727004621758254792558330296482993860745129979695503413084704,2134878887291029575701071093992692268698785634722042314860189165998664822772037483208840025473024,2134878887291030583556376980396097550711062219441995004695142059612561038825752811628889173393952,0,0,0⟩,⟨34905131040,1329226728134315644674405563577139200,1107635294383256338823763929796420497542847558469718647071658183887768000814220954909172533054468,639944249561416364069376189060349952,1107635294383256338823763929796420497542847558469718647071658134549538989331304419255987076615172,0,0,0⟩]
def rootPools : List (List ℕ) := [[63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520], [4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520], [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,34905131040], [4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040], [63,4032,258048,16515072,1056964608,2181570690,4363141380,17452565520,34905131040], [4032,258048,16515072,67645734912,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,16515072,67645734912,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040], [63,4032,16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040], [63,258048,16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040], [4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,17452565520,34905131040], [4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040], [63,4032,258048,16515072,1056964608,1090785345,2181570690,8726282760,17452565520,34905131040], [4032,258048,16515072,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [63,4032,258048,16515072,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [63,4032,258048,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,1090785345,4363141380,8726282760,17452565520,34905131040], [4032,258048,16515072,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [63,4032,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [63,258048,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [4032,258048,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,67645734912,1090785345,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,2181570690,4363141380,8726282760,17452565520,34905131040], [4032,258048,16515072,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [63,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [63,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040], [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]]
def suffixChoices : List (List W) := (fullInputs.drop 6).sublists
def suffixAt (i : ℕ) : List W := suffixChoices[i]?.getD []
def coveredSuffix (s : List W) : Prop :=
  (fullInputs.take 6).sublists.all (fun a =>
    if okRoot ((2 : ℕ) ^ 320 - 1) 0 0 12 (a ++ s) then rootPools.contains ((a ++ s).map W.tt) else true) = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma suffixCount : suffixChoices.length = 64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ94 : coveredSuffix (suffixAt 0) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ95 : coveredSuffix (suffixAt 1) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ106 : coveredSuffix (suffixAt 2) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ117 : coveredSuffix (suffixAt 3) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ128 : coveredSuffix (suffixAt 4) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ139 : coveredSuffix (suffixAt 5) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ150 : coveredSuffix (suffixAt 6) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ155 : coveredSuffix (suffixAt 7) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ156 : coveredSuffix (suffixAt 8) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ157 : coveredSuffix (suffixAt 9) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ96 : coveredSuffix (suffixAt 10) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ97 : coveredSuffix (suffixAt 11) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ98 : coveredSuffix (suffixAt 12) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ99 : coveredSuffix (suffixAt 13) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ100 : coveredSuffix (suffixAt 14) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ101 : coveredSuffix (suffixAt 15) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ102 : coveredSuffix (suffixAt 16) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ103 : coveredSuffix (suffixAt 17) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ104 : coveredSuffix (suffixAt 18) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ105 : coveredSuffix (suffixAt 19) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ107 : coveredSuffix (suffixAt 20) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ108 : coveredSuffix (suffixAt 21) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ109 : coveredSuffix (suffixAt 22) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ110 : coveredSuffix (suffixAt 23) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ111 : coveredSuffix (suffixAt 24) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ112 : coveredSuffix (suffixAt 25) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ113 : coveredSuffix (suffixAt 26) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ114 : coveredSuffix (suffixAt 27) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ115 : coveredSuffix (suffixAt 28) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ116 : coveredSuffix (suffixAt 29) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ118 : coveredSuffix (suffixAt 30) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ119 : coveredSuffix (suffixAt 31) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ120 : coveredSuffix (suffixAt 32) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ121 : coveredSuffix (suffixAt 33) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ122 : coveredSuffix (suffixAt 34) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ123 : coveredSuffix (suffixAt 35) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ124 : coveredSuffix (suffixAt 36) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ125 : coveredSuffix (suffixAt 37) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ126 : coveredSuffix (suffixAt 38) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ127 : coveredSuffix (suffixAt 39) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ129 : coveredSuffix (suffixAt 40) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ130 : coveredSuffix (suffixAt 41) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ131 : coveredSuffix (suffixAt 42) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ132 : coveredSuffix (suffixAt 43) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ133 : coveredSuffix (suffixAt 44) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ134 : coveredSuffix (suffixAt 45) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ135 : coveredSuffix (suffixAt 46) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ136 : coveredSuffix (suffixAt 47) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ137 : coveredSuffix (suffixAt 48) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ138 : coveredSuffix (suffixAt 49) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ140 : coveredSuffix (suffixAt 50) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ141 : coveredSuffix (suffixAt 51) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ142 : coveredSuffix (suffixAt 52) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ143 : coveredSuffix (suffixAt 53) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ144 : coveredSuffix (suffixAt 54) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ145 : coveredSuffix (suffixAt 55) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ146 : coveredSuffix (suffixAt 56) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ147 : coveredSuffix (suffixAt 57) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ148 : coveredSuffix (suffixAt 58) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ149 : coveredSuffix (suffixAt 59) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ151 : coveredSuffix (suffixAt 60) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ152 : coveredSuffix (suffixAt 61) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ153 : coveredSuffix (suffixAt 62) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ154 : coveredSuffix (suffixAt 63) := by
  unfold coveredSuffix
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allSuffixes : ∀ i ∈ List.range 64, coveredSuffix (suffixAt i) :=
  ball_cons xZ94 (ball_cons xZ95 (ball_cons xZ106 (ball_cons xZ117 (ball_cons xZ128 (ball_cons xZ139 (ball_cons xZ150 (ball_cons xZ155 (ball_cons xZ156 (ball_cons xZ157 (ball_cons xZ96 (ball_cons xZ97 (ball_cons xZ98 (ball_cons xZ99 (ball_cons xZ100 (ball_cons xZ101 (ball_cons xZ102 (ball_cons xZ103 (ball_cons xZ104 (ball_cons xZ105 (ball_cons xZ107 (ball_cons xZ108 (ball_cons xZ109 (ball_cons xZ110 (ball_cons xZ111 (ball_cons xZ112 (ball_cons xZ113 (ball_cons xZ114 (ball_cons xZ115 (ball_cons xZ116 (ball_cons xZ118 (ball_cons xZ119 (ball_cons xZ120 (ball_cons xZ121 (ball_cons xZ122 (ball_cons xZ123 (ball_cons xZ124 (ball_cons xZ125 (ball_cons xZ126 (ball_cons xZ127 (ball_cons xZ129 (ball_cons xZ130 (ball_cons xZ131 (ball_cons xZ132 (ball_cons xZ133 (ball_cons xZ134 (ball_cons xZ135 (ball_cons xZ136 (ball_cons xZ137 (ball_cons xZ138 (ball_cons xZ140 (ball_cons xZ141 (ball_cons xZ142 (ball_cons xZ143 (ball_cons xZ144 (ball_cons xZ145 (ball_cons xZ146 (ball_cons xZ147 (ball_cons xZ148 (ball_cons xZ149 (ball_cons xZ151 (ball_cons xZ152 (ball_cons xZ153 (ball_cons xZ154 (ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma fullCoverage (l : List W) (hl : l ∈ fullInputs.sublists.filter (okRoot ((2 : ℕ) ^ 320 - 1) 0 0 12)) :
    l.map W.tt ∈ rootPools := by
  obtain ⟨hlsub, hok⟩ := List.mem_filter.mp hl
  have hsub : List.Sublist l (fullInputs.take 6 ++ fullInputs.drop 6) := by
    simpa only [List.take_append_drop] using List.mem_sublists.mp hlsub
  obtain ⟨left, right, rfl, hleft, hright⟩ := List.sublist_append_iff.mp hsub
  have hr : right ∈ suffixChoices := List.mem_sublists.mpr hright
  obtain ⟨i, hi, hr⟩ := List.mem_iff_getElem.mp hr
  have hri : suffixAt i = right := by
    simp only [suffixAt, List.getElem?_eq_getElem hi, Option.getD_some, hr]
  have hi64 : i < 64 := suffixCount ▸ hi
  have hchecked := allSuffixes i (List.mem_range.mpr hi64)
  rw [hri] at hchecked
  unfold coveredSuffix at hchecked
  have hcase := List.all_eq_true.mp hchecked left (List.mem_sublists.mpr hleft)
  simpa only [hok, ite_true, List.contains_iff_mem] using hcase
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullSpec : checkNode INP_ALL 68719476735 17607436889 51112039846 ((2 : ℕ) ^ 320 - 1) 0 0 12 [] fullInputs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma conditionalFull (h : ∀ x ∈ rootPools, blockedPool x) : SubRefute INP_ALL CELL_FULL 12 1 := by
  apply prove_submat INP_ALL fullSpec ball_nil
  right
  intro l hl zs htrace hbudget
  exact h _ (fullCoverage l hl) zs htrace hbudget
def xZ29 : List W := mkInpw (poolFrom 2031) 886050048 273680384 []
abbrev xZ7 : List St :=
  (xZ29.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, 0 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ88 : checkNode (poolFrom 2031) 886050048 273680384 612369664 0xfffff 0 0 6 [] xZ29 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ23 : xZ7.all
    (fun s => !noptF 886050048 273680384 612369664 0xfffff 0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ82 : SubRefute (poolFrom 2031) 886050048 6 1 :=
  prove_submat (poolFrom 2031) xZ88 (ball_nil) (Or.inl xZ23)
lemma xZ13 : blockedPool (poolFrom 2031) :=
  blockByRestriction (poolFrom 2031) 886050048 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xZ82
def xZ30 : List W := mkInpw (poolFrom 3567) 61069069824 17582524928 []
abbrev xZ8 : List St :=
  (xZ30.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, 0 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ89 : checkNode (poolFrom 3567) 61069069824 17582524928 43486544896 0xfffff 0 0 6 [] xZ30 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ24 : xZ8.all
    (fun s => !noptF 61069069824 17582524928 43486544896 0xfffff 0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ83 : SubRefute (poolFrom 3567) 61069069824 6 1 :=
  prove_submat (poolFrom 3567) xZ89 (ball_nil) (Or.inl xZ24)
lemma xZ16 : blockedPool (poolFrom 3567) :=
  blockByRestriction (poolFrom 3567) 61069069824 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xZ83
def xZ31 : List W := mkInpw (poolFrom 3999) 20401173696 17179877440 []
abbrev xZ9 : List St :=
  (xZ31.sublists.filter (okRoot 0x3ffff 0 0 6)).map (fun l => ⟨0, 0 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ90 : checkNode (poolFrom 3999) 20401173696 17179877440 3221296256 0x3ffff 0 0 6 [] xZ31 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ25 : xZ9.all
    (fun s => !noptF 20401173696 17179877440 3221296256 0x3ffff 0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ84 : SubRefute (poolFrom 3999) 20401173696 6 1 :=
  prove_submat (poolFrom 3999) xZ90 (ball_nil) (Or.inl xZ25)
lemma xZ18 : blockedPool (poolFrom 3999) :=
  blockByRestriction (poolFrom 3999) 20401173696 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xZ84
def xZ32 : List W := mkInpw (poolFrom 4027) 318846144 285220928 []
abbrev xZ10 : List St :=
  (xZ32.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, 0 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ91 : checkNode (poolFrom 4027) 318846144 285220928 33625216 0xfffff 0 0 6 [] xZ32 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ26 : xZ10.all
    (fun s => !noptF 318846144 285220928 33625216 0xfffff 0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ85 : SubRefute (poolFrom 4027) 318846144 6 1 :=
  prove_submat (poolFrom 4027) xZ91 (ball_nil) (Or.inl xZ26)
lemma xZ19 : blockedPool (poolFrom 4027) :=
  blockByRestriction (poolFrom 4027) 318846144 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xZ85
def xZ33 : List W := mkInpw (poolFrom 4031) 903089472 290719808 []
abbrev xZ11 : List St :=
  (xZ33.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => ⟨0, 0 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ92 : checkNode (poolFrom 4031) 903089472 290719808 612369664 0x7ffffffff 0 0 7 [] xZ33 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ27 : xZ11.all
    (fun s => !noptF 903089472 290719808 612369664 0x7ffffffff 0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ86 : SubRefute (poolFrom 4031) 903089472 7 1 :=
  prove_submat (poolFrom 4031) xZ92 (ball_nil) (Or.inl xZ27)
lemma xZ20 : blockedPool (poolFrom 4031) :=
  blockByRestriction (poolFrom 4031) 903089472 7 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xZ86
def xZ34 : List W := mkInpw (poolFrom 4079) 20719940800 17465090112 []
abbrev xZ12 : List St :=
  (xZ34.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => ⟨0, 0 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ93 : checkNode (poolFrom 4079) 20719940800 17465090112 3254850688 0x7ffffffff 0 0 7 [] xZ34 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ28 : xZ12.all
    (fun s => !noptF 20719940800 17465090112 3254850688 0x7ffffffff 0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ87 : SubRefute (poolFrom 4079) 20719940800 7 1 :=
  prove_submat (poolFrom 4079) xZ93 (ball_nil) (Or.inl xZ28)
lemma xZ22 : blockedPool (poolFrom 4079) :=
  blockByRestriction (poolFrom 4079) 20719940800 7 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xZ87
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack
structure Job where
  pool : Nat
  cell : Nat
  target : Nat
  neg : Nat
  pairs : Nat
  guard : Nat
  init : Nat
  budget : Nat
  lanes : List (Nat × Nat)
def Job.inputs (p : Job) := mkInpw (poolFrom p.pool) p.cell p.target p.lanes
def Job.roots (p : Job) : List St :=
  (p.inputs.sublists.filter (okRoot p.pairs p.guard p.init p.budget)).map
    (fun l => ⟨0,p.init - sumC l,l⟩)
def Job.valid (p : Job) := checkNode (poolFrom p.pool) p.cell p.target p.neg p.pairs p.guard p.init p.budget p.lanes p.inputs
def Job.reject (p : Job) (s : St) := !noptF p.cell p.target p.neg p.pairs p.guard p.budget 1 s.ls s.pz s.ws
def Job.clear (p : Job) := p.roots.all p.reject
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Job.cert (p : Job) (hv : p.valid = true)
    (sub : ∀ a ∈ p.lanes, SubRefute (poolFrom p.pool) a.1 (a.2 - 1) 1)
    (hr : p.clear = true) : SubRefute (poolFrom p.pool) p.cell p.budget 1 :=
  prove_submat (poolFrom p.pool) hv sub (Or.inl hr)
end PEqualNP.Outside.V_meta_124947__k13.F.Pack
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.J3519
def job : Job := ⟨3519,63366479552,17186957888,46179521664,633825300114114700748351602687,0,0,9,[]⟩
def w0 : W := ⟨3776,8589934591,928908598115458770026895363,8577345532,928908598115458778591651836,0,0,0⟩
def w1 : W := ⟨241664,17583596109824,18578171962309175400537907260,17068200034304,18578171962309191953341866044,0,0,0⟩
def w2 : W := ⟨15466496,309485009821327476538736640,19816716759796453760573767744,299808878590958664375336960,20106849507157043612785705024,0,0,0⟩
def w3 : W := ⟨63350767616,633515815104293355679626821632,594501502793893612817213032320,39304596247310823728047194112,39594880184221904593680598912,0,0,0⟩
def w4 : W := ⟨2148016256,73750965081415352320,79576503238557634632304036097,64491562039928422400,79576503293789793630745528577,0,0,0⟩
def w5 : W := ⟨17184130048,633825148998387248919704764416,5573451588692752620161372178,628251698738508904767015616512,628251700067323313234487840786,0,0,0⟩
def w6 : W := ⟨34368260096,8585740288,346792543296437940810040935520,3888119808,346792543296437940809231434848,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6]⟩
def s1 : St := ⟨0,0,[w0,w1,w3,w4,w5,w6]⟩
def s2 : St := ⟨0,0,[w0,w2,w3,w4,w5,w6]⟩
def s3 : St := ⟨0,0,[w1,w2,w3,w4,w5,w6]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
def B0 := ([s0] : List St).flatMap (kidsLB 63366479552 633825300114114700748351602687 0 8)
def fB0 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U0 := ([s0] : List St).flatMap (kidsLU 63366479552 633825300114114700748351602687 0 8)
def fU0 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
def B1 := ([s1] : List St).flatMap (kidsLB 63366479552 633825300114114700748351602687 0 8)
def fB1 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U1 := ([s1] : List St).flatMap (kidsLU 63366479552 633825300114114700748351602687 0 8)
def fU1 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
def B2 := ([s2] : List St).flatMap (kidsLB 63366479552 633825300114114700748351602687 0 8)
def fB2 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U2 := ([s2] : List St).flatMap (kidsLU 63366479552 633825300114114700748351602687 0 8)
def fU2 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
def B3 := ([s3] : List St).flatMap (kidsLB 63366479552 633825300114114700748351602687 0 8)
def fB3 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U3 := ([s3] : List St).flatMap (kidsLU 63366479552 633825300114114700748351602687 0 8)
def fU3 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
def B4 := ([s4] : List St).flatMap (kidsLB 63366479552 633825300114114700748351602687 0 8)
def fB4 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U4 := ([s4] : List St).flatMap (kidsLU 63366479552 633825300114114700748351602687 0 8)
def fU4 (s : St) := !noptF 63366479552 17186957888 46179521664 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a5 : (((B0.drop 5).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a10 : (((B0.drop 10).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a15 : (((B0.drop 15).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a20 : (((B0.drop 20).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a25 : (((B0.drop 25).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a30 : (((B0.drop 30).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a35 : (((B0.drop 35).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a40 : (((B0.drop 40).take 5).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a45 : (((B0.drop 45).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 5 cB0a0
  apply all_next _ _ 5 5 cB0a5
  apply all_next _ _ 10 5 cB0a10
  apply all_next _ _ 15 5 cB0a15
  apply all_next _ _ 20 5 cB0a20
  apply all_next _ _ 25 5 cB0a25
  apply all_next _ _ 30 5 cB0a30
  apply all_next _ _ 35 5 cB0a35
  apply all_next _ _ 40 5 cB0a40
  apply all_next _ _ 45 3 cB0a45
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 48 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a4 : (((U0.drop 4).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a8 : (((U0.drop 8).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 4 cU0a0
  apply all_next _ _ 4 4 cU0a4
  apply all_next _ _ 8 4 cU0a8
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 12 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 63366479552 17186957888 46179521664 633825300114114700748351602687 0 6 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 7).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a7 : (((B1.drop 7).take 7).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a14 : (((B1.drop 14).take 7).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a21 : (((B1.drop 21).take 7).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a28 : (((B1.drop 28).take 7).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a35 : (((B1.drop 35).take 7).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a42 : (((B1.drop 42).take 5).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 7 cB1a0
  apply all_next _ _ 7 7 cB1a7
  apply all_next _ _ 14 7 cB1a14
  apply all_next _ _ 21 7 cB1a21
  apply all_next _ _ 28 7 cB1a28
  apply all_next _ _ 35 7 cB1a35
  apply all_next _ _ 42 5 cB1a42
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 47 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a4 : (((U1.drop 4).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a8 : (((U1.drop 8).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  apply all_next _ _ 4 4 cU1a4
  apply all_next _ _ 8 4 cU1a8
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 12 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 63366479552 17186957888 46179521664 633825300114114700748351602687 0 6 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a5 : (((B2.drop 5).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a10 : (((B2.drop 10).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a15 : (((B2.drop 15).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a20 : (((B2.drop 20).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a25 : (((B2.drop 25).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a30 : (((B2.drop 30).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a35 : (((B2.drop 35).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a40 : (((B2.drop 40).take 5).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a45 : (((B2.drop 45).take 3).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 5 cB2a0
  apply all_next _ _ 5 5 cB2a5
  apply all_next _ _ 10 5 cB2a10
  apply all_next _ _ 15 5 cB2a15
  apply all_next _ _ 20 5 cB2a20
  apply all_next _ _ 25 5 cB2a25
  apply all_next _ _ 30 5 cB2a30
  apply all_next _ _ 35 5 cB2a35
  apply all_next _ _ 40 5 cB2a40
  apply all_next _ _ 45 3 cB2a45
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 48 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a0 : (((U2.drop 0).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a4 : (((U2.drop 4).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a8 : (((U2.drop 8).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply all_next _ _ 0 4 cU2a0
  apply all_next _ _ 4 4 cU2a4
  apply all_next _ _ 8 4 cU2a8
  rw [List.drop_eq_nil_of_le (show U2.length ≤ 12 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 63366479552 17186957888 46179521664 633825300114114700748351602687 0 6 1 [s2] (by decide +kernel) hB2 hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a0 : (((B3.drop 0).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a5 : (((B3.drop 5).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a10 : (((B3.drop 10).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a15 : (((B3.drop 15).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a20 : (((B3.drop 20).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a25 : (((B3.drop 25).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a30 : (((B3.drop 30).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a35 : (((B3.drop 35).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a40 : (((B3.drop 40).take 5).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a45 : (((B3.drop 45).take 2).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply all_next _ _ 0 5 cB3a0
  apply all_next _ _ 5 5 cB3a5
  apply all_next _ _ 10 5 cB3a10
  apply all_next _ _ 15 5 cB3a15
  apply all_next _ _ 20 5 cB3a20
  apply all_next _ _ 25 5 cB3a25
  apply all_next _ _ 30 5 cB3a30
  apply all_next _ _ 35 5 cB3a35
  apply all_next _ _ 40 5 cB3a40
  apply all_next _ _ 45 2 cB3a45
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 47 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a0 : (((U3.drop 0).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a4 : (((U3.drop 4).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a8 : (((U3.drop 8).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply all_next _ _ 0 4 cU3a0
  apply all_next _ _ 4 4 cU3a4
  apply all_next _ _ 8 4 cU3a8
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 12 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by
  have e := expand_refute 63366479552 17186957888 46179521664 633825300114114700748351602687 0 6 1 [s3] (by decide +kernel) hB3 hU3
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a8 : (((B4.drop 8).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a16 : (((B4.drop 16).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a24 : (((B4.drop 24).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a32 : (((B4.drop 32).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a40 : (((B4.drop 40).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a48 : (((B4.drop 48).take 8).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a56 : (((B4.drop 56).take 3).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 8 cB4a0
  apply all_next _ _ 8 8 cB4a8
  apply all_next _ _ 16 8 cB4a16
  apply all_next _ _ 24 8 cB4a24
  apply all_next _ _ 32 8 cB4a32
  apply all_next _ _ 40 8 cB4a40
  apply all_next _ _ 48 8 cB4a48
  apply all_next _ _ 56 3 cB4a56
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 59 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 4).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a4 : (((U4.drop 4).take 3).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 4 cU4a0
  apply all_next _ _ 4 3 cU4a4
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 63366479552 17186957888 46179521664 633825300114114700748351602687 0 6 1 [s4] (by decide +kernel) hB4 hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.J3519
namespace PEqualNP.Outside.V_meta_124947__k13.F
theorem xZ15 : blockedPool (poolFrom 3519) := blockByRestriction (poolFrom 3519) 63366479552 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3519.job.cert Pack.J3519.valid ball_nil Pack.J3519.result)
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.J3839
def job : Job := ⟨3839,67628691328,17590397440,50038293888,1427247692705959881058285969449495136382746623,0,0,10,[]⟩
def w0 : W := ⟨3968,1073741823,304902305641093757970152952243002592690183,1073512440,304902305641093757970152952243003665973240,0,0,0⟩
def w1 : W := ⟨253952,35183298347008,5226896668133035850916907752737187303260280,35054449328128,5226896668133035850916907752772112903569528,0,0,0⟩
def w2 : W := ⟨16252928,40564819207303340812710130483200,5575356446008571574311368269586333123477632,40406358046423955222817039974400,5575356446048819471196912839219257072943232,0,0,0⟩
def w3 : W := ⟨1040187392,43556142925315304116008608903371828494336,78054990244120002040359155774208663728686848,41174093664712715384178187224400841932800,78093782288524112167011503539754093584058112,0,0,0⟩
def w4 : W := ⟨66571993088,1427204136562994000934962657499743870051680256,1338085547042057177834728384700719949634631680,89159424651156612442819561140842179692855296,89200259781376401785404849482660438968662016,0,0,0⟩
def w5 : W := ⟨2181570688,1152921503533105152,100399973500388730303028936417160139450124545,1071819050893443072,100399973500388730303028937407876737703905537,0,0,0⟩
def w6 : W := ⟨8726282752,1329187432203610829916476483515219967,357519732100299652202716490287223611543003152,996231395839975535505806023091838959,357519732763575011679056731382359174211461103,0,0,0⟩
def w7 : W := ⟨17452565504,1427247691376772448854637360601155695705849856,1568069000439910755275072325821156190978084,1425679622377792871592185291599366041326583808,1425679622379253205085008294923397543138295844,0,0,0⟩
def w8 : W := ⟨34905131008,1073709056,766611511326178591467813137068120804478174400,496992256,766611511326178591467813137068120804398449856,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
def s1 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6,w7,w8]⟩
def s2 : St := ⟨0,0,[w0,w1,w3,w4,w5,w6,w7,w8]⟩
def s3 : St := ⟨0,0,[w0,w2,w3,w4,w5,w6,w7,w8]⟩
def s4 : St := ⟨0,0,[w1,w2,w3,w4,w5,w6,w7,w8]⟩
def s5 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
def B0 := ([s0] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fB0 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 1 s.ls s.pz s.ws
def U0 := ([s0] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fU0 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 0 s.ls s.pz s.ws
def B1 := ([s1] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fB1 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 1 s.ls s.pz s.ws
def U1 := ([s1] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fU1 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 0 s.ls s.pz s.ws
def B2 := ([s2] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fB2 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 1 s.ls s.pz s.ws
def U2 := ([s2] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fU2 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 0 s.ls s.pz s.ws
def B3 := ([s3] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fB3 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 1 s.ls s.pz s.ws
def U3 := ([s3] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fU3 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 0 s.ls s.pz s.ws
def B4 := ([s4] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fB4 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 1 s.ls s.pz s.ws
def U4 := ([s4] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fU4 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 0 s.ls s.pz s.ws
def B5 := ([s5] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fB5 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 1 s.ls s.pz s.ws
def U5 := ([s5] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 0 9)
def fU5 (s : St) := !noptF 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a24 : (((B0.drop 24).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a36 : (((B0.drop 36).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a48 : (((B0.drop 48).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 12 cB0a0
  apply all_next _ _ 12 12 cB0a12
  apply all_next _ _ 24 12 cB0a24
  apply all_next _ _ 36 12 cB0a36
  apply all_next _ _ 48 2 cB0a48
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 50 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a4 : (((U0.drop 4).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 4 cU0a0
  apply all_next _ _ 4 4 cU0a4
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 7 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 11).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a11 : (((B1.drop 11).take 11).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a22 : (((B1.drop 22).take 11).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a33 : (((B1.drop 33).take 11).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a44 : (((B1.drop 44).take 8).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 11 cB1a0
  apply all_next _ _ 11 11 cB1a11
  apply all_next _ _ 22 11 cB1a22
  apply all_next _ _ 33 11 cB1a33
  apply all_next _ _ 44 8 cB1a44
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 52 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a4 : (((U1.drop 4).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  apply all_next _ _ 4 4 cU1a4
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 7 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a12 : (((B2.drop 12).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a24 : (((B2.drop 24).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a36 : (((B2.drop 36).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 12 cB2a0
  apply all_next _ _ 12 12 cB2a12
  apply all_next _ _ 24 12 cB2a24
  apply all_next _ _ 36 12 cB2a36
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 48 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a0 : (((U2.drop 0).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a4 : (((U2.drop 4).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply all_next _ _ 0 4 cU2a0
  apply all_next _ _ 4 4 cU2a4
  rw [List.drop_eq_nil_of_le (show U2.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 7 1 [s2] (by decide +kernel) hB2 hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a0 : (((B3.drop 0).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a12 : (((B3.drop 12).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a24 : (((B3.drop 24).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a36 : (((B3.drop 36).take 9).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply all_next _ _ 0 12 cB3a0
  apply all_next _ _ 12 12 cB3a12
  apply all_next _ _ 24 12 cB3a24
  apply all_next _ _ 36 9 cB3a36
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 45 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a0 : (((U3.drop 0).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a4 : (((U3.drop 4).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply all_next _ _ 0 4 cU3a0
  apply all_next _ _ 4 4 cU3a4
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by
  have e := expand_refute 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 7 1 [s3] (by decide +kernel) hB3 hU3
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 12).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a12 : (((B4.drop 12).take 12).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a24 : (((B4.drop 24).take 12).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a36 : (((B4.drop 36).take 9).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 12 cB4a0
  apply all_next _ _ 12 12 cB4a12
  apply all_next _ _ 24 12 cB4a24
  apply all_next _ _ 36 9 cB4a36
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 45 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 4).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a4 : (((U4.drop 4).take 4).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 4 cU4a0
  apply all_next _ _ 4 4 cU4a4
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 7 1 [s4] (by decide +kernel) hB4 hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 8).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a8 : (((B5.drop 8).take 8).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a16 : (((B5.drop 16).take 5).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 8 cB5a0
  apply all_next _ _ 8 8 cB5a8
  apply all_next _ _ 16 5 cB5a16
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 21 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU5a0 : (((U5.drop 0).take 1).all fU5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : U5.all fU5 = true := by
  change (U5.drop 0).all fU5 = true
  apply all_next _ _ 0 1 cU5a0
  rw [List.drop_eq_nil_of_le (show U5.length ≤ 1 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 67628691328 17590397440 50038293888 1427247692705959881058285969449495136382746623 0 7 1 [s5] (by decide +kernel) hB5 hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.J3839
namespace PEqualNP.Outside.V_meta_124947__k13.F
theorem xZ17 : blockedPool (poolFrom 3839) := blockByRestriction (poolFrom 3839) 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ5
def job : Job := ⟨4078,64440487740,17187211800,47253275940,79228162514264337593543950335,0,0,9,[]⟩
def w0 : W := ⟨3840,281474959933440,232170439602239817123938316,280650124886016,232170439602519642413776908,0,0,0⟩
def w1 : W := ⟨245760,0,4643408792044796342478766320,0,4643408792044796342478766320,0,0,0⟩
def w2 : W := ⟨15728640,19342813113552591818588160,4952969378181116098644017408,18133592073975189253128192,4969893749215513885331685632,0,0,0⟩
def w3 : W := ⟨64424509440,79208819701150503526748651520,69341571294535625381016243712,9884177501169208132397694976,9901106595723538119062982144,0,0,0⟩
def w4 : W := ⟨4296032516,1152640029630136320,10312237025666151877254926869,1002613867043356672,10312237026518739581711503893,0,0,0⟩
def w5 : W := ⟨8592065032,4721213561433741070335,20430998684997103906906571808,3503728452551193922527,20431000971240447575553346527,0,0,0⟩
def w6 : W := ⟨17184130064,79228157791897854723915509760,1393022637613438902743629896,77835135237315035300198313984,77835135320345654779224748104,0,0,0⟩
def w7 : W := ⟨34368260128,281406257233920,47091904165987642906638821762,114143050858496,47091904165987589786483304834,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
def s1 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w7]⟩
def s2 : St := ⟨0,0,[w0,w1,w2,w3,w4,w6,w7]⟩
def s3 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6,w7]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
def B0 := ([s0] : List St).flatMap (kidsLB 64440487740 79228162514264337593543950335 0 8)
def fB0 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 1 s.ls s.pz s.ws
def U0 := ([s0] : List St).flatMap (kidsLU 64440487740 79228162514264337593543950335 0 8)
def fU0 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 0 s.ls s.pz s.ws
def B1 := ([s1] : List St).flatMap (kidsLB 64440487740 79228162514264337593543950335 0 8)
def fB1 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 1 s.ls s.pz s.ws
def U1 := ([s1] : List St).flatMap (kidsLU 64440487740 79228162514264337593543950335 0 8)
def fU1 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 0 s.ls s.pz s.ws
def B2 := ([s2] : List St).flatMap (kidsLB 64440487740 79228162514264337593543950335 0 8)
def fB2 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 1 s.ls s.pz s.ws
def U2 := ([s2] : List St).flatMap (kidsLU 64440487740 79228162514264337593543950335 0 8)
def fU2 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 0 s.ls s.pz s.ws
def B3 := ([s3] : List St).flatMap (kidsLB 64440487740 79228162514264337593543950335 0 8)
def fB3 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 1 s.ls s.pz s.ws
def U3 := ([s3] : List St).flatMap (kidsLU 64440487740 79228162514264337593543950335 0 8)
def fU3 (s : St) := !noptF 64440487740 17187211800 47253275940 79228162514264337593543950335 0 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a24 : (((B0.drop 24).take 12).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 12 cB0a0
  apply all_next _ _ 12 12 cB0a12
  apply all_next _ _ 24 12 cB0a24
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 36 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a4 : (((U0.drop 4).take 3).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 4 cU0a0
  apply all_next _ _ 4 3 cU0a4
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 64440487740 17187211800 47253275940 79228162514264337593543950335 0 6 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a12 : (((B1.drop 12).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a24 : (((B1.drop 24).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a36 : (((B1.drop 36).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 12 cB1a0
  apply all_next _ _ 12 12 cB1a12
  apply all_next _ _ 24 12 cB1a24
  apply all_next _ _ 36 2 cB1a36
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 38 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a4 : (((U1.drop 4).take 3).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  apply all_next _ _ 4 3 cU1a4
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 64440487740 17187211800 47253275940 79228162514264337593543950335 0 6 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a12 : (((B2.drop 12).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a24 : (((B2.drop 24).take 12).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a36 : (((B2.drop 36).take 6).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 12 cB2a0
  apply all_next _ _ 12 12 cB2a12
  apply all_next _ _ 24 12 cB2a24
  apply all_next _ _ 36 6 cB2a36
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 42 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a0 : (((U2.drop 0).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a4 : (((U2.drop 4).take 3).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply all_next _ _ 0 4 cU2a0
  apply all_next _ _ 4 3 cU2a4
  rw [List.drop_eq_nil_of_le (show U2.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 64440487740 17187211800 47253275940 79228162514264337593543950335 0 6 1 [s2] (by decide +kernel) hB2 hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a0 : (((B3.drop 0).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a12 : (((B3.drop 12).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a24 : (((B3.drop 24).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a36 : (((B3.drop 36).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply all_next _ _ 0 12 cB3a0
  apply all_next _ _ 12 12 cB3a12
  apply all_next _ _ 24 12 cB3a24
  apply all_next _ _ 36 4 cB3a36
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 40 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a0 : (((U3.drop 0).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a4 : (((U3.drop 4).take 3).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply all_next _ _ 0 4 cU3a0
  apply all_next _ _ 4 3 cU3a4
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by
  have e := expand_refute 64440487740 17187211800 47253275940 79228162514264337593543950335 0 6 1 [s3] (by decide +kernel) hB3 hU3
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ5
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ76 : SubRefute (poolFrom 4078) 64440487740 9 1 := Pack.xZ5.job.cert Pack.xZ5.valid ball_nil Pack.xZ5.result
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ0
def job : Job := ⟨4078,16510910,7875096,8635814,633825300114114700748351602687,0,0,9,[]⟩
def w0 : W := ⟨3968,17592181850112,17339627164821897040502046776,17110910631936,17339627164821913670141460536,0,0,0⟩
def w1 : W := ⟨253952,36011204832919552,297250751396946806408606516160,19122706230280192,297250751396949040616234156992,0,0,0⟩
def w2 : W := ⟨16252928,633825300114078671951332638720,317067468156743260169180283904,316757831957353434981051924480,316757831957371458179951494144,0,0,0⟩
def w3 : W := ⟨532610,73786958702652162048,2786725794346376310080686089,73462541199807086592,2786725867484500007042697225,0,0,0⟩
def w4 : W := ⟨1065220,151041940475533808631808,25390168348489206380735139922,144991408419357075701760,25390307289365569561077911634,0,0,0⟩
def w5 : W := ⟨2130440,309333894093893248663685119,39633433519592907521147535488,289991080980059181331515263,39904081787459132635146880895,0,0,0⟩
def w6 : W := ⟨4260880,633515815104293355679631013888,89175225419084041922581954848,544384132275745975886893479936,544427674866282638016737900832,0,0,0⟩
def w7 : W := ⟨8521760,17583596109824,476839747032602168613806286340,4355096838144,476839747032602159740403852804,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
def s1 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w7]⟩
def s2 : St := ⟨0,0,[w0,w1,w2,w3,w4,w6,w7]⟩
def s3 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6,w7]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6,w7]⟩
def s5 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
def B1 := ([s1] : List St).flatMap (kidsLB 16510910 633825300114114700748351602687 0 8)
def fB1 (s : St) := !noptF 16510910 7875096 8635814 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U1 := ([s1] : List St).flatMap (kidsLU 16510910 633825300114114700748351602687 0 8)
def fU1 (s : St) := !noptF 16510910 7875096 8635814 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
def B3 := ([s3] : List St).flatMap (kidsLB 16510910 633825300114114700748351602687 0 8)
def fB3 (s : St) := !noptF 16510910 7875096 8635814 633825300114114700748351602687 0 8 1 s.ls s.pz s.ws
def U3 := ([s3] : List St).flatMap (kidsLU 16510910 633825300114114700748351602687 0 8)
def fU3 (s : St) := !noptF 16510910 7875096 8635814 633825300114114700748351602687 0 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a12 : (((B1.drop 12).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a24 : (((B1.drop 24).take 12).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a36 : (((B1.drop 36).take 3).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 12 cB1a0
  apply all_next _ _ 12 12 cB1a12
  apply all_next _ _ 24 12 cB1a24
  apply all_next _ _ 36 3 cB1a36
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 39 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a4 : (((U1.drop 4).take 3).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  apply all_next _ _ 4 3 cU1a4
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 16510910 7875096 8635814 633825300114114700748351602687 0 6 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a0 : (((B3.drop 0).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a12 : (((B3.drop 12).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a24 : (((B3.drop 24).take 12).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a36 : (((B3.drop 36).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply all_next _ _ 0 12 cB3a0
  apply all_next _ _ 12 12 cB3a12
  apply all_next _ _ 24 12 cB3a24
  apply all_next _ _ 36 1 cB3a36
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 37 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a0 : (((U3.drop 0).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a4 : (((U3.drop 4).take 3).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply all_next _ _ 0 4 cU3a0
  apply all_next _ _ 4 3 cU3a4
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by
  have e := expand_refute 16510910 7875096 8635814 633825300114114700748351602687 0 6 1 [s3] (by decide +kernel) hB3 hU3
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ0
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ59 : SubRefute (poolFrom 4078) 16510910 9 1 := Pack.xZ0.job.cert Pack.xZ0.valid ball_nil Pack.xZ0.result
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ4
def job : Job := ⟨4078,64440241980,17187211800,47253030180,18446744073709551615,0,0,8,[]⟩
def w0 : W := ⟨3840,4294901760,868082074056920076,4092788736,868082077947595788,0,0,0⟩
def w1 : W := ⟨15728640,72057589742960640,1157442765409226768,67536329210068992,1220457834086404112,0,0,0⟩
def w2 : W := ⟨64424509440,18374686479671623680,16204198715729174752,2233785415175766016,2297083066409083104,0,0,0⟩
def w3 : W := ⟨4296016132,1095216660480,2676586395008836901,936302870528,2676587172397917477,0,0,0⟩
def w4 : W := ⟨8592032264,280375481794815,4629771061636907072,210006733422783,4629910699621957823,0,0,0⟩
def w5 : W := ⟨17184064528,18446462598732906240,578721382704613384,17867750046615795456,17867758877203298056,0,0,0⟩
def w6 : W := ⟨34368129056,4278190080,10561665234359194258,1828716544,10561665233738437266,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5]⟩
def s1 : St := ⟨0,0,[w0,w1,w2,w3,w4,w6]⟩
def s2 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6]⟩
def s3 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ4
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ75 : SubRefute (poolFrom 4078) 64440241980 8 1 := Pack.xZ4.job.cert Pack.xZ4.valid ball_nil Pack.xZ4.result
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ3
def job : Job := ⟨4078,62292471424,17186695680,45105775744,9223372036854775807,0,0,8,[]⟩
def w0 : W := ⟨3712,262143,54148955206583811,260604,54148955206842876,0,0,0⟩
def w1 : W := ⟨237568,133955584,505390248594782236,126615552,505390248714057756,0,0,0⟩
def w2 : W := ⟨15204352,18014398375264256,577588855536893984,16886295150198784,593347047462027296,0,0,0⟩
def w3 : W := ⟨62277025792,9205357638345293824,8086243977516515776,1134907106097364992,1150700551365951936,0,0,0⟩
def w4 : W := ⟨2148016256,68719214592,1173227362809315905,59978022912,1173227414046147137,0,0,0⟩
def w5 : W := ⟨8592065024,35115652612607,2382554029089687684,26044681683323,2382571002800441723,0,0,0⟩
def w6 : W := ⟨17184130048,9223336852482686976,180496517355279370,9042841023666978816,9042841712206550026,0,0,0⟩
def w7 : W := ⟨34368260096,261632,5487094127600492848,105984,5487094127600443184,0,0,0⟩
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
def B24 := ([s24] : List St).flatMap (kidsLB 62292471424 9223372036854775807 0 7)
def fB24 (s : St) := !noptF 62292471424 17186695680 45105775744 9223372036854775807 0 7 1 s.ls s.pz s.ws
def U24 := ([s24] : List St).flatMap (kidsLU 62292471424 9223372036854775807 0 7)
def fU24 (s : St) := !noptF 62292471424 17186695680 45105775744 9223372036854775807 0 7 0 s.ls s.pz s.ws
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
theorem cB24a0 : (((B24.drop 0).take 12).all fB24) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB24a12 : (((B24.drop 12).take 12).all fB24) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB24a24 : (((B24.drop 24).take 12).all fB24) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB24a36 : (((B24.drop 36).take 4).all fB24) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB24 : B24.all fB24 = true := by
  change (B24.drop 0).all fB24 = true
  apply all_next _ _ 0 12 cB24a0
  apply all_next _ _ 12 12 cB24a12
  apply all_next _ _ 24 12 cB24a24
  apply all_next _ _ 36 4 cB24a36
  rw [List.drop_eq_nil_of_le (show B24.length ≤ 40 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU24 : U24.all fU24 = true := by
  change (U24.drop 0).all fU24 = true
  rw [List.drop_eq_nil_of_le (show U24.length ≤ 0 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : job.reject s24 = true := by
  have e := expand_refute 62292471424 17186695680 45105775744 9223372036854775807 0 5 1 [s24] (by decide +kernel) hB24 hU24
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 rfl)))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ3
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ74 : SubRefute (poolFrom 4078) 62292471424 8 1 := Pack.xZ3.job.cert Pack.xZ3.valid ball_nil Pack.xZ3.result
def xZ66 := mkInpw (poolFrom 4078) 62277267130 17179879960 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ68 : checkNode (poolFrom 4078) 62277267130 17179879960 45097387170 0xfffffffffffffff 0x0 0x0 8 [] xZ66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ65 : ((xZ66.sublists.filter (okRoot 0xfffffffffffffff 0x0 0x0 8)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 62277267130 17179879960 45097387170 0xfffffffffffffff 0x0 8 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ67 : SubRefute (poolFrom 4078) 62277267130 8 1 := prove_submat (poolFrom 4078) xZ68 ball_nil (Or.inl xZ65)
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ2
def job : Job := ⟨4078,62292233914,17186687512,45105546402,18446744073709551615,0,0,8,[]⟩
def w0 : W := ⟨3712,4294901760,868082074056920076,4092788736,868082077947595788,0,0,0⟩
def w1 : W := ⟨15204352,72057589742960640,1157442765409226768,67536329210068992,1220457834086404112,0,0,0⟩
def w2 : W := ⟨62277025792,18374686479671623680,16204198715729174752,2233785415175766016,2297083066409083104,0,0,0⟩
def w3 : W := ⟨2148008066,1095216660480,2676586395008836901,936302870528,2676587172397917477,0,0,0⟩
def w4 : W := ⟨8592032264,280375481794815,4629771061636907072,210006733422783,4629910699621957823,0,0,0⟩
def w5 : W := ⟨17184064528,18446462598732906240,578721382704613384,17867750046615795456,17867758877203298056,0,0,0⟩
def w6 : W := ⟨34368129056,4278190080,10561665234359194258,1828716544,10561665233738437266,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5]⟩
def s1 : St := ⟨0,0,[w0,w1,w2,w3,w4,w6]⟩
def s2 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6]⟩
def s3 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ2
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ69 : SubRefute (poolFrom 4078) 62292233914 8 1 := Pack.xZ2.job.cert Pack.xZ2.valid ball_nil Pack.xZ2.result
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ1
def job : Job := ⟨4078,32212379550,17179877912,15032501638,36028797018963967,0,0,8,[]⟩
def w0 : W := ⟨1920,8585740288,492821844910108,8468299776,492830195769372,0,0,0⟩
def w1 : W := ⟨122880,17583596109824,3942574759280864,15659450761216,3956310064693472,0,0,0⟩
def w2 : W := ⟨32212254720,36011204832919552,31540598074246912,4486007441326080,4501408123979520,0,0,0⟩
def w3 : W := ⟨2147491970,17583596109824,4593803625769221,15341623181312,4606903276022021,0,0,0⟩
def w4 : W := ⟨4294983940,0,9750832217149994,0,9750832217149994,0,0,0⟩
def w5 : W := ⟨8589967880,8585742335,19149648830792768,4022338495,19149648289727423,0,0,0⟩
def w6 : W := ⟨17179935760,36011204837111808,2534512345251984,33477930046420992,33479167600982160,0,0,0⟩
def s0 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5]⟩
def s1 : St := ⟨0,0,[w0,w1,w2,w3,w4,w6]⟩
def s2 : St := ⟨0,0,[w0,w1,w2,w3,w5,w6]⟩
def s3 : St := ⟨0,0,[w0,w1,w2,w4,w5,w6]⟩
def s4 : St := ⟨0,0,[w0,w1,w2,w3,w4,w5,w6]⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ1
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ60 : SubRefute (poolFrom 4078) 32212379550 8 1 := Pack.xZ1.job.cert Pack.xZ1.valid ball_nil Pack.xZ1.result
def xZ78 := mkInpw (poolFrom 4078) 66588500030 17187741720 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ80 : checkNode (poolFrom 4078) 66588500030 17187741720 49400758310 0xffffffffffffffffffffffff 0x0 0x0 8 [] xZ78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ77 : ((xZ78.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x0 0x0 8)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 66588500030 17187741720 49400758310 0xffffffffffffffffffffffff 0x0 8 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ79 : SubRefute (poolFrom 4078) 66588500030 8 1 := prove_submat (poolFrom 4078) xZ80 ball_nil (Or.inl xZ77)
def xZ62 := mkInpw (poolFrom 4078) 45108341418 2632200 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ64 : checkNode (poolFrom 4078) 45108341418 2632200 45105709218 0x3fffffffffffff 0x0 0x0 7 [] xZ62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ61 : ((xZ62.sublists.filter (okRoot 0x3fffffffffffff 0x0 0x0 7)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 45108341418 2632200 45105709218 0x3fffffffffffff 0x0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ63 : SubRefute (poolFrom 4078) 45108341418 7 1 := prove_submat (poolFrom 4078) xZ64 ball_nil (Or.inl xZ61)
def xZ56 := mkInpw (poolFrom 4078) 14380470 5777424 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ58 : checkNode (poolFrom 4078) 14380470 5777424 8603046 0xfffffffffffffff 0x0 0x0 7 [] xZ56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ55 : ((xZ56.sublists.filter (okRoot 0xfffffffffffffff 0x0 0x0 7)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 14380470 5777424 8603046 0xfffffffffffffff 0x0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ57 : SubRefute (poolFrom 4078) 14380470 7 1 := prove_submat (poolFrom 4078) xZ58 ball_nil (Or.inl xZ55)
def xZ71 := mkInpw (poolFrom 4078) 62292467770 17186693144 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ73 : checkNode (poolFrom 4078) 62292467770 17186693144 45105774626 0x7fffffffffffffff 0x0 0x0 7 [] xZ71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ70 : ((xZ71.sublists.filter (okRoot 0x7fffffffffffffff 0x0 0x0 7)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 62292467770 17186693144 45105774626 0x7fffffffffffffff 0x0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ72 : SubRefute (poolFrom 4078) 62292467770 7 1 := prove_submat (poolFrom 4078) xZ73 ball_nil (Or.inl xZ70)
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ6
def job : Job := ⟨4078,66588503998,17187744280,49400759718,1427247692705959881058285969449495136382746623,37479099070394009632,40992760140386674785,11,[(64440487740,10),(16510910,10),(64440241980,9),(62292471424,9),(62277267130,9),(62292233914,9),(32212379550,9),(66588500030,9),(45108341418,8),(14380470,8),(62292467770,8)]⟩
def w0 : W := ⟨3968,1152921503533105152,2439218445128750063761223617944020741521464,1150951118566588416,2439218445128750063761224766924754341593144,1152925902653358080,0,1152925902653358080⟩
def w1 : W := ⟨253952,37777778941452554862592,41815173345064286807335262021897498426082240,36670974297029981765632,41815173345064286807370826191550105834750912,1073745920,0,1073745920⟩
def w2 : W := ⟨16252928,43556142965880123285533017888309169356800,44602851568068572594490946156690664987821056,42194971958553811867204034144981168947200,44643685369019800094939821207092318156358656,68736253952,0,68736253952⟩
def w3 : W := ⟨66571993088,1427204136562994000934962657499743870051680256,1338085547042057177834728384700719949634631680,89159424651156612442819561140842179692855296,89200259781376401785404849482660438968662016,18014398509482048,0,18014398509482048⟩
def w4 : W := ⟨2148016258,1237940038132458770292277248,89597720386247122877800660394836619023386633,1160226403730820912371466240,89597720386247123960313429724019673474041865,4097,0,4097⟩
def w5 : W := ⟨4296032516,40563581267264055467619603447808,181983118995498531542757004924466404608512082,35391467783129736679091062439936,181983118995528750897056000342356967129944146,1153202980674338816,0,1153202980674338816⟩
def w6 : W := ⟨8592065032,1329187430965708569562994349076152319,362398168990557152330238937523111653026046080,991688135160944773708503154144862079,362398169644745991686419915377123612239617919,18014398509481984,0,18014398509481984⟩
def w7 : W := ⟨17184130064,1427247691376731885273370096545688077176111104,12544552003519286042200578606569249527824672,1414703139384895623700484858720890013080322048,1414703139396578648169800199502661198512357664,281474976710656,0,281474976710656⟩
def w8 : W := ⟨34368260128,1152886320234758144,780724132330137788265288788000511210196977156,522241634914533376,780724132330137788265288787892108159791285764,68719476736,0,68719476736⟩
def s0 : St := ⟨0,38650320915253299232,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
def s1 : St := ⟨0,38650602321510533152,[w0,w1,w2,w3,w4,w5,w6,w8]⟩
def s2 : St := ⟨0,38668335245043304480,[w0,w1,w2,w3,w4,w5,w7,w8]⟩
def s3 : St := ⟨0,39803523827208161312,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
def s4 : St := ⟨0,38650320846533826593,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
def s5 : St := ⟨0,38650320846533822496,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
def B0 := ([s0] : List St).flatMap (kidsLB 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fB0 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 1 s.ls s.pz s.ws
def U0 := ([s0] : List St).flatMap (kidsLU 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fU0 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 0 s.ls s.pz s.ws
def B1 := ([s1] : List St).flatMap (kidsLB 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fB1 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 1 s.ls s.pz s.ws
def U1 := ([s1] : List St).flatMap (kidsLU 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fU1 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 0 s.ls s.pz s.ws
def B2 := ([s2] : List St).flatMap (kidsLB 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fB2 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 1 s.ls s.pz s.ws
def U2 := ([s2] : List St).flatMap (kidsLU 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fU2 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 0 s.ls s.pz s.ws
def B3 := ([s3] : List St).flatMap (kidsLB 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fB3 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 1 s.ls s.pz s.ws
def U3 := ([s3] : List St).flatMap (kidsLU 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fU3 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 0 s.ls s.pz s.ws
def B4 := ([s4] : List St).flatMap (kidsLB 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fB4 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 1 s.ls s.pz s.ws
def U4 := ([s4] : List St).flatMap (kidsLU 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fU4 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 0 s.ls s.pz s.ws
def B5 := ([s5] : List St).flatMap (kidsLB 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fB5 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 1 s.ls s.pz s.ws
def U5 := ([s5] : List St).flatMap (kidsLU 66588503998 1427247692705959881058285969449495136382746623 37479099070394009632 10)
def fU5 (s : St) := !noptF 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 10 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a2 : (((B0.drop 2).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a4 : (((B0.drop 4).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a6 : (((B0.drop 6).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a8 : (((B0.drop 8).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a10 : (((B0.drop 10).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a14 : (((B0.drop 14).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a16 : (((B0.drop 16).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a18 : (((B0.drop 18).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a20 : (((B0.drop 20).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 2 cB0a0
  apply all_next _ _ 2 2 cB0a2
  apply all_next _ _ 4 2 cB0a4
  apply all_next _ _ 6 2 cB0a6
  apply all_next _ _ 8 2 cB0a8
  apply all_next _ _ 10 2 cB0a10
  apply all_next _ _ 12 2 cB0a12
  apply all_next _ _ 14 2 cB0a14
  apply all_next _ _ 16 2 cB0a16
  apply all_next _ _ 18 2 cB0a18
  apply all_next _ _ 20 1 cB0a20
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 21 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 3).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 3 cU0a0
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 8 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a1 : (((B1.drop 1).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a2 : (((B1.drop 2).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a3 : (((B1.drop 3).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a4 : (((B1.drop 4).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a5 : (((B1.drop 5).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a6 : (((B1.drop 6).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a7 : (((B1.drop 7).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a8 : (((B1.drop 8).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a9 : (((B1.drop 9).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a10 : (((B1.drop 10).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a11 : (((B1.drop 11).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a12 : (((B1.drop 12).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a13 : (((B1.drop 13).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a14 : (((B1.drop 14).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a15 : (((B1.drop 15).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 1 cB1a0
  apply all_next _ _ 1 1 cB1a1
  apply all_next _ _ 2 1 cB1a2
  apply all_next _ _ 3 1 cB1a3
  apply all_next _ _ 4 1 cB1a4
  apply all_next _ _ 5 1 cB1a5
  apply all_next _ _ 6 1 cB1a6
  apply all_next _ _ 7 1 cB1a7
  apply all_next _ _ 8 1 cB1a8
  apply all_next _ _ 9 1 cB1a9
  apply all_next _ _ 10 1 cB1a10
  apply all_next _ _ 11 1 cB1a11
  apply all_next _ _ 12 1 cB1a12
  apply all_next _ _ 13 1 cB1a13
  apply all_next _ _ 14 1 cB1a14
  apply all_next _ _ 15 1 cB1a15
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 16 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 2).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 2 cU1a0
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 2 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 8 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a1 : (((B2.drop 1).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a2 : (((B2.drop 2).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a3 : (((B2.drop 3).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a4 : (((B2.drop 4).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a5 : (((B2.drop 5).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a6 : (((B2.drop 6).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a7 : (((B2.drop 7).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a8 : (((B2.drop 8).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a9 : (((B2.drop 9).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a10 : (((B2.drop 10).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a11 : (((B2.drop 11).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a12 : (((B2.drop 12).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a13 : (((B2.drop 13).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a14 : (((B2.drop 14).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a15 : (((B2.drop 15).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 1 cB2a0
  apply all_next _ _ 1 1 cB2a1
  apply all_next _ _ 2 1 cB2a2
  apply all_next _ _ 3 1 cB2a3
  apply all_next _ _ 4 1 cB2a4
  apply all_next _ _ 5 1 cB2a5
  apply all_next _ _ 6 1 cB2a6
  apply all_next _ _ 7 1 cB2a7
  apply all_next _ _ 8 1 cB2a8
  apply all_next _ _ 9 1 cB2a9
  apply all_next _ _ 10 1 cB2a10
  apply all_next _ _ 11 1 cB2a11
  apply all_next _ _ 12 1 cB2a12
  apply all_next _ _ 13 1 cB2a13
  apply all_next _ _ 14 1 cB2a14
  apply all_next _ _ 15 1 cB2a15
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 16 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a0 : (((U2.drop 0).take 2).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply all_next _ _ 0 2 cU2a0
  rw [List.drop_eq_nil_of_le (show U2.length ≤ 2 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 8 1 [s2] (by decide +kernel) hB2 hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a0 : (((B3.drop 0).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a1 : (((B3.drop 1).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a2 : (((B3.drop 2).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a3 : (((B3.drop 3).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a4 : (((B3.drop 4).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a5 : (((B3.drop 5).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a6 : (((B3.drop 6).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a7 : (((B3.drop 7).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a8 : (((B3.drop 8).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a9 : (((B3.drop 9).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a10 : (((B3.drop 10).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a11 : (((B3.drop 11).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a12 : (((B3.drop 12).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a13 : (((B3.drop 13).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a14 : (((B3.drop 14).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a15 : (((B3.drop 15).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a16 : (((B3.drop 16).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a17 : (((B3.drop 17).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a18 : (((B3.drop 18).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a19 : (((B3.drop 19).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a20 : (((B3.drop 20).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a21 : (((B3.drop 21).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a22 : (((B3.drop 22).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a23 : (((B3.drop 23).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply all_next _ _ 0 1 cB3a0
  apply all_next _ _ 1 1 cB3a1
  apply all_next _ _ 2 1 cB3a2
  apply all_next _ _ 3 1 cB3a3
  apply all_next _ _ 4 1 cB3a4
  apply all_next _ _ 5 1 cB3a5
  apply all_next _ _ 6 1 cB3a6
  apply all_next _ _ 7 1 cB3a7
  apply all_next _ _ 8 1 cB3a8
  apply all_next _ _ 9 1 cB3a9
  apply all_next _ _ 10 1 cB3a10
  apply all_next _ _ 11 1 cB3a11
  apply all_next _ _ 12 1 cB3a12
  apply all_next _ _ 13 1 cB3a13
  apply all_next _ _ 14 1 cB3a14
  apply all_next _ _ 15 1 cB3a15
  apply all_next _ _ 16 1 cB3a16
  apply all_next _ _ 17 1 cB3a17
  apply all_next _ _ 18 1 cB3a18
  apply all_next _ _ 19 1 cB3a19
  apply all_next _ _ 20 1 cB3a20
  apply all_next _ _ 21 1 cB3a21
  apply all_next _ _ 22 1 cB3a22
  apply all_next _ _ 23 1 cB3a23
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 24 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a0 : (((U3.drop 0).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply all_next _ _ 0 4 cU3a0
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 4 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by
  have e := expand_refute 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 8 1 [s3] (by decide +kernel) hB3 hU3
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a1 : (((B4.drop 1).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a2 : (((B4.drop 2).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a3 : (((B4.drop 3).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a4 : (((B4.drop 4).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a5 : (((B4.drop 5).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a6 : (((B4.drop 6).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a7 : (((B4.drop 7).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a8 : (((B4.drop 8).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a9 : (((B4.drop 9).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a10 : (((B4.drop 10).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a11 : (((B4.drop 11).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a12 : (((B4.drop 12).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a13 : (((B4.drop 13).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a14 : (((B4.drop 14).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a15 : (((B4.drop 15).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a16 : (((B4.drop 16).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a17 : (((B4.drop 17).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a18 : (((B4.drop 18).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a19 : (((B4.drop 19).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a20 : (((B4.drop 20).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a21 : (((B4.drop 21).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a22 : (((B4.drop 22).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 1 cB4a0
  apply all_next _ _ 1 1 cB4a1
  apply all_next _ _ 2 1 cB4a2
  apply all_next _ _ 3 1 cB4a3
  apply all_next _ _ 4 1 cB4a4
  apply all_next _ _ 5 1 cB4a5
  apply all_next _ _ 6 1 cB4a6
  apply all_next _ _ 7 1 cB4a7
  apply all_next _ _ 8 1 cB4a8
  apply all_next _ _ 9 1 cB4a9
  apply all_next _ _ 10 1 cB4a10
  apply all_next _ _ 11 1 cB4a11
  apply all_next _ _ 12 1 cB4a12
  apply all_next _ _ 13 1 cB4a13
  apply all_next _ _ 14 1 cB4a14
  apply all_next _ _ 15 1 cB4a15
  apply all_next _ _ 16 1 cB4a16
  apply all_next _ _ 17 1 cB4a17
  apply all_next _ _ 18 1 cB4a18
  apply all_next _ _ 19 1 cB4a19
  apply all_next _ _ 20 1 cB4a20
  apply all_next _ _ 21 1 cB4a21
  apply all_next _ _ 22 1 cB4a22
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 23 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 3).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 3 cU4a0
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 8 1 [s4] (by decide +kernel) hB4 hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a3 : (((B5.drop 3).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a6 : (((B5.drop 6).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a9 : (((B5.drop 9).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a12 : (((B5.drop 12).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a15 : (((B5.drop 15).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a18 : (((B5.drop 18).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a21 : (((B5.drop 21).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a24 : (((B5.drop 24).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a27 : (((B5.drop 27).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a30 : (((B5.drop 30).take 2).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 3 cB5a0
  apply all_next _ _ 3 3 cB5a3
  apply all_next _ _ 6 3 cB5a6
  apply all_next _ _ 9 3 cB5a9
  apply all_next _ _ 12 3 cB5a12
  apply all_next _ _ 15 3 cB5a15
  apply all_next _ _ 18 3 cB5a18
  apply all_next _ _ 21 3 cB5a21
  apply all_next _ _ 24 3 cB5a24
  apply all_next _ _ 27 3 cB5a27
  apply all_next _ _ 30 2 cB5a30
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 32 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU5a0 : (((U5.drop 0).take 3).all fU5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : U5.all fU5 = true := by
  change (U5.drop 0).all fU5 = true
  apply all_next _ _ 0 3 cU5a0
  rw [List.drop_eq_nil_of_le (show U5.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 66588503998 17187744280 49400759718 1427247692705959881058285969449495136382746623 37479099070394009632 8 1 [s5] (by decide +kernel) hB5 hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.xZ6
namespace PEqualNP.Outside.V_meta_124947__k13.F
lemma xZ81 : SubRefute (poolFrom 4078) 66588503998 11 1 := Pack.xZ6.job.cert Pack.xZ6.valid (ball_cons xZ76 (ball_cons xZ59 (ball_cons xZ75 (ball_cons xZ74 (ball_cons xZ67 (ball_cons xZ69 (ball_cons xZ60 (ball_cons xZ79 (ball_cons xZ63 (ball_cons xZ57 (ball_cons xZ72 ball_nil))))))))))) Pack.xZ6.result
lemma xZ21 : blockedPool (poolFrom 4078) := blockByRestriction (poolFrom 4078) 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
def xZ44 := mkInpw (poolFrom 3502) 53435436096 17465083968 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ46 : checkNode (poolFrom 3502) 53435436096 17465083968 35970352128 0xfffff 0x0 0x0 6 [] xZ44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ43 : ((xZ44.sublists.filter (okRoot 0xfffff 0x0 0x0 6)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 53435436096 17465083968 35970352128 0xfffff 0x0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ45 : SubRefute (poolFrom 3502) 53435436096 6 1 := prove_submat (poolFrom 3502) xZ46 ball_nil (Or.inl xZ43)
def xZ48 := mkInpw (poolFrom 3502) 55616679936 17465090048 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ50 : checkNode (poolFrom 3502) 55616679936 17465090048 38151589888 0xffffffff 0x0 0x0 6 [] xZ48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ47 : ((xZ48.sublists.filter (okRoot 0xffffffff 0x0 0x0 6)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 55616679936 17465090048 38151589888 0xffffffff 0x0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ49 : SubRefute (poolFrom 3502) 55616679936 6 1 := prove_submat (poolFrom 3502) xZ50 ball_nil (Or.inl xZ47)
def xZ52 := mkInpw (poolFrom 3502) 855850176 285222976 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ54 : checkNode (poolFrom 3502) 855850176 285222976 570627200 0x7ffffffff 0x0 0x0 7 [] xZ52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ51 : ((xZ52.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 7)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 855850176 285222976 570627200 0x7ffffffff 0x0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ53 : SubRefute (poolFrom 3502) 855850176 7 1 := prove_submat (poolFrom 3502) xZ54 ball_nil (Or.inl xZ51)
def xZ36 := mkInpw (poolFrom 3502) 20719940800 17465090112 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ38 : checkNode (poolFrom 3502) 20719940800 17465090112 3254850688 0x7ffffffff 0x0 0x0 7 [] xZ36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ35 : ((xZ36.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 7)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 20719940800 17465090112 3254850688 0x7ffffffff 0x0 7 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ37 : SubRefute (poolFrom 3502) 20719940800 7 1 := prove_submat (poolFrom 3502) xZ38 ball_nil (Or.inl xZ35)
def xZ40 := mkInpw (poolFrom 3502) 38168312000 16787520 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ42 : checkNode (poolFrom 3502) 38168312000 16787520 38151524480 0xffffffff 0x0 0x0 6 [] xZ40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ39 : ((xZ40.sublists.filter (okRoot 0xffffffff 0x0 0x0 6)).map (fun l => (⟨0,0x0 - sumC l,l⟩ : St))).all (fun s => !noptF 38168312000 16787520 38151524480 0xffffffff 0x0 6 1 s.ls s.pz s.ws) = true := by decide +kernel
lemma xZ41 : SubRefute (poolFrom 3502) 38168312000 6 1 := prove_submat (poolFrom 3502) xZ42 ball_nil (Or.inl xZ39)
end PEqualNP.Outside.V_meta_124947__k13.F
namespace PEqualNP.Outside.V_meta_124947__k13.F.Pack.Q3502
def job : Job := ⟨3502,55616683200,17465092160,38151591040,1152921504606846975,545392672,596523170,10,[(20719940800,8),(855850176,8),(53435436096,7),(55616679936,7),(38168312000,7)]⟩
def w0 : W := ⟨3264,1048575,3381001479785475,1045500,3381001480827900,262144,0,262144⟩
def w1 : W := ⟨208896,1072693248,31556013811331100,1043333120,31556014825304092,4096,0,4096⟩
def w2 : W := ⟨54760833024,1151795604700004352,1009792441962595200,142989288169013248,143975413600617344,64,0,64⟩
def w3 : W := ⟨2181046400,1072693248,325703142552667425,769654784,325703143019283745,4096,0,4096⟩
def w4 : W := ⟨17448371200,1152920405095219200,11270004932618250,1141650410910515200,1141650421658429450,16777216,0,16777216⟩
def w5 : W := ⟨34896742400,1047552,667184292011000400,441344,667184292010835536,1,0,1⟩
def s0 : St := ⟨0,579475553,[w0,w1,w2,w3,w4,w5]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0] := by rfl
def B0 := ([s0] : List St).flatMap (kidsLB 55616683200 1152921504606846975 545392672 9)
def fB0 (s : St) := !noptF 55616683200 17465092160 38151591040 1152921504606846975 545392672 9 1 s.ls s.pz s.ws
def U0 := ([s0] : List St).flatMap (kidsLU 55616683200 1152921504606846975 545392672 9)
def fU0 (s : St) := !noptF 55616683200 17465092160 38151591040 1152921504606846975 545392672 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a1 : (((B0.drop 1).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a2 : (((B0.drop 2).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a3 : (((B0.drop 3).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a4 : (((B0.drop 4).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a5 : (((B0.drop 5).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a6 : (((B0.drop 6).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a7 : (((B0.drop 7).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a8 : (((B0.drop 8).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a9 : (((B0.drop 9).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a10 : (((B0.drop 10).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a11 : (((B0.drop 11).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a13 : (((B0.drop 13).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a14 : (((B0.drop 14).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a15 : (((B0.drop 15).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a16 : (((B0.drop 16).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a17 : (((B0.drop 17).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a18 : (((B0.drop 18).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a19 : (((B0.drop 19).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a20 : (((B0.drop 20).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a21 : (((B0.drop 21).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a22 : (((B0.drop 22).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a23 : (((B0.drop 23).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a24 : (((B0.drop 24).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a25 : (((B0.drop 25).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a26 : (((B0.drop 26).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a27 : (((B0.drop 27).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a28 : (((B0.drop 28).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a29 : (((B0.drop 29).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a30 : (((B0.drop 30).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a31 : (((B0.drop 31).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a32 : (((B0.drop 32).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a33 : (((B0.drop 33).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a34 : (((B0.drop 34).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a35 : (((B0.drop 35).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a36 : (((B0.drop 36).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a37 : (((B0.drop 37).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a38 : (((B0.drop 38).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a39 : (((B0.drop 39).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 1 cB0a0
  apply all_next _ _ 1 1 cB0a1
  apply all_next _ _ 2 1 cB0a2
  apply all_next _ _ 3 1 cB0a3
  apply all_next _ _ 4 1 cB0a4
  apply all_next _ _ 5 1 cB0a5
  apply all_next _ _ 6 1 cB0a6
  apply all_next _ _ 7 1 cB0a7
  apply all_next _ _ 8 1 cB0a8
  apply all_next _ _ 9 1 cB0a9
  apply all_next _ _ 10 1 cB0a10
  apply all_next _ _ 11 1 cB0a11
  apply all_next _ _ 12 1 cB0a12
  apply all_next _ _ 13 1 cB0a13
  apply all_next _ _ 14 1 cB0a14
  apply all_next _ _ 15 1 cB0a15
  apply all_next _ _ 16 1 cB0a16
  apply all_next _ _ 17 1 cB0a17
  apply all_next _ _ 18 1 cB0a18
  apply all_next _ _ 19 1 cB0a19
  apply all_next _ _ 20 1 cB0a20
  apply all_next _ _ 21 1 cB0a21
  apply all_next _ _ 22 1 cB0a22
  apply all_next _ _ 23 1 cB0a23
  apply all_next _ _ 24 1 cB0a24
  apply all_next _ _ 25 1 cB0a25
  apply all_next _ _ 26 1 cB0a26
  apply all_next _ _ 27 1 cB0a27
  apply all_next _ _ 28 1 cB0a28
  apply all_next _ _ 29 1 cB0a29
  apply all_next _ _ 30 1 cB0a30
  apply all_next _ _ 31 1 cB0a31
  apply all_next _ _ 32 1 cB0a32
  apply all_next _ _ 33 1 cB0a33
  apply all_next _ _ 34 1 cB0a34
  apply all_next _ _ 35 1 cB0a35
  apply all_next _ _ 36 1 cB0a36
  apply all_next _ _ 37 1 cB0a37
  apply all_next _ _ 38 1 cB0a38
  apply all_next _ _ 39 1 cB0a39
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 40 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a4 : (((U0.drop 4).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 4 cU0a0
  apply all_next _ _ 4 4 cU0a4
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 55616683200 17465092160 38151591040 1152921504606846975 545392672 7 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 rfl)
end PEqualNP.Outside.V_meta_124947__k13.F.Pack.Q3502
namespace PEqualNP.Outside.V_meta_124947__k13.F
theorem xZ14 : blockedPool (poolFrom 3502) := blockByRestriction (poolFrom 3502) 55616683200 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.Q3502.job.cert Pack.Q3502.valid (ball_cons xZ37 (ball_cons xZ53 (ball_cons xZ45 (ball_cons xZ49 (ball_cons xZ41 ball_nil))))) Pack.Q3502.result)
theorem blockUsing (dst donor m k : ℕ)
 (sub : m &&& CELL_FULL = m) (hn : TARGET_FULL &&& m ≠ 0) (ho : TARGET_FULL &&& m ≠ m)
 (q : 12 ≤ k + ((poolFrom dst).toFinset.filter (fun w => isFlatOn m w = true)).card)
 (ha : avM (poolFrom dst) m ⊆ avM (poolFrom donor) m)
 (h : SubRefute (poolFrom donor) m k 1) : blockedPool (poolFrom dst) := by
 apply blockByRestriction (poolFrom dst) m k sub hn ho q
 intro hb
 exact h (build_subset hb ha)
lemma reuse4095 : blockedPool (poolFrom 4095) := blockUsing 4095 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse4094 : blockedPool (poolFrom 4094) := blockUsing 4094 4078 64440487740 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ76
lemma reuse4093 : blockedPool (poolFrom 4093) := blockUsing 4093 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse4091 : blockedPool (poolFrom 4091) := blockUsing 4091 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse4087 : blockedPool (poolFrom 4087) := blockUsing 4087 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse4079 : blockedPool (poolFrom 4079) := blockUsing 4079 4079 20719940800 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ87
lemma reuse4078 : blockedPool (poolFrom 4078) := blockUsing 4078 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse4063 : blockedPool (poolFrom 4063) := blockUsing 4063 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse4031 : blockedPool (poolFrom 4031) := blockUsing 4031 4031 903089472 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ86
lemma reuse4030 : blockedPool (poolFrom 4030) := blockUsing 4030 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse4029 : blockedPool (poolFrom 4029) := blockUsing 4029 4031 903089472 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ86
lemma reuse4027 : blockedPool (poolFrom 4027) := blockUsing 4027 4027 318846144 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ85
lemma reuse4023 : blockedPool (poolFrom 4023) := blockUsing 4023 4031 903089472 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ86
lemma reuse4015 : blockedPool (poolFrom 4015) := blockUsing 4015 4031 903089472 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ86
lemma reuse4014 : blockedPool (poolFrom 4014) := blockUsing 4014 3502 55616683200 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.Q3502.job.cert Pack.Q3502.valid (ball_cons xZ37 (ball_cons xZ53 (ball_cons xZ45 (ball_cons xZ49 (ball_cons xZ41 ball_nil))))) Pack.Q3502.result)
lemma reuse3999 : blockedPool (poolFrom 3999) := blockUsing 3999 3999 20401173696 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ84
lemma reuse3967 : blockedPool (poolFrom 3967) := blockUsing 3967 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3966 : blockedPool (poolFrom 3966) := blockUsing 3966 4078 16510910 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ59
lemma reuse3965 : blockedPool (poolFrom 3965) := blockUsing 3965 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3963 : blockedPool (poolFrom 3963) := blockUsing 3963 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3959 : blockedPool (poolFrom 3959) := blockUsing 3959 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3951 : blockedPool (poolFrom 3951) := blockUsing 3951 4079 20719940800 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ87
lemma reuse3950 : blockedPool (poolFrom 3950) := blockUsing 3950 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse3935 : blockedPool (poolFrom 3935) := blockUsing 3935 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3839 : blockedPool (poolFrom 3839) := blockUsing 3839 3839 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
lemma reuse3838 : blockedPool (poolFrom 3838) := blockUsing 3838 4078 64440487740 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ76
lemma reuse3837 : blockedPool (poolFrom 3837) := blockUsing 3837 3839 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
lemma reuse3835 : blockedPool (poolFrom 3835) := blockUsing 3835 3839 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
lemma reuse3831 : blockedPool (poolFrom 3831) := blockUsing 3831 3839 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
lemma reuse3823 : blockedPool (poolFrom 3823) := blockUsing 3823 3839 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
lemma reuse3822 : blockedPool (poolFrom 3822) := blockUsing 3822 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse3807 : blockedPool (poolFrom 3807) := blockUsing 3807 3839 67628691328 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3839.job.cert Pack.J3839.valid ball_nil Pack.J3839.result)
lemma reuse3583 : blockedPool (poolFrom 3583) := blockUsing 3583 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3582 : blockedPool (poolFrom 3582) := blockUsing 3582 4078 64440487740 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ76
lemma reuse3581 : blockedPool (poolFrom 3581) := blockUsing 3581 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3579 : blockedPool (poolFrom 3579) := blockUsing 3579 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3575 : blockedPool (poolFrom 3575) := blockUsing 3575 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3567 : blockedPool (poolFrom 3567) := blockUsing 3567 3567 61069069824 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ83
lemma reuse3566 : blockedPool (poolFrom 3566) := blockUsing 3566 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse3551 : blockedPool (poolFrom 3551) := blockUsing 3551 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3519 : blockedPool (poolFrom 3519) := blockUsing 3519 3519 63366479552 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3519.job.cert Pack.J3519.valid ball_nil Pack.J3519.result)
lemma reuse3518 : blockedPool (poolFrom 3518) := blockUsing 3518 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse3517 : blockedPool (poolFrom 3517) := blockUsing 3517 3519 63366479552 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3519.job.cert Pack.J3519.valid ball_nil Pack.J3519.result)
lemma reuse3515 : blockedPool (poolFrom 3515) := blockUsing 3515 3519 63366479552 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3519.job.cert Pack.J3519.valid ball_nil Pack.J3519.result)
lemma reuse3511 : blockedPool (poolFrom 3511) := blockUsing 3511 3519 63366479552 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3519.job.cert Pack.J3519.valid ball_nil Pack.J3519.result)
lemma reuse3503 : blockedPool (poolFrom 3503) := blockUsing 3503 3502 55616683200 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.Q3502.job.cert Pack.Q3502.valid (ball_cons xZ37 (ball_cons xZ53 (ball_cons xZ45 (ball_cons xZ49 (ball_cons xZ41 ball_nil))))) Pack.Q3502.result)
lemma reuse3502 : blockedPool (poolFrom 3502) := blockUsing 3502 3502 55616683200 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.Q3502.job.cert Pack.Q3502.valid (ball_cons xZ37 (ball_cons xZ53 (ball_cons xZ45 (ball_cons xZ49 (ball_cons xZ41 ball_nil))))) Pack.Q3502.result)
lemma reuse3487 : blockedPool (poolFrom 3487) := blockUsing 3487 3519 63366479552 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Pack.J3519.job.cert Pack.J3519.valid ball_nil Pack.J3519.result)
lemma reuse3071 : blockedPool (poolFrom 3071) := blockUsing 3071 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3070 : blockedPool (poolFrom 3070) := blockUsing 3070 4078 64440487740 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ76
lemma reuse3069 : blockedPool (poolFrom 3069) := blockUsing 3069 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3067 : blockedPool (poolFrom 3067) := blockUsing 3067 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3063 : blockedPool (poolFrom 3063) := blockUsing 3063 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse3055 : blockedPool (poolFrom 3055) := blockUsing 3055 4079 20719940800 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ87
lemma reuse3054 : blockedPool (poolFrom 3054) := blockUsing 3054 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse3039 : blockedPool (poolFrom 3039) := blockUsing 3039 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse2047 : blockedPool (poolFrom 2047) := blockUsing 2047 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse2046 : blockedPool (poolFrom 2046) := blockUsing 2046 4078 64440487740 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ76
lemma reuse2045 : blockedPool (poolFrom 2045) := blockUsing 2045 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse2043 : blockedPool (poolFrom 2043) := blockUsing 2043 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse2039 : blockedPool (poolFrom 2039) := blockUsing 2039 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
lemma reuse2031 : blockedPool (poolFrom 2031) := blockUsing 2031 2031 886050048 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ82
lemma reuse2030 : blockedPool (poolFrom 2030) := blockUsing 2030 4078 66588503998 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ81
lemma reuse2015 : blockedPool (poolFrom 2015) := blockUsing 2015 4078 62292471424 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) xZ74
set_option maxRecDepth 100000 in
lemma remainingLower : SubRefute INP_ALL CELL_FULL 12 1 := conditionalFull (ball_cons reuse2015 (ball_cons reuse2030 (ball_cons reuse2031 (ball_cons reuse2039 (ball_cons reuse2043 (ball_cons reuse2045 (ball_cons reuse2046 (ball_cons reuse2047 (ball_cons reuse3039 (ball_cons reuse3054 (ball_cons reuse3055 (ball_cons reuse3063 (ball_cons reuse3067 (ball_cons reuse3069 (ball_cons reuse3070 (ball_cons reuse3071 (ball_cons reuse3487 (ball_cons reuse3502 (ball_cons reuse3503 (ball_cons reuse3511 (ball_cons reuse3515 (ball_cons reuse3517 (ball_cons reuse3518 (ball_cons reuse3519 (ball_cons reuse3551 (ball_cons reuse3566 (ball_cons reuse3567 (ball_cons reuse3575 (ball_cons reuse3579 (ball_cons reuse3581 (ball_cons reuse3582 (ball_cons reuse3583 (ball_cons reuse3807 (ball_cons reuse3822 (ball_cons reuse3823 (ball_cons reuse3831 (ball_cons reuse3835 (ball_cons reuse3837 (ball_cons reuse3838 (ball_cons reuse3839 (ball_cons reuse3935 (ball_cons reuse3950 (ball_cons reuse3951 (ball_cons reuse3959 (ball_cons reuse3963 (ball_cons reuse3965 (ball_cons reuse3966 (ball_cons reuse3967 (ball_cons reuse3999 (ball_cons reuse4014 (ball_cons reuse4015 (ball_cons reuse4023 (ball_cons reuse4027 (ball_cons reuse4029 (ball_cons reuse4030 (ball_cons reuse4031 (ball_cons reuse4063 (ball_cons reuse4078 (ball_cons reuse4079 (ball_cons reuse4087 (ball_cons reuse4091 (ball_cons reuse4093 (ball_cons reuse4094 (ball_cons reuse4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core (hfull : SubRefute INP_ALL CELL_FULL 12 1) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (17607436889 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM INP_ALL CELL_FULL) (beh X_FULL i) := by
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
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact hfull hb
end PEqualNP.Outside.V_meta_124947__k13.F
open PEqualNP.Outside.V_meta_124947__k13.F
theorem PEqualNP.Outside.V_meta_124947__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨PEqualNP.Outside.V_meta_124947__k13.upperVerified, ?_⟩
  intro C hf _ hnot hr
  have huc : PEqualNP.Outside.V_meta_124947__k13.F.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_124947__k13.F.uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [PEqualNP.Outside.V_meta_124947__k13.F.isNotOp]
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124947__k13.F.refute_core (remainingLower ) C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr
